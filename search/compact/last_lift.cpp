// A small independent last-step checker. No real intervals, signed
// floors, compressed gates or paired deletions. Accepts native low-index
// checkpoints from the projected graph, including finish_equi.cpp output.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using U=std::uint32_t;
using L=std::uint64_t;
using Triple=std::array<U,3>;
void require(bool ok) { if (!ok) throw std::runtime_error("invalid data or size limit"); }
struct Input {
    std::ifstream f;
    L sum=0;
    explicit Input(const char* path) {
        f.exceptions(std::ios::badbit|std::ios::failbit);
        f.open(path,std::ios::binary);
    }
    void read(U* p,std::size_t n) {
        f.read(reinterpret_cast<char*>(p),std::streamsize(4*n));
        constexpr L mul=0x9e3779b185ebca87ULL;
        for (std::size_t j=0;j+1<n;j+=2)
            sum=(sum^(p[j]+(L(p[j+1])<<32)))*mul;
        if (n%2) for (U shift=0;shift<32;shift+=8)
            sum=(sum^((p[n-1]>>shift)&255))*mul;
    }
    void finish() {
        L x;
        f.read(reinterpret_cast<char*>(&x),8);
        require(x==sum);
    }
};
struct Lines {
    U q;
    std::vector<U> inverse;
    explicit Lines(U m):q(m),inverse(q) {
        for (U v=1;v<q;v+=2) {
            U r=1,b=v;
            for (U e=q/2-1;e;e/=2) {
                if (e%2) r=(r*b)%q;
                b=(b*b)%q;
            }
            require((r*v)%q==1);
            inverse[v]=r;
        }
    }
    // Return the parity class and its normalized coordinate independently
    // for each column. All unsigned wraparounds reduce correctly modulo q.
    std::pair<U,U> line(U s,U t) const {
        if (s%2) {
            U x=(t*inverse[s%q])%q;
            return {x%2,x};
        }
        require(t%2==1);
        return {2,(s*inverse[t%q])%q};
    }
    Triple map(Triple x,U a) const {
        Triple y{q,q,q};
        for (U i=0;i<3;++i) {
            U s=i<2 ? 1 : x[2],t=i<2 ? x[i] : 1;
            auto [r,v]=a ? line(t,s-a*t) : line(0-t,s);
            require(y[r]==q);y[r]=v;
        }
        return y;
    }
};
struct Graph {
    U cap,h,part;
    std::vector<U> offset,edge;
    std::vector<Triple> vertices;
};
void validate(U cap,U h,U part,U n,U m) {
    require(cap>=4 && cap<=17 && h>=3 && h<=17 && part<=2 &&
            n>0 && n%2==0 && n<=8000000 && m>=n && m<=16000000);
}
Graph native(const char* path) {
    Input input(path);
    U tag[5],n,m;
    input.read(tag,5);input.read(&n,1);input.read(&m,1);
    U cap=tag[1],h=tag[2],part=tag[4];
    require(tag[0]==0x45515531 && tag[3]==0);
    validate(cap,h,part,n,m);
    std::vector<U> offset(n+1),edge(m);
    input.read(offset.data(),offset.size());
    input.read(edge.data(),edge.size());
    require(offset.front()==0 && offset.back()==m);
    U p=1u<<h;
    Lines lower(p);
    std::vector<Triple> vertices(n);
    {
        std::vector<U> x(3*n/2);
        input.read(x.data(),x.size());
        for (U i=0;i<n/2;++i) {
            Triple r{x[3*i],x[3*i+1],x[3*i+2]};
            for (U j=0;j<3;++j) require(r[j]<p && r[j]%2==j%2);
            vertices[2*i]=r;
            vertices[2*i+1]=lower.map(r,0);
        }
        // The stored interval array is only part of the integrity check.
        input.read(x.data(),n);
        input.finish();
    }
    return {cap,h,part,std::move(offset),std::move(edge),std::move(vertices)};
}

// Text graph for transferring small terminal projections. A seed at
// each new breadth-first tree suffices since a digit and its source
// triple determine the target. A letter a..h continues a vertex and
// the corresponding digit 1..8 ends it.
void write_graph(const Graph& g) {
    U n=U(g.vertices.size()),m=U(g.edge.size());
    Lines lower(1u<<g.h);
    std::vector<U> order;
    std::vector<bool> seen(n);
    std::cout<<"PLG1 "<<g.cap<<' '<<g.h<<' '<<g.part<<' '<<n<<' '<<m;
    for (U v=0;v<n;++v) if (!seen[v]) {
        Triple x=g.vertices[v];
        std::cout<<"\n@ "<<x[0]<<' '<<x[1]<<' '<<x[2]<<'\n';
        order.clear();
        order.push_back(v);seen[v]=true;
        U col=0;
        for (U i=0;i<order.size();++i) {
            U u=order[i];
            require(g.offset[u]<g.offset[u+1] && g.offset[u+1]<=m);
            for (U j=g.offset[u];j<g.offset[u+1];++j) {
                U w=g.edge[j]/16,a=g.edge[j]%16;
                require(w<n && a && a<=g.cap/2 && lower.map(g.vertices[u],a)==g.vertices[w]);
                if (!seen[w]) {order.push_back(w);seen[w]=true;}
                std::cout<<char((j+1==g.offset[u+1]?'1':'a')+a-1);
                if (++col==100) {std::cout<<'\n';col=0;}
            }
        }
    }
    std::cout<<std::endl;
    require(bool(std::cout));
}
Graph read_graph() {
    U n,m,cap,h,part;
    std::string kind;
    require(bool(std::cin>>kind>>cap>>h>>part>>n>>m) && kind=="PLG1");
    validate(cap,h,part,n,m);
    Graph g{cap,h,part,{},{},{}};
    g.offset.reserve(n+1);g.edge.reserve(m);g.vertices.reserve(n);
    U p=1u<<h;
    Lines lower(p);
    std::unordered_map<L,U> ids;
    ids.reserve(n);
    auto visit=[&](Triple x) {
        L key=(L(x[0])*p+x[1])*p+x[2];
        auto [it,inserted]=ids.emplace(key,U(g.vertices.size()));
        if (inserted) {
            require(g.vertices.size()<n);
            g.vertices.push_back(x);
        }
        return it->second;
    };
    for (U v=0;v<n;++v) {
        if (v==g.vertices.size()) {
            char c;
            Triple x{};
            require(bool(std::cin>>c>>x[0]>>x[1]>>x[2]) && c=='@');
            for (U j=0;j<3;++j) require(x[j]<p && x[j]%2==j%2);
            require(visit(x)==v);
        }
        g.offset.push_back(U(g.edge.size()));
        U used=0;
        for (;;) {
            char c;
            require(bool(std::cin>>c));
            bool last=c>='1' && c<='8';
            require(last || (c>='a' && c<='h'));
            U a=1+U(c-(last?'1':'a'));
            require(a<=cap/2 && !(used&(1u<<a)) && g.edge.size()<m);
            used|=1u<<a;
            U w=visit(lower.map(g.vertices[v],a));
            g.edge.push_back(16*w+a);
            if (last) break;
        }
    }
    g.offset.push_back(U(g.edge.size()));
    std::cin>>std::ws;
    require(g.edge.size()==m && std::cin.eof());
    return g;
}

bool verify(const Graph& g,U limit) {
    require(limit<=1000);
    const auto& [cap,h,part,offset,edge,vertices]=g;
    U n=U(vertices.size()),m=U(edge.size()),p=1u<<h,q=2*p;
    Lines lower(p),higher(q);
    // An incoming digit at least l bounds rho by b/(l*b+1), and an
    // outgoing digit at least r gives the corresponding bound on delta.
    std::vector<U> left(n,9),right(n,9);
    for (U v=0;v<n;++v) {
        auto [x,y,z]=vertices[v];
        require(x<p && y<p && z<p && !(x&1) && (y&1) && !(z&1));
        U delta=((y-x)*(1-y*z)*(x*z-1))&7;
        require(part==2 || part==U(delta==3 || delta==5));
        require(offset[v]<offset[v+1] && offset[v+1]<=m);
        U digits=0;
        for (U j=offset[v];j<offset[v+1];++j) {
            U w=edge[j]/16,a=edge[j]%16;
            require(w<n && 1<=a && a<=cap/2);
            require(!(digits&(1u<<a)) && lower.map(vertices[v],a)==vertices[w]);
            digits|=1u<<a;
            left[w]=std::min(left[w],a);right[v]=std::min(right[v],a);
        }
    }
    auto bit=[](U l,U r){
        require(l>=1 && l<=8 && r>=1 && r<=8);
        return L(1)<<(8*(l-1)+r-1);
    };
    std::vector<std::vector<L>> bad(1+cap/2,std::vector<L>(3*q));
    for (U a=1;a<=cap/2;++a) {
        if (q*a>cap) bad[a][0]=~L(0);
        for (U t=1;t<=limit;++t) for (U s=1;s<a*t;++s) {
            U u=a*t-s;
            U b=cap/2+1;
            if (L(cap+2)*s*u>=L(a)*q || std::gcd(s,t)!=1) continue;
            auto [parity,v]=higher.line(s,t);
            for (U l=1;l<=cap/2;++l) for (U r=1;r<=cap/2;++r) {
                U d=l*b+1,e=r*b+1;
                if (L(q)*(a*d*e+b*(d+e))>=L(cap+2)*(s*d+t*b)*(u*e+t*b))
                    bad[a][parity*q+v]|=bit(l,r);
            }
        }
    }
    std::vector<U> row(8*n+1),arc,incoming(8*n);
    arc.reserve(8*m);
    for (U v=0;v<n;++v) {
        for (U c=0;c<8;++c) {
            U id=8*v+c;
            row[id]=U(arc.size());
            Triple r=vertices[v];
            for (U i=0;i<3;++i) r[i]+=p*((c>>i)&1);
            for (U j=offset[v];j<offset[v+1];++j) {
                U w=edge[j]/16,a=edge[j]%16;
                L avoid=bad[a][r[0]]|bad[a][q+r[1]]|bad[a][2*q+r[2]];
                if (avoid&bit(left[v],right[w])) continue;
                Triple dest=higher.map(r,a);
                U d=0;
                for (U i=0;i<3;++i) {
                    require(dest[i]%p==vertices[w][i]);
                    d+=(dest[i]/p)<<i;
                }
                arc.push_back(8*w+d);
                ++incoming[8*w+d];
            }
        }
    }
    row.back()=U(arc.size());
    std::vector<U> queue;
    queue.reserve(8*n);
    for (U i=0;i<8*n;++i) if (!incoming[i]) queue.push_back(i);
    for (U i=0;i<queue.size();++i) {
        U v=queue[i];
        for (U j=row[v];j<row[v+1];++j) if (!--incoming[arc[j]]) queue.push_back(arc[j]);
    }
    std::cout<<"C,part,level,limit,vertices,candidate_edges,retained_edges,removed_vertices,remaining_vertices\n"
             <<cap<<','<<part<<','<<h+1<<','<<limit<<','<<8*n<<','<<8*m<<','<<arc.size()
             <<','<<queue.size()<<','<<8*n-queue.size()<<std::endl;
    return queue.size()==8*n;
}
}
int main(int argc,char** argv) {
    if (argc<2 || argc>3) return 1;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        if (std::string(argv[1])=="--export" && argc==3) {
            write_graph(native(argv[2]));
            return 0;
        }
        Graph g=std::string(argv[1])=="-"?read_graph():native(argv[1]);
        if (verify(g,argc==3?std::stoul(argv[2]):200)) return 0;
    } catch (const std::exception& e) {std::cerr<<e.what()<<std::endl;}
    std::cerr<<"Inconclusive\n";
    return 2;
}
