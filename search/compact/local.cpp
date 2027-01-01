// Short central forbidden blocks from the e_1 tests in DIRECTION-SEARCH.md.
// This is a necessary condition for three transverse arms, not a condition
// on an arbitrary finite sequence of consecutive exponents.
#define MIRROR_LIBRARY
#include "mirror.cpp"
#include <numeric>
#include <queue>

namespace local {
constexpr U MAX_H=4;
constexpr U MAX_RADIUS=3;
constexpr U MAX_N=2*MAX_RADIUS+1;
constexpr U MAX_Q=1u<<MAX_H;

// A finite string of known tail digits gives an open interval for the
// continued fraction [0;known,unknown,...]. Extend at the front.
struct Interval {
    L a,b,c,d;
    explicit Interval(U alphabet):a(1),b(alphabet+1),c(alphabet+1),d(alphabet+2) {}
    void extend(U x) {
        L num=d,den=x*d+c;
        c=b; d=x*b+a;
        a=num; b=den;
    }
    U lower(U scale) const {return U(a*scale/b);}
};
struct Test {
    U cap,A,h,Q;
    U cones[MAX_H+1][MAX_Q][MAX_Q]{};
    U group[3]{};
    explicit Test(U cap,U h):cap(cap),A(cap/2),h(h),Q(1u<<h) {
        check(A>0 && A<=10 && h>=1 && h<=MAX_H);
        // Projective lines modulo Q as (1,y) or (x,1) with x even.
        U n=0;
        auto add=[&](U x,U y) {
            U bit=1u<<n++;
            group[(x&1)+2*(y&1)-1]|=bit;
            for (U j=1;j<=h;++j) for (U u=0;u<Q;++u) for (U v=0;v<Q;++v)
                if (!((x*v-y*u)&((1u<<j)-1))) cones[j][u][v]|=bit;
        };
        for (U y=0;y<Q;++y) add(1,y);
        for (U x=0;x<Q;x+=2) add(x,1);
        check(n==3*Q/2);
    }
    bool bad(const U* digits,U n) const {
        U suffix[MAX_N];
        Interval tail(A);
        for (U i=n;i>0;) {
            --i;
            suffix[i]=tail.lower(Q);
            tail.extend(digits[i]);
        }
        U mask=0;
        U a=1,b=0,c=0,d=1;
        Interval past(A);
        for (U i=0;i<n;++i) {
            U v=digits[i],left=past.lower(Q);
            for (U j=1;j<=h;++j) {
                if ((v<<j)+(left>>(h-j))+(suffix[i]>>(h-j))>cap) {
                    // The prefix matrix transports e_1 at digit i to (a,c).
                    mask|=cones[j][a][c];
                    break;
                }
            }
            past.extend(v);
            U x=(a*v+b)&(Q-1),y=(c*v+d)&(Q-1);
            b=a; d=c; a=x; c=y;
        }
        for (U m:group) if ((mask&m)==m) return true;
        return false;
    }
};

struct Model {
    Test test;
    U r,A,n;
    U pw[MAX_N+1]{},forbidden[MAX_N+1]{};
    vector<B> minimal[MAX_N+1];
    vector<U> rev[MAX_RADIUS+1];
    vector<vector<U>> conflict;
    vector<U> color,rep;
    explicit Model(U cap,U radius,U h):test(cap,h),r(radius),A(test.A),n(2*r+1) {
        check(1<=r && r<=MAX_RADIUS);
        pw[0]=1;
        for (U i=1;i<=n;++i) pw[i]=pw[i-1]*A;
        generate();
        minimize();
    }
    // Digits minus one, with the leftmost stored least significantly.
    void generate() {
        vector<B> ban(1);
        for (U l=1;l<=n;++l) {
            vector<B> all(pw[l]);
            auto& first=minimal[l];
            first.resize(pw[l]);
            for (U z=0;z<pw[l];++z) {
                if (ban[z/A] || ban[z%pw[l-1]]) {all[z]=1;continue;}
                U digits[MAX_N],v=z;
                for (U i=0;i<l;++i) { digits[i]=v%A+1;v/=A; }
                if (test.bad(digits,l)) {
                    all[z]=first[z]=1;
                    ++forbidden[l];
                }
            }
            ban.swap(all);
        }
    }
    U advance(U x,U a) const {return a-1+A*(x%pw[r-1]);}
    // Simultaneously encode odd-length exclusions about a digit and
    // even-length exclusions about a cut. Each side is nearest digit first.
    U signature(U x,U y) const {
        U mask=0;
        for (U l=0;l<=r;++l) {
            U left=rev[l][x],right=y%pw[l];
            if (l && minimal[2*l][left+right*pw[l]]) mask|=1u;
            for (U a=1;a<=A;++a)
                if (minimal[2*l+1][left+((a-1)+right*A)*pw[l]]) mask|=1u<<a;
        }
        return mask;
    }
    void minimize() {
        U side=pw[r];
        for (U l=0;l<=r;++l) {
            rev[l].resize(side);
            for (U x=0;x<side;++x) {
                U val=0,u=x;
                for (U i=0;i<l;++i) {val=A*val+u%A;u/=A;}
                rev[l][x]=val;
            }
        }
        conflict.assign(side,vector<U>(side));
        color.resize(side);
        map<vector<U>,U> classes;
        for (U x=0;x<side;++x) {
            for (U y=0;y<side;++y) {
                conflict[x][y]=signature(x,y);
                if (y<x) check(conflict[x][y]==conflict[y][x]);
            }
            color[x]=classes.emplace(conflict[x],index32(classes.size())).first->second;
        }
        // Refine to a right congruence on the side memories.
        for (;;) {
            map<vector<U>,U> blocks;
            vector<U> next(side);
            for (U x=0;x<side;++x) {
                vector<U> s{color[x]};
                for (U a=1;a<=A;++a) s.push_back(color[advance(x,a)]);
                next[x]=blocks.emplace(s,index32(blocks.size())).first->second;
            }
            if (next==color) {rep.resize(blocks.size());break;}
            color.swap(next);
        }
        for (U x=0;x<side;++x) rep[color[x]]=x;
        for (U x=0;x<side;++x) {
            check(conflict[x]==conflict[rep[color[x]]]);
            for (U a=1;a<=A;++a)
                check(color[advance(x,a)]==color[advance(rep[color[x]],a)]);
        }
    }
    Graph build(const Machine& t) const {
        U count=index32(rep.size()),m=0;
        vector<U> id(count*count,NIL);
        for (U x:rep) for (U y:rep)
            if (!(conflict[x][y]&1)) id[color[x]*count+color[y]]=m++;
        vector<vector<pair<U,B>>> edges(m);
        for (U x:rep) for (U y:rep) for (U a=1;a<=A;++a)
            if (!(conflict[x][y]&(1u<<a))) {
                U v=id[color[x]*count+color[advance(y,a)]];
                U u=id[color[advance(x,a)]*count+color[y]];
                if (v!=NIL && u!=NIL) edges[v].push_back({u,B(a)});
            }
        Graph g;
        for (U x=0;x<count;++x) for (U y=0;y<count;++y) {
            U v=id[x*count+y];
            if (v==NIL) continue;
            check(v==g.n());
            g.vertex(id[y*count+x],0);
            for (auto [u,a]:edges[v]) g.append(t,u,{a});
        }
        g.finish();
        return g;
    }

    // Radius one. Each state is a disjoint rectangle of allowed adjacent
    // digit pairs. The table is a suggestion only. We check its exact
    // coverage and every one of the A^3 triples before returning the graph.
    Graph rectangles(const Machine& t) const {
        check(r==1 && test.h>=2 && t.cap>=10 && t.cap<=17);
        struct Rect {string p,q;U dual;};
        vector<Rect> cuts;
        auto add=[&](string p,string q) {
            U i=index32(cuts.size());
            cuts.push_back({p,q,i+U(p!=q)});
            if (p!=q) cuts.push_back({q,p,i});
        };
        auto square=[&](string p) { add(p,p); };
        if (t.cap==16) {
            square("123"); square("4"); square("5678");
            add("123","4567"); add("23","8"); add("4","5678");
        } else if (t.cap==12) {
            square("12"); square("345"); square("6");
            add("126","3"); add("456","2"); add("16","45");
        } else {
            string all=string("12345678").substr(0,A);
            U split=t.cap/4;
            string lo=all.substr(0,split),hi=all.substr(split);
            square(lo); square(hi);
            if (t.cap&1) {add(hi,"1");add(hi,lo.substr(1));}
            else {add(hi.substr(0,hi.size()-1),lo);add(hi.substr(hi.size()-1),lo.substr(1));}
        }
        vector<vector<U>> owner(A,vector<U>(A,NIL));
        for (U i=0;i<cuts.size();++i) {
            for (char p:cuts[i].p) for (char q:cuts[i].q) {
                U x=U(p-'1'),y=U(q-'1');
                check(x<A && y<A && owner[x][y]==NIL);
                owner[x][y]=i;
            }
        }
        U k=index32(cuts.size());
        vector<U> yes(k*k),no(k*k);
        for (U x=0;x<A;++x) for (U y=0;y<A;++y) {
            U u=owner[x][y];
            check((u==NIL)==bool(conflict[x][y]&1));
            if (u==NIL) continue;
            check(cuts[u].dual==owner[y][x]);
            for (U z=0;z<A;++z) {
                U v=owner[y][z];
                if (v==NIL) continue;
                U bit=1u<<(y+1);
                ((conflict[x][z]&bit) ? no : yes)[u*k+v]|=bit;
            }
        }
        Graph g;
        for (U u=0;u<k;++u) {
            g.vertex(cuts[u].dual,0);
            for (U v=0;v<k;++v) {
                U b=yes[u*k+v];
                check(!(b&no[u*k+v]));
                for (U a=1;a<=A;++a) if (b&(1u<<a)) g.append(t,v,{B(a)});
            }
        }
        g.finish();
        return g;
    }

    // Prefix/suffix matching of the minimal forbidden words followed by
    // DFA minimization. The mirrored copy uses all edges in reverse order.
    Graph dfa(const Machine& t) const {
        using Row=array<U,10>;
        struct Node {
            Row next{};
            U back=0;
            bool stop=false;
        };
        vector<Node> trie(1);
        for (U l=1;l<=n;++l) for (U z=0;z<pw[l];++z) if (minimal[l][z]) {
            U v=0,w=z;
            for (U i=0;i<l;++i) {
                U a=w%A; w/=A;
                if (!trie[v].next[a]) {
                    trie[v].next[a]=index32(trie.size());
                    trie.emplace_back();
                }
                v=trie[v].next[a];
            }
            trie[v].stop=true;
        }
        queue<U> todo;
        for (U a=0;a<A;++a) if (trie[0].next[a]) todo.push(trie[0].next[a]);
        while (!todo.empty()) {
            U v=todo.front();todo.pop();
            check(!trie[trie[v].back].stop);
            if (trie[v].stop) continue;
            for (U a=0;a<A;++a) {
                U u=trie[v].next[a],fallback=trie[trie[v].back].next[a];
                if (u) {trie[u].back=fallback;todo.push(u);}
                else trie[v].next[a]=fallback;
            }
        }
        vector<U> group(trie.size());
        for (U i=0;i<trie.size();++i) if (trie[i].stop) group[i]=NIL;
        U size=0;
        for (;;) {
            map<Row,U> dict;
            vector<U> next(trie.size(),NIL);
            for (U i=0;i<trie.size();++i) if (!trie[i].stop) {
                Row row{};
                for (U a=0;a<A;++a) row[a]=group[trie[i].next[a]];
                next[i]=dict.emplace(row,index32(dict.size())).first->second;
            }
            if (next==group) {size=index32(dict.size());break;}
            group.swap(next);
        }
        vector<vector<pair<U,B>>> edges(2*size);
        vector<B> used(size);
        for (U i=0;i<trie.size();++i) {
            U v=group[i];
            if (v==NIL || used[v]) continue;
            used[v]=1;
            for (U a=0;a<A;++a) {
                U u=group[trie[i].next[a]];
                if (u==NIL) continue;
                edges[2*v].push_back({2*u,B(a+1)});
                edges[2*u+1].push_back({2*v+1,B(a+1)});
            }
        }
        Graph g;
        for (U v=0;v<edges.size();++v) {
            g.vertex(v^1,0);
            for (auto [u,a]:edges[v]) g.append(t,u,{a});
        }
        g.finish(); return g;
    }
};

static void run(U cap,U r,U depth,U levels,U limit,bool audit,string mode) {
    Machine t(cap);
    Model m(cap,r,depth);
    Graph g;
    if (mode=="balanced") g=m.build(t);
    else if (mode=="rect") g=m.rectangles(t);
    else if (mode=="dfa") g=m.dfa(t);
    else if (mode=="base") g=Graph::central(t);
    else throw runtime_error("unknown local mode");
    cerr<<"C="<<cap<<" radius="<<r<<" depth="<<depth<<" classes="<<m.rep.size()
        <<" minimal forbidden counts";
    for (U l=1;l<=m.n;++l) cerr<<' '<<m.forbidden[l];
    cerr<<'\n';
    for (U k=0;;++k) {
        if (audit) g.audit();
        cout<<mode<<','<<cap<<','<<r<<','<<depth<<','<<k<<','<<g.n()<<','<<g.m()<<','<<g.digits.size()<<endl;
        if (!g.m()) {
            cerr<<"Three-direction filter stopped at level "<<k<<'\n';
            break;
        }
        if (k==levels || g.m()>limit) {
            cerr<<"Probe limit, inconclusive\n"; break;
        }
        Product p(g,t);
        p.peel(audit);
        p.select();
        g=p.compact();
    }
}
}
#ifndef LOCAL_LIBRARY
int main(int argc,char** argv) {
    if (argc<4) return 1;
    U cap=stoul(argv[1]),r=stoul(argv[2]),depth=stoul(argv[3]);
    U levels=argc>4 ? stoul(argv[4]):60;
    U limit=argc>5 ? stoul(argv[5]):150000;
    bool audit=false;
    string mode="balanced";
    for (int i=6;i<argc;++i) {
        if (string(argv[i])=="--audit") audit=true;
        else mode=argv[i];
    }
    check(cap>=4 && cap<=21 && r>=1 && r<=local::MAX_RADIUS &&
          depth>=1 && depth<=local::MAX_H);
    cout<<"mode,C,radius,depth,level,vertices,edges,digits"<<endl;
    local::run(cap,r,depth,levels,limit,audit,mode);
}
#endif
