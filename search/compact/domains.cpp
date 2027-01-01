// Project longer simultaneous extensions onto each of the three
// coordinates separately, keeping the requirement of a common digit.
#define FIBERS_LIBRARY
#include "fibers.cpp"

namespace fibers {
struct Constraint {
    L bits;
    U left,right;
    bool falling;
    bool operator<(const Constraint& c) const {
        return tie(falling,left,right)<tie(c.falling,c.left,c.right);
    }
};
struct LineLists {
    struct Index {L live;U first,last;};
    U p,width,Q,stride;
    L full;
    vector<Index> idx;
    vector<Constraint> rules;
    static L ones(U width) {return width==64?~L(0):bit(width)-1;}
    LineLists(const CutTable& t,U p):p(p),width(t.Q/p),Q(t.Q),stride(3*p/2),full(ones(width)) {
        vector<Constraint> tmp;
        idx.resize(2*stride*(t.A+1));
        for (U a=1;a<=t.A;++a) for (U s=0;s<2;++s) for (U k=0;k<stride;++k) {
            tmp.clear();
            Index& out=idx[(2*a+s)*stride+k];
            for (U b=0;b<width;++b) {
                U x=(k<p?k:2*(k-p))+p*b;
                U j=k<p?x:Q+x/2;
                if (s) {
                    if (k>=p) j=(0-x)&(Q-1);
                    else if (k&1) j=(0-inv(x))&(Q-1);
                    else j=Q+((0-x)&(Q-1))/2;
                }
                U i=t.stride*a+j;
                if (t.head[i]==NIL) continue;
                out.live|=bit(b);
                for (U z=t.offset[i];z<t.offset[i+1];++z) {
                    auto& c=t.forbidden[z];
                    tmp.push_back({bit(b),c.left,c.right,c.falling});
                }
            }
            sort(tmp.begin(),tmp.end());
            out.first=ix(rules.size());
            for (const auto& r:tmp) {
                if (out.first==rules.size() || rules.back()<r) rules.push_back(r);
                else rules.back().bits|=r.bits;
            }
            out.last=ix(rules.size());
        }
    }
    L bytes() const {return sizeof(Index)*idx.capacity()+sizeof(Constraint)*rules.capacity();}
    L allowed(U key,Bounds x,Bounds y) const {
        Index a=idx[key];
        L mask=a.live;
        for (U j=a.first;j<a.last;++j) {
            const auto& c=rules[j];
            if ((c.falling?65536u-x.hi:x.lo)>=c.left &&
                (c.falling?65536u-y.hi:y.lo)>=c.right) mask&=~c.bits;
        }
        return mask;
    }
};
struct Affine {
    using Slice=array<L,256>;
    U w;
    L full;
    vector<Slice> map;
    explicit Affine(U w):w(w),full(LineLists::ones(w)),map(8*w) {
        for (U m=1;m<w;m+=2) for (U i=0;i<w;++i) {
            U j=i*m%w;
            for (U s=0;s<256;++s) if (s&(1u<<(j%8))) map[8*m+j/8][s]|=bit(i);
        }
    }
    L pre(L x,U m,U b) const {
        if (x==full || !x) return x;
        if (b) x=((x>>b)|(x<<(w-b)))&full;
        if (m==1) return x;
        L out=0;
        for (U j=0;x;++j,x>>=8) out|=map[8*m+j][x&255];
        return out;
    }
};
template<class T> struct Domains {
    using D=array<T,3>;
    const Layer& g;
    U p,Q,w;
    D full;
    Affine affine;
    vector<D> gate,active;
    vector<U> queue;
    vector<B> pending;
    L scans=0,changes=0;
    L bytes() const {
        return g.bytes()+sizeof(D)*(gate.capacity()+active.capacity())+
               4*queue.capacity()+pending.capacity()+sizeof(Affine::Slice)*affine.map.capacity();
    }
    Bounds side(U v) const {
        Side x;
        x.build(g,v);
        Bounds out;
        for (U i=0;i<x.n;++i) out.add(x.cell[i]);
        return out;
    }
    static bool good(const D& d) {return d[0] && d[1] && d[2];}
    Domains(const Layer& g,const LineLists& l,bool audit,const CutTable& t):
        g(g),p(l.p),Q(l.Q),w(l.width),affine(l.width) {
        full.fill(T(l.full));
        workspace(bytes()+l.bytes()+t.bytes()+sizeof(D)*(L(g.m())+g.even.size())+g.even.size(),"arm domains");
        gate.resize(g.m());
        active.assign(g.even.size(),full);
        pending.resize(g.even.size());
        for (U v=0;v<g.n();++v) {
            Rows r=g.even[v/2];
            Bounds pred=side(v^1);
            for (U k=g.row[v];k<g.row[v+1];++k) {
                U a=digit(g.arc[k]),u=g.dest(k);
                U ix=(2*a+(v&1))*l.stride;
                Bounds succ=side(u);
                D x={T(l.allowed(ix+r.x,pred,succ)),T(l.allowed(ix+r.y,pred,succ)),
                    T(l.allowed(ix+p+r.z/2,pred,succ))};
                if (audit) {
                    for (U b=0;b<w;++b) {
                        Rows s{r.x+p*b,r.y+p*b,r.z+p*b};
                        if (v&1) s=s.star(Q);
                        for (U i=0;i<3;++i) {
                            U id=i==0?s.x:(i==1?s.y:Q+s.z/2);
                            bool ok=t.Table::possible(a,id,pred.get(),succ.get());
                            check(ok==bool(x[(v&1)?2-i:i]&bit(b)));
                        }
                    }
                }
                gate[k]=good(x)?x:D{};
            }
        }
    }
    D edge(U v,U k) const {
        U u=g.dest(k),a=digit(g.arc[k]);
        D r=gate[k];
        if (!good(r)) return {};
        const D& prev=active[v/2];
        const D& next=active[u/2];
        if (!good(next)) return {};
        auto perm=axes((v&1)+2*(a&1)+4*(u&1));
        auto high_axes=[&](U b) {
            Rows x=g.even[v/2];
            x={x.x+p*b,x.y+p*b,x.z+p*b};
            if (v&1) x=x.star(Q);
            x=x.shift(a,Q);
            if (u&1) x=x.star(Q);
            return array<U,3>{x.x/p,x.y/p,x.z/p};
        };
        auto zero=high_axes(0),one=high_axes(1);
        for (U j=0;j<3;++j) {
            U i=abs(perm[j])-1;
            U m=(one[j]-zero[j])&(w-1);
            check(m&1);
            r[i]&=T(prev[i]&affine.pre(next[j],m,zero[j]));
            if (!r[i]) return {};
        }
        return r;
    }
    D row(U v) const {
        D out{};
        for (U k=g.row[v];k<g.row[v+1];++k) {
            D d=edge(v,k);
            for (U i=0;i<3;++i) out[i]|=d[i];
        }
        return out;
    }
    void push(U pair,U end) {
        if (pair>end || pending[pair]) return;
        if (queue.size()==queue.capacity()) workspace(bytes()+8*queue.capacity()+1024,"arm domain stack");
        queue.push_back(pair);pending[pair]=1;
    }
    void prune() {
        for (U end=0;end<active.size();++end) {
            push(end,end);
            while (!queue.empty()) {
                U v=queue.back();
                queue.pop_back();pending[v]=0;
                if (!good(active[v])) continue;
                ++scans;
                D x=row(2*v),y=good(x)?row(2*v+1):D{};
                for (U j=0;j<3;++j) x[j]&=y[j];
                if (!good(x)) x={};
                if (x==active[v]) continue;
                ++changes;
                active[v]=x;
                push(v,end);
                for (U k=g.row[2*v];k<g.row[2*v+2];++k) push(g.dest(k)/2,end);
            }
        }
    }
    static L volume(D x) {return L(count(x[0]))*count(x[1])*count(x[2]);}
    void contains(const Layer& exact) const {
        U i=0;
        for (U u=0;u<exact.n();u+=2) {
            Rows r=exact.even[u/2];
            while (i<g.n() && !(low(r,p)==g.even[i/2])) i+=2;
            check(i<g.n());
            for (U b=0;b<2;++b) exact.each(u+b,[&](U,U a) {
                U n=0;
                for (U k=g.row[i+b];k<g.row[i+b+1];++k) if (digit(g.arc[k])==a) {
                    D x=edge(i+b,k);++n;
                    check((x[0]&bit(r.x/p)) && (x[1]&bit(r.y/p)) && (x[2]&bit(r.z/p)));
                }
                check(n==1);
            });
        }
    }
};
static int run(U cap,U part,U h,U bits,const string& prefix,bool audit,const string& match) {
    auto start=chrono::steady_clock::now();
    auto seconds=[&] {return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Layer g;
    Snapshot snap;
    snap.prefix=prefix;
    snap.transfer(g,cap,h,false,part,true);
    if (audit) g.validate(1u<<h);
    CutTable t(cap,1u<<(h+bits),true);
    LineLists lines(t,1u<<h);
    auto apply=[&](auto x){
        using Graph=Domains<decltype(x)>;
        Graph d(g,lines,audit,t);
        double setup=seconds();
        d.prune();
        L v=0,e=0,n=0,m=0;
        for (U i=0;i<g.n();++i) {
            if (d.good(d.active[i/2])) ++v;
            n+=d.volume(d.active[i/2]);
            for (U k=g.row[i];k<g.row[i+1];++k) {
                auto r=d.edge(i,k);
                if (d.good(r)) ++e;
                m+=d.volume(r);
            }
        }
        double total=seconds();
        L matched=0;
        if (!match.empty()) {
            Layer exact;
            snap.prefix=match;
            snap.transfer(exact,cap,h+bits,false,part,true);
            d.contains(exact);
            matched=exact.m();
        }
        cout<<"cap,part,base,bits,base_n,base_m,surviving_n,surviving_m,box_n,box_m,matched_m,scans,"
            <<"changes,bytes,setup_s,total_s"<<endl;
        cout<<cap<<','<<part<<','<<h<<','<<bits<<','<<g.n()<<','<<g.m()<<','<<v<<','<<e
            <<','<<n<<','<<m<<','<<matched<<','<<d.scans<<','<<d.changes<<','
            <<d.bytes()+t.bytes()+lines.bytes()<<','<<setup<<','<<total<<endl;
    };
    if (bits<=3) apply(B{});else if (bits==4) apply(uint16_t{});
    else if (bits==5) apply(U{});else apply(L{});
    return 0;
}
}
#ifndef DOMAINS_LIBRARY
int main(int argc,char** argv) {
    using namespace fibers;
    try {
        if (argc<6) return 1;
        U cap=stoul(argv[1]),part=stoul(argv[2]),h=stoul(argv[3]),bits=stoul(argv[4]);
        check(cap>=4 && cap<=19 && part<2 && h>=3 && bits>=1 && bits<=6 && bits<=h && h+bits<=18);
        bool audit=false;
        string match;
        for (int i=6;i<argc;++i) {
            string arg=argv[i];
            if (arg=="--audit") audit=true;
            else if (arg=="--match" && i+1<argc) match=argv[++i];
            else if (arg=="--memory" && i+1<argc) max_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--reserve" && i+1<argc) reserve_bytes=L(stoul(argv[++i]))<<20;
            else return 1;
        }
        return run(cap,part,h,bits,argv[5],audit,match);
    } catch (const exception& e) {cerr<<e.what()<<", inconclusive\n";return 2;}
}
#endif
