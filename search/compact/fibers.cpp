// Two simultaneous lifts of a three-direction graph. A base edge
// carries the 64 possible choices of the new two bits in each line.
// See COMPACT18.md for the enclosure and its limitations.
#define EQUI_LIBRARY
#include "equi.cpp"
#include "cuts.hpp"

namespace fibers {
using namespace equi;
constexpr L bit(U k) {return L(1)<<k;}
constexpr L coord[6]={
    0xaaaaaaaaaaaaaaaaULL,0xccccccccccccccccULL,0xf0f0f0f0f0f0f0f0ULL,
    0xff00ff00ff00ff00ULL,0xffff0000ffff0000ULL,0xffffffff00000000ULL
};
constexpr L select(U i,U k) {
    return (k&1?coord[2*i]:~coord[2*i]) & (k&2?coord[2*i+1]:~coord[2*i+1]);
}
constexpr L group[12]={
    select(0,0),select(0,1),select(0,2),select(0,3),
    select(1,0),select(1,1),select(1,2),select(1,3),
    select(2,0),select(2,1),select(2,2),select(2,3)
};
static U count(L x) {
    x-=(x>>1)&0x5555555555555555ULL;
    x=(x&0x3333333333333333ULL)+((x>>2)&0x3333333333333333ULL);
    return U((((x+(x>>4))&0x0f0f0f0f0f0f0f0fULL)*0x0101010101010101ULL)>>56);
}
static L sw(L x,U d,L mask) {
    L y=((x>>d)^x)&mask;
    return x^y^(y<<d);
}
template<U i,U j> static L swapIndex(L x) {
    static_assert(i<j);
    return sw(x,(1u<<j)-(1u<<i),coord[i]&~coord[j]);
}
template<U i,U j> static L swapCoord(L x) {
    return swapIndex<2*i+1,2*j+1>(swapIndex<2*i,2*j>(x));
}
using Axes=array<int,3>;
static Axes axes(U ori) {
    Axes x{1,2,3};
    auto star=[](Axes a)->Axes {return {-a[2],a[1],-a[0]};};
    if (ori&1) x=star(x);
    x=(ori&2) ? Axes{-x[1],x[2],x[0]} : Axes{x[2],-x[1],x[0]};
    if (ori&4) x=star(x);
    return x;
}
struct Perm {
    U mode=0;
    L m[6]{};
    explicit Perm(U code) {
        auto a=axes(code>>6);
        mode=4*(abs(a[0])-1)+abs(a[1])-1;
        for (U i=0;i<3;++i) {
            U b=(code>>(2*i))&3;
            m[2*i]=(b&1) ? ~coord[2*i] : 0;
            bool shear=bool(b&1)!=(a[i]<0);
            m[2*i+1]=((b&2 ? ~L(0):0)^(shear?coord[2*i]:0))&~coord[2*i+1];
        }
    }
    L reorder(L x,bool inv) const {
        switch (mode) {
        case 1: return x; // xyz
        case 2: return swapCoord<1,2>(x); // xzy
        case 4: return swapCoord<0,1>(x); // yxz
        case 9: return swapCoord<0,2>(x); // zyx
        default:
            return (mode==6)!=inv ? swapCoord<1,2>(swapCoord<0,1>(x)) :
                                    swapCoord<0,1>(swapCoord<1,2>(x));
        }
    }
    L image(L x) const {
        x=reorder(x,false);
        x=sw(x,2,m[1]);x=sw(x,8,m[3]);x=sw(x,32,m[5]);
        x=sw(x,1,m[0]);x=sw(x,4,m[2]);x=sw(x,16,m[4]);
        return x;
    }
    L pre(L x) const {
        x=sw(x,1,m[0]);x=sw(x,4,m[2]);x=sw(x,16,m[4]);
        x=sw(x,2,m[1]);x=sw(x,8,m[3]);x=sw(x,32,m[5]);
        return reorder(x,true);
    }
};
static vector<Perm> permutations() {
    vector<Perm> out;
    for (U code=0;code<512;++code) {
        out.emplace_back(code);
        auto a=axes(code>>6);
        for (U j=0;j<64;++j) {
            U r=0;
            for (U i=0;i<3;++i) {
                U x=(j>>(2*(abs(a[i])-1)))&3;
                r|=(((code>>(2*i))+(a[i]>0?x:0-x))&3)<<(2*i);
            }
            check(out.back().image(bit(j))==bit(r) && out.back().pre(bit(r))==bit(j));
        }
    }
    return out;
}
static Rows add(Rows r,U j,U p) {
    return {r.x+(j&3)*p,r.y+((j>>2)&3)*p,r.z+(j>>4)*p};
}
static U high(Rows r,U p) {
    return r.x/p+4*(r.y/p)+16*(r.z/p);
}
static Rows low(Rows r,U p) {return {r.x%p,r.y%p,r.z%p};}
struct Side {
    U n=0;
    Interval outer{};
    Interval cell[9];
    void build(const Layer& g,U v) {
        outer=g.prior(v^1).get();
        n=0;
        g.each(v,[&](U w,U a) {
            check(n<9);
            Interval z=g.prior(w^1).get();
            Bounds b;
            b.add({z.hi.shift(a),z.lo.shift(a)});
            Interval y=b.get();
            y.lo=max(y.lo,outer.lo);y.hi=min(y.hi,outer.hi);
            cell[n++]=(y.lo<y.hi)?y:outer;
        });
    }
    U all() const {return (1u<<n)-1;}
    U allows(const CutTable::Cut& c,U limit) const {
        if (c.value(outer)>=limit) return 0;
        if ((c.falling?65536-outer.lo.n:outer.hi.n)<=limit) return all();
        U r=0;
        for (U i=0;i<n;++i) if (c.value(cell[i])<limit) r|=1u<<i;
        return r;
    }
};
struct Product {
    const Layer& g;
    const CutTable& t;
    U p;
    bool audit,conditional;
    vector<Perm> perm;
    vector<L> alive;
    vector<uint16_t> entry;
    vector<U> base,rule;
    vector<U> queue;
    vector<B> pending;
    L initial=0,revised=0,scanned=0;
    L bytes() const {
        return g.bytes()+t.bytes()+sizeof(Perm)*perm.capacity()+8*alive.capacity()+
            2*entry.capacity()+4*(base.capacity()+rule.capacity()+queue.capacity())+pending.capacity();
    }
    Product(const Layer& g,const CutTable& t,bool audit,bool conditional)
        :g(g),t(t),p(t.Q/4),audit(audit),conditional(conditional),perm(permutations()) {
        check(p>=4 && t.A<=9);
        workspace(bytes()+11*L(g.m())+g.n(),"two lifts");
        alive.resize(g.m());entry.resize(g.m());pending.resize(g.n());
        base.reserve((g.m()+63)/64);
        for (U v=0;v<g.n();++v) {
            Side pred;
            pred.build(g,v^1);
            Rows lines[4];
            for (U b=0;b<4;++b) {
                Rows r=add(g.even[v/2],21*b,p);
                lines[b]=(v&1)?r.star(t.Q):r;
            }
            for (U k=g.row[v];k<g.row[v+1];++k) {
                U w=g.dest(k),a=digit(g.arc[k]);
                if (!(k%64)) base.push_back(ix(rule.size()));
                Side succ;
                succ.build(g,w);
                Rows q=lines[0].shift(a,t.Q);
                if (w&1) q=q.star(t.Q);
                check(low(q,p)==g.even[w/2]);
                entry[k]=uint16_t(high(q,p));
                L mask=~L(0);
                size_t start=rule.size();
                for (U b=0;b<4;++b) {
                    Rows r=lines[b];
                    for (U i=0;i<3;++i) {
                        U j=4*((v&1)?2-i:i)+b;
                        if (!(mask&group[j])) continue;
                        U idx=i==0?r.x:(i==1?r.y:t.Q+r.z/2);
                        if (!line_ok(a,idx,j,pred,succ)) mask&=~group[j];
                    }
                }
                size_t put=start;
                for (size_t i=start;i<rule.size();++i)
                    if (mask&group[rule[i]>>18]) rule[put++]=rule[i];
                rule.resize(put);
                if (put>start) {
                    size_t d=start+1-base.back();
                    check(d<1024);
                    entry[k]|=uint16_t(d<<6);
                    rule.back()|=0x80000000u;
                }
                alive[k]=mask;
                initial+=count(mask);
                if (audit) audit_edge(v,k);
            }
        }
        if (audit) audit_pairs();
    }
    bool line_ok(U a,U idx,U j,const Side& pred,const Side& succ) {
        U i=t.stride*a+idx;
        if (t.head[i]==NIL) return false;
        for (U h=t.offset[i];h<t.offset[i+1];++h) {
            const auto& c=t.forbidden[h];
            U x=pred.allows(c,c.left);
            if (x==pred.all()) continue;
            U y=succ.allows(c,c.right);
            if (y==succ.all()) continue;
            if (!x && !y) return false;
            if (!conditional) continue;
            if (rule.size()==rule.capacity()) workspace(bytes()+8*rule.capacity()+1024,"conditional tests");
            rule.push_back(x|(y<<9)|(j<<18));
        }
        return true;
    }
    const Perm& action(U v,U k) const {
        U o=(v&1)+2*(digit(g.arc[k])&1)+4*(g.dest(k)&1);
        return perm[64*o+(entry[k]&63)];
    }
    U twin(U v,U k) const {
        U r=g.dest(k)^1,a=digit(g.arc[k]);
        for (U i=g.row[r];i<g.row[r+1];++i)
            if (digit(g.arc[i])==a) {check(g.dest(i)==(v^1));return i;}
        check(false);return 0;
    }
    void audit_edge(U v,U k) const {
        U a=digit(g.arc[k]),w=g.dest(k);
        for (U b=0;b<64;++b) {
            Rows s=add(g.even[v/2],b,p);
            if (v&1) s=s.star(t.Q);
            Rows y=s.shift(a,t.Q);
            if (w&1) y=y.star(t.Q);
            check(low(y,p)==g.even[w/2]);
            check(action(v,k).image(bit(b))==bit(high(y,p)));
            if (alive[k]&bit(b)) {
                check(t.valid(a,s));
                check(t.each(a,s,[&](const Test& e){
                    return e.range(g.prior(v).get(),true).first+e.range(g.prior(w^1).get(),false).first
                        <=e.bound(a,t.cap);
                }));
            }
        }
    }
    void audit_pairs() const {
        for (U v=0;v<g.n();++v) for (U k=g.row[v];k<g.row[v+1];++k)
            check(action(v,k).image(alive[k])==alive[twin(v,k)]);
    }
    L all(U v) const {
        L mask=0;
        for (U j=g.row[v];j<g.row[v+1];++j) mask|=alive[j];
        return mask;
    }
    L some(U v,U slots) const {
        L mask=0;
        for (U j=g.row[v];slots;++j,slots>>=1) if (slots&1) mask|=alive[j];
        return mask;
    }
    L keep(U v,U k,L pred) const {
        L mask=alive[k]&pred;
        if (!mask) return 0;
        U w=g.dest(k);
        const Perm& f=action(v,k);
        mask&=f.pre(all(w));
        U d=entry[k]>>6;
        if (!d || !mask) return mask;
        U i=base[k/64]+d-1;
        for (;;) {
            U r=rule[i++];
            L affected=group[(r>>18)&15]&mask;
            if (affected) {
                L lhs=some(v^1,r&511);
                if (affected&~lhs)
                    mask&=~affected|lhs|f.pre(some(w,(r>>9)&511));
            }
            if ((r>>31) || !mask) break;
        }
        return mask;
    }
    void push(U v,U end) {
        if (v>end || pending[v]) return;
        if (queue.size()==queue.capacity()) workspace(bytes()+8*queue.capacity()+1024,"mask worklist");
        queue.push_back(v);pending[v]=1;
    }
    void prune() {
        for (U end=0;end<g.n();++end) {
            push(end,end);
            while (!queue.empty()) {
                U v=queue.back();
                queue.pop_back();pending[v]=0;
                ++scanned;
                L pred=all(v^1);
                for (U k=g.row[v];k<g.row[v+1];++k) {
                    if (!alive[k]) continue;
                    L next=keep(v,k,pred);
                    if (next==alive[k]) continue;
                    U w=g.dest(k),j=twin(v,k);
                    const Perm& f=action(v,k);
                    ++revised;
                    next&=f.pre((k==j)?next:alive[j]);
                    alive[k]=next;alive[j]=f.image(next);
                    push(v^1,end);push(w,end);
                }
            }
        }
        if (audit) {
            audit_pairs();
            for (U v=0;v<g.n();++v) for (U k=g.row[v];k<g.row[v+1];++k)
                check(keep(v,k,all(v^1))==alive[k]);
        }
    }
    void contains(const Layer& exact) const {
        U i=0;
        for (U u=0;u<exact.n();u+=2) {
            Rows r=exact.even[u/2];U j=high(r,p);
            while (i<g.n() && !(low(r,p)==g.even[i/2])) i+=2;
            check(i<g.n());
            for (U b=0;b<2;++b) exact.each(u+b,[&](U w,U a) {
                U n=0;
                for (U k=g.row[i+b];k<g.row[i+b+1];++k) if (digit(g.arc[k])==a) {
                    ++n;
                    check(alive[k]&bit(j));
                    check((g.dest(k)&1)==(w&1));
                    Rows s=exact.even[w/2];
                    check(low(s,p)==g.even[g.dest(k)/2]);
                    check(action(i+b,k).image(bit(j))==bit(high(s,p)));
                }
                check(n==1);
            });
        }
    }
};
}

#ifndef FIBERS_LIBRARY
int main(int argc,char** argv) {
    using namespace fibers;
    try {
        if (argc<5) return 1;
        U cap=stoul(argv[1]),part=stoul(argv[2]),h=stoul(argv[3]);
        check(cap>=4 && cap<=19 && part<2 && h>=3 && h<=16);
        Snapshot input;
        input.prefix=argv[4];
        bool audit=false,conditional=true;
        string match;
        for (int i=5;i<argc;++i) {
            string arg=argv[i];
            if (arg=="--audit") audit=true;
            else if (arg=="--no-neighbors") conditional=false;
            else if (arg=="--match" && i+1<argc) match=argv[++i];
            else if (arg=="--memory" && i+1<argc) max_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--reserve" && i+1<argc) reserve_bytes=L(stoul(argv[++i]))<<20;
            else return 1;
        }
        auto start=chrono::steady_clock::now();
        auto seconds=[&] {return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
        Layer g;
        input.transfer(g,cap,h,false,part,true);
        if (audit) g.validate(1u<<h);
        CutTable t(cap,4u<<h,true);
        Product work(g,t,audit,conditional);
        double setup=seconds();
        work.prune();
        L n=0,m=0;
        for (U v=0;v<g.n();++v) n+=count(work.all(v));
        for (L x:work.alive) m+=count(x);
        double total=seconds();
        L matched=0;
        if (!match.empty()) {
            Layer exact;
            Snapshot ref;
            ref.prefix=match;
            ref.transfer(exact,cap,h+2,false,part,true);
            work.contains(exact);
            matched=exact.m();
        }
        cout<<"cap,part,base,neighbors,base_n,base_m,initial_m,rules,active_n,active_m,matched_m,scanned,"
            <<"revised,bytes,setup_s,total_s"<<endl;
        cout<<cap<<','<<part<<','<<h<<','<<conditional<<','<<g.n()<<','<<g.m()<<','<<work.initial<<','
            <<work.rule.size()<<','<<n<<','<<m<<','<<matched<<','<<work.scanned<<','<<work.revised<<','
            <<work.bytes()<<','<<setup<<','<<total<<endl;
        return 0;
    } catch (const exception& e) {cerr<<e.what()<<", inconclusive\n";return 2;}
}
#endif
