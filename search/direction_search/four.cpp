// Four oriented lines for an adjacent pair of trivalent vertices.
// Adapted from search/compact/equi.cpp. The changes for the cross ratio,
// ordered-line action, masks and enumeration use DIRECTION-SEARCH §24.
// Build with C++17 and no extra preprocessor definitions.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
#ifdef EQUI_MAPPED
#include "mapped.hpp"
#endif
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <psapi.h>
#endif
using namespace std;

namespace equi {
using B=uint8_t;
using U=uint32_t;
using L=uint64_t;
using I=int64_t;
constexpr U NIL=UINT32_MAX;
#ifdef EQUI_WIDE_ID
constexpr U MAXV=(1u<<29)-1;
#else
constexpr U MAXV=(1u<<28)-1;
#endif
constexpr U MAX_A=15;
static void require(bool ok,int line) {
    if (!ok) throw runtime_error("check or resource limit at line "+to_string(line));
}
#define check(x) require(bool(x),__LINE__)
static L max_bytes=0,estimated=0,reserve_bytes=0;
static void workspace(L bytes,const char* stage) {
    // Soft estimates for the principal arrays. Allocator overhead and
    // transient queue growth may cause actual memory use to differ.
    estimated=max(estimated,bytes);
    if (max_bytes && bytes>max_bytes)
        throw runtime_error(string(stage)+" estimate "+to_string(bytes)+" bytes exceeds limit");
#ifdef _WIN32
    if (reserve_bytes) {
        MEMORYSTATUSEX d{};
        d.dwLength=sizeof(d);
        PROCESS_MEMORY_COUNTERS_EX p{};
        p.cb=sizeof(p);
        check(GlobalMemoryStatusEx(&d) &&
              K32GetProcessMemoryInfo(GetCurrentProcess(),
                  reinterpret_cast<PROCESS_MEMORY_COUNTERS*>(&p),sizeof(p)));
        if (bytes+reserve_bytes>d.ullAvailPageFile+p.PrivateUsage)
            throw runtime_error(string(stage)+" estimate "+to_string(bytes)+" overlaps commit reserve");
    }
#else
    check(!reserve_bytes);
#endif
}
static U ix(size_t x) { check(x<NIL);return U(x); }
static U pop(U x) { U k=0;for (;x;x&=x-1) ++k;return k; }
static U inv(U x) {
    check(x&1);
    U y=x; // x*x = 1 modulo 8
    for (U i=0;i<3;++i) y*=2-x*y;
    return y; // At least 24 correct bits.
}
struct Point {
    U n,d;
    bool operator<(Point y) const { return L(n)*y.d<L(y.n)*d; }
    Point shift(U a) const { return {d,d*a+n}; }
};
struct Interval {
    Point lo,hi;
    bool contains(Point z) const { return lo<z && z<hi; }
    Point sample() const { return {lo.n+hi.n,lo.d+hi.d}; }
};
struct Bounds {
    uint16_t lo=65535,hi=0;
    void add(Interval x) {
        L a=L(x.lo.n)*65536/x.lo.d,b=(L(x.hi.n)*65536+x.hi.d-1)/x.hi.d;
        check(a<b && b<65536);
        lo=min(lo,uint16_t(a));hi=max(hi,uint16_t(b));
    }
    Interval get() const { check(lo<hi);return {{lo,65536},{hi,65536}}; }
};
// Three kernel column lines (1,x), (1,y), (z,1), x,z even, y odd.

static U cross_ratio=3;
static L parent_bytes=0;
// ORD[m] gives the residue classes of a,b,d in that order.
constexpr U ORD[6][3]={{0,1,2},{1,0,2},{1,2,0},{2,1,0},{2,0,1},{0,2,1}};
static U next_order(U m,U odd) {
    // H^{-1} maps the first class to the third. For an odd digit the
    // other two go to the first and second, respectively. For J use odd=0.
    constexpr U PERM[2][3]={{2,1,0},{2,0,1}};
    for (U i=0;i<6;++i)
        if (ORD[i][0]==PERM[odd][ORD[m][0]] && ORD[i][1]==PERM[odd][ORD[m][1]]) return i;
    throw runtime_error("no order");
}
struct Rows {
    U x,y,z,m;
    bool operator==(Rows v) const { return x==v.x && y==v.y && z==v.z && m==v.m; }
    Rows star(U q) const { return {(0-z)&(q-1),(0-inv(y))&(q-1),(0-x)&(q-1),next_order(m,0)}; }
    Rows shift(U a,U q) const {
        U v=(inv(y)-a)&(q-1),w=(z-a)&(q-1);
        U r=(x*inv(1-a*x))&(q-1), k=next_order(m,a&1);
        return (a&1) ? Rows{v,w,r,k} : Rows{w,v,r,k};
    }
    Rows lift(U c,U q) const {
        return {x|(c&1)*(q/2),y|((c>>1)&1)*(q/2),z|((c>>2)&1)*(q/2),m};
    }
    U high(U q) const { return x/(q/2)+2*(y/(q/2))+4*(z/(q/2)); }
    U part() const {
        U d=(y-x)*(1-y*z)*(x*z-1)&7;
        check(d&1);
        return d==3 || d==5;
    }
    U special() const {return ORD[m][2];}
    // Return the index of the extra line e in the table.
    U fourth(U q) const {
        struct Col {U s,t;};
        Col v[3]={{1,x},{1,y},{z,1}};
        auto wedge=[](Col a,Col b) {return a.s*b.t-a.t*b.s;};
        Col a=v[ORD[m][0]],b=v[ORD[m][1]],d=v[special()];
        U t=(cross_ratio-1)*wedge(a,d)*inv(wedge(a,b));
        Col e{d.s+t*b.s,d.t+t*b.t};
        return special()==2 ? q+((e.s*inv(e.t)&(q-1))>>1) : e.t*inv(e.s)&(q-1);
    }
    Rows swapped(U q) const {
        Rows r=*this;
        U e=fourth(q);
        if (special()==2) r.z=(e-q)*2;
        else if (special()==0) r.x=e;
        else r.y=e;
        r.m^=1;
        return r;
    }
};
struct Test {
    U q,s,t,u,c; // t=0 is the axis. For a crossing s*c=-1 (mod t).
    I term(Point r,bool left,bool upper=false) const {
        I n=I(q)*r.n,d=r.d,base=0;
        if (t) {
            I f=I(left?s:u)*r.d+I(t)*r.n;
            I corr=q*(left ? I(c) : -I(c));
            base=corr/t;
            n=I(q)*r.d+(corr%t)*f;d=t*f;
        }
        n-=upper;
        return base+(n>=0 ? n/d : -((-n+d-1)/d));
    }
    I bound(U a,U cap) const { return t ? cap : I(cap)-I(q)*a; }
    Point jump(I j) const {
        if (!t) {check(j>0 && j<q);return {U(j),q};}
        I d=j*t-I(q)*c,n=I(q)-s*d;
        check(d>0 && d<=q && n>0 && n%t==0 && n/t<d);
        return {U(n/t),U(d)};
    }
    pair<I,I> range(Interval span,bool left) const {
        Point lo=t ? span.hi : span.lo,hi=t ? span.lo : span.hi;
        return {term(lo,left),term(hi,left,true)};
    }
};
struct Table {
    struct Link { Test test; U prev; };
    U cap,A,Q,stride;
    Interval interval;
    vector<U> head; // 0 empty, NIL forbidden, otherwise a one-based link
    vector<Link> list;
    L bytes() const {return sizeof(Link)*list.capacity()+4*head.capacity();}
    Table(U cap,U Q):cap(cap),A(cap/2),Q(Q),stride(Q+Q/2),
        interval{{1,A+1},{A+1,A+2}},head((A+1)*stride) {
        check(A>=1 && A<=MAX_A && Q>=4 && Q<=(1u<<18));
        for (U q=2;q<=Q;q*=2) for (U a=1;a<=A;++a) {
            insert(a,{q,0,0,0,0},0,1);
            auto height_ok=[&](U h) {
                return L(h)*(cap+1)<2*q && L(2)*h*h*(cap+1)<L(q)*(cap+2);
            };
            for (U t=1;height_ok(t);++t) for (U s=1;s<a*t;++s) {
                U u=a*t-s;
                if (L(s)*u*(cap+1)>=L(a)*q || !height_ok(min(s,u)) || gcd(s,t)!=1) continue;
                U c=0;
                while ((s*c+1)%t) ++c;
                check(c<t);
                insert(a,{q,s,t,u,c},t,s);
            }
        }
    }
    // Input line (v,u) in column coordinates.
    void insert(U a,Test test,U u,U v) {
        auto [l0,l1]=test.range(interval,true);
        auto [r0,r1]=test.range(interval,false);
        I b=test.bound(a,cap);
        if (l1+r1<=b) return;
        bool dead=l0+r0>b;
        U q=test.q;
        bool primary=v&1;
        U z=(primary ? u*inv(v) : v*inv(u))&(q-1);
        for (;z<Q;z+=q) {
            U index=primary ? z : Q+z/2;
            U& p=head[a*stride+index];
            if (dead) p=NIL;
            else if (p!=NIL) {
                list.push_back({test,p});
                p=ix(list.size());
            }
        }
    }
    bool valid(U a,Rows v) const {
        const U* p=head.data()+a*stride;
        return p[v.x]!=NIL && p[v.y]!=NIL && p[Q+v.z/2]!=NIL && p[v.fourth(Q)]!=NIL;
    }
    bool possible(U a,U index,Interval left,Interval right) const {
        U p=head[a*stride+index];
        if (p==NIL) return false;
        while (p) {
            auto& e=list[p-1];
            if (e.test.range(left,true).first+e.test.range(right,false).first>e.test.bound(a,cap))
                return false;
            p=e.prev;
        }
        return true;
    }
    template<class F> bool each(U a,Rows v,F f) const {
        for (U k:{v.x,v.y,Q+v.z/2,v.fourth(Q)}) {
            U p=head[a*stride+k];
            check(p!=NIL);
            while (p) {
                auto& e=list[p-1];
                if (!f(e.test)) return false;
                p=e.prev;
            }
        }
        return true;
    }
};

// Adjacent indices are partners. At caps <=17 the thin variant uses one
// of the four digit bits as a 29th target bit. Low targets keep the
// same encoding so their earlier checkpoints remain readable.
#ifdef EQUI_WIDE_ID
static U pack(U dest,U a) {
    check(dest<MAXV && a>=1 && a<=8);
    return (dest<<4)|((a+((dest>>25)&8))&15);
}
static U to(U e) {return (e>>4)|(((e-1)&8)<<25);}
static U digit(U e) {return ((e-1)&7)+1;}
#else
static U pack(U dest,U a) { check(dest<MAXV && a<=MAX_A);return dest*16+a; }
static U to(U e) { return e>>4; }
static U digit(U e) { return e&15; }
#endif
#ifdef EQUI_MAPPED
// Native arrays during construction, or read-only external arrays from
// the mapped parent checkpoint. Use byte copies for the latter.
template<class T> struct Flat {
    vector<T> data_;
    const B* external=nullptr;
    size_t count=0;
    void attach(const B* p,size_t n) {check(data_.empty());external=p;count=n;}
    T operator[](size_t i) const {
        if (!external) return data_[i];
        T result;memcpy(&result,external+i*sizeof(T),sizeof(T));return result;
    }
    size_t size() const {return external ? count : data_.size();}
    size_t capacity() const {return data_.capacity();}
    void resize(size_t n) {check(!external);data_.resize(n);}
    void reserve(size_t n) {check(!external);data_.reserve(n);}
    void push_back(T x) {check(!external);data_.push_back(x);}
    T front() const {return (*this)[0];}
    T back() const {return (*this)[size()-1];}
    T* data() {check(!external);return data_.data();}
};
#else
template<class T> using Flat=vector<T>;
#endif
struct Graph {
    Flat<U> row,arc;
    L bytes() const { return 4*(row.capacity()+arc.capacity()); }
    U n() const { return ix(row.size()-1); }
    U m() const { return ix(arc.size()); }
    template<class F> void each(U v,F f) const {
        for (U k=row[v];k<row[v+1];++k) f(to(arc[k]),digit(arc[k]));
    }
    void audit() const {
        check(!(n()&1) && row.front()==0 && row.back()==m());
        for (U v=0;v<n();++v) each(v,[&](U w,U a){
            check(w<n() && a);
            U forward=0,back=0;
            each(v,[&](U u,U b){ forward+=u==w && a==b; });
            each(w^1,[&](U u,U b){ back+=u==(v^1) && a==b; });
            check(forward==back && forward);
        });
    }
};
struct Layer : Graph {
    Flat<Rows> even;
#ifdef EQUI_MAPPED
    unique_ptr<MappedInput<B>> mapping;
#endif
    vector<Bounds> past;
    L bytes() const {return Graph::bytes()+sizeof(Rows)*even.capacity()+sizeof(Bounds)*past.capacity();}
    Rows get(U v,U q) const {
        Rows z=even[v/2];
        return v&1 ? z.star(q) : z;
    }
    void validate(U q) const {
        audit();
        check(2*even.size()==n());
        for (U v=0;v<n();++v) {
            Rows z=get(v,q);
            U seen=0;
            each(v,[&](U w,U a){
                check(!(seen&(1u<<a)) && z.shift(a,q)==get(w,q));
                seen|=1u<<a;
            });
        }
    }
    void tighten(U rounds) {
        if (!rounds) return;
        vector<Bounds> next(n());
        for (U j=0;j<rounds;++j) {
            for (U v=0;v<n();++v) {
                Bounds b;
                each(v^1,[&](U w,U a){
                    Interval l=past[w^1].get();
                    b.add({l.hi.shift(a),l.lo.shift(a)});
                });
                next[v]={max(b.lo,past[v].lo),min(b.hi,past[v].hi)};
                // Empty means that this transient vertex cannot occur on a
                // bi-infinite path. A wider enclosure stays safe for lifting.
                if (next[v].lo>=next[v].hi) next[v]=past[v];
            }
            past.swap(next);
        }
    }
    static Layer first(const Table& table) {
        check(table.Q==4);
        Layer g;

        U id[48];fill_n(id,48,NIL);
        auto key=[](Rows r) {return r.high(4)+8*r.m;};
        for (U c=0;c<48;++c) if (id[c]==NIL) {
            Rows r=Rows{0,1,0,c/8}.lift(c%8,4);
            U d=key(r.star(4));
            check(c!=d && id[d]==NIL);
            id[c]=2*ix(g.even.size());id[d]=id[c]+1;
            g.even.push_back(r);
        }
        for (U i=0;i<48;++i) {
            g.row.push_back(g.m());
            Rows r=g.get(i,4);
            for (U a=1;a<=table.A;++a) if (table.valid(a,r))
                g.arc.push_back(pack(id[key(r.shift(a,4))],a));
        }
        g.row.push_back(g.m());
        return g;
    }
};

// Implicit lift of each old paired vertex to eight new pairs. Use the
// lift bits of the even orientation for both members of each pair.
struct Gate {
    B mask=0,code=0;
    static U perm(U c,U i) {
        auto flip=[](U x){ return ((x&1)<<2)|(x&2)|(x>>2); };
        if (i&1) c=flip(c);
        // A digit takes x to z and sends y to x for an odd digit.
        c=(i&2) ? ((c&1)<<2)|(c>>1) : flip(c);
        return (i&4) ? flip(c) : c;
    }
    U apply(U c) const { return perm(c,code>>3)^(code&7); }
};
struct Lift {
    const Layer& base;
    const Table& table;
    vector<Gate> gate;
    vector<array<B,8>> degree;
    vector<U> rank;
    vector<B> live;
    Lift(const Layer& g,const Table& t,bool audit,U part):base(g),table(t),gate(g.m()),
        degree(g.n()),rank(g.even.size()+1),live(g.even.size()) {
        check(g.n()<=NIL/8);
        for (U v=0;v<g.n();++v) {
            Rows r[8];
            for (U c=0;c<8;++c) {
                r[c]=g.even[v/2].lift(c,t.Q);
                if (v&1) r[c]=r[c].star(t.Q);
            }
            for (U k=g.row[v];k<g.row[v+1];++k) {
                U a=digit(g.arc[k]),w=to(g.arc[k]);
                auto d=[&](U c) {
                    Rows s=r[c].shift(a,t.Q);
                    return (w&1 ? s.star(t.Q) : s).high(t.Q);
                };
                Gate& h=gate[k];
                h.code=B(8*((v&1)+2*(a&1)+4*(w&1))+d(0));
                Interval left=g.past[v].get(),right=g.past[w^1].get();
                // Each of the six line possibilities controls four lifts.
                auto bits=[&](Rows z) {
                    U x=t.possible(a,z.x,left,right) ? 0 : (v&1 ? 0xf0 : 0xaa);
                    U y=t.possible(a,z.y,left,right) ? 0 : 0xcc;
                    U zz=t.possible(a,t.Q+z.z/2,left,right) ? 0 : (v&1 ? 0xaa : 0xf0);
                    
                    U k=z.special();
                    if (v&1) k=2-k;
                    U extra=t.possible(a,z.fourth(t.Q),left,right) ? 0 : (k==2 ? 0xf0 : k==1 ? 0xcc : 0xaa);
                    return array<U,4>{x,y,zz,extra};
                };
                U mask=255;
                for (U b:bits(r[7])) mask&=~b;
                for (U b:bits(r[0])) if (b) mask&=b;
                if (t.Q==8 && part<2) for (U c=0;c<8;++c)
                    if (r[c].part()!=part) mask&=~(1u<<c);
                h.mask=B(mask);
                for (U c=0;c<8;++c) {
                    if (mask&(1u<<c)) ++degree[v][c];
                    if (!audit) continue;
                    
                    check(d(c)==h.apply(c));
                    Rows alt=r[c].swapped(t.Q);
                    check(alt.swapped(t.Q)==r[c] &&
                          alt.shift(a,t.Q)==r[c].shift(a,t.Q).swapped(t.Q) &&
                          alt.star(t.Q)==r[c].star(t.Q).swapped(t.Q));
                    check((alt.part()^r[c].part())==unsigned((cross_ratio&7)==3));
                    if (t.Q>=8)
                        check(r[c].shift(a,t.Q).part()==r[c].part() &&
                              r[c].star(t.Q).part()==r[c].part());
                    bool good=(t.Q!=8 || part>=2 || r[c].part()==part) &&
                      t.valid(a,r[c]) && t.each(a,r[c],[&](const Test& e) {
                        return e.range(left,true).first+e.range(right,false).first<=e.bound(a,t.cap);
                    });
                    check(good==bool(mask&(1u<<c)));
                }
            }
        }
    }
    template<class F> void each(U v,U c,F f) const {
        for (U k=base.row[v];k<base.row[v+1];++k) if (gate[k].mask&(1u<<c)) {
            U e=base.arc[k];
            f(to(e),gate[k].apply(c),digit(e));
        }
    }
    void prune() {
        vector<U> work;
        for (U v=0;v<base.n();++v) for (U c=0;c<8;++c)
            if (!degree[v][c] && degree[v^1][c]) work.push_back(8*v+c);
        while (!work.empty()) {
            U x=work.back();work.pop_back();
            each((x/8)^1,x%8,[&](U w,U d,U){
                if (!degree[w][d] || !degree[w^1][d]) return;
                if (!--degree[w^1][d]) work.push_back(8*(w^1)+d);
            });
        }
        for (U i=0;i<live.size();++i) {
            U z=0;
            for (U c=0;c<8;++c) if (degree[2*i][c] && degree[2*i+1][c]) z|=1u<<c;
            live[i]=B(z);rank[i+1]=rank[i]+pop(z);
        }
    }
    U vertex(U w,U d) const {
        return 2*(rank[w/2]+pop(live[w/2]&((1u<<d)-1)))+(w&1);
    }
    Layer emit(U budget) const {
        Layer g;
        check(2*rank.back()<=min(budget,MAXV));
        g.even.reserve(rank.back());
        g.row.reserve(2*rank.back()+1);
        L count=0;
        for (U i=0;i<live.size();++i) for (U c=0;c<8;++c) if (live[i]&(1u<<c))
            count+=degree[2*i][c]+degree[2*i+1][c];
        check(count<NIL && count<=budget);
        workspace(table.bytes()+base.bytes()+11*L(base.n())+2*L(base.m())+
                  24*L(rank.back())+4*count,"lifted graph");
        g.arc.reserve(size_t(count));
        for (U i=0;i<live.size();++i) for (U c=0;c<8;++c) if (live[i]&(1u<<c)) {
            g.even.push_back(base.even[i].lift(c,table.Q));
            for (U v:{2*i,2*i+1}) {
                check(vertex(v,c)==g.row.size());
                g.row.push_back(g.m());
                each(v,c,[&](U w,U d,U a){
                    if (live[w/2]&(1u<<d)) g.arc.push_back(pack(vertex(w,d),a));
                });
                check(g.m()-g.row.back()==degree[v][c]);
            }
        }
        g.row.push_back(g.m());
        check(g.m()==count);
        return g;
    }
};
// A right threshold at v is a left threshold at v^*. Each new left
// threshold has at most one predecessor, since row transport is invertible.
struct Partition {
    const Layer& g;
    const Table& t;
    vector<U> first,base;
    vector<Interval> bounds;
    vector<Point> cuts;
    L bytes() const {
        return g.bytes()+t.bytes()+4*(first.capacity()+base.capacity())+
               sizeof(Point)*cuts.capacity()+sizeof(Interval)*bounds.capacity();
    }
    struct Link { Point x; U next; };
    // Bound a past by k preceding digits on the lifted graph. For each
    // edge f_a maps the new source interval into the new target interval.
    void bound(U rounds) {
        bounds.assign(g.n(),t.interval);
        if (!rounds || t.Q==4) return;
        vector<Interval> next(g.n());
        for (U i=0;i<rounds;++i) {
            for (U v=0;v<g.n();++v) {
                Interval x{{1,1},{0,1}};
                g.each(v^1,[&](U w,U a){
                    Interval y=bounds[w^1];
                    x.lo=min(x.lo,y.hi.shift(a));
                    x.hi=max(x.hi,y.lo.shift(a));
                });
                check(x.lo<x.hi && !(x.lo<bounds[v].lo) && !(bounds[v].hi<x.hi));
                next[v]=x;
            }
            bounds.swap(next);
        }
    }
    Partition(const Layer& graph,const Table& table,U rounds):g(graph),t(table),first(g.n()+1),base(g.n()/2+1) {
        bound(rounds);
        vector<Link> links(1);
        auto add=[&](U v,Point x) {
            while (bounds[v].contains(x)) {
                U* p=&first[v];
                while (*p && links[*p].x<x) p=&links[*p].next;
                if (*p && !(x<links[*p].x)) return;
                U next=*p;
                *p=ix(links.size());
                if (links.size()==links.capacity())
                    workspace(bytes()+3*sizeof(Link)*links.size(),"threshold list");
                links.push_back({x,next});
                U a=x.d/x.n,w=NIL;
                x={x.d%x.n,x.n};
                if (!t.interval.contains(x)) return;
                g.each(v^1,[&](U u,U b){ if (a==b) {check(w==NIL);w=u^1;} });
                if (w==NIL) return;
                v=w;
            }
        };
        for (U v=0;v<g.n();++v) {
            Rows r=g.get(v,t.Q);
            g.each(v,[&](U w,U a) {
                t.each(a,r,[&](const Test& e) {
                    auto [l0,l1]=e.range(bounds[v],true);
                    auto [r0,r1]=e.range(bounds[w^1],false);
                    I b=e.bound(a,t.cap);
                    for (I j=max(l0+1,b+1-r1);j<=min(l1,b+1-r0);++j) {
                        Point x=e.jump(j);
                        check(bounds[v].contains(x));
                        add(v,x);
                    }
                    return true;
                });
            });
        }
        cuts.reserve(links.size()-1);
        for (U v=0;v<g.n();++v) {
            U here=first[v];
            first[v]=ix(cuts.size());
            for (;here;here=links[here].next) cuts.push_back(links[here].x);
        }
        first.back()=ix(cuts.size());
        for (U i=0;i<g.n()/2;++i) {
            L n=base[i]+L(2)*len(2*i)*len(2*i+1);
            check(n<=MAXV);
            base[i+1]=U(n);
        }
    }
    U len(U v) const { return 1+first[v+1]-first[v]; }
    Interval span(U v,U i) const {
        return {i ? cuts[first[v]+i-1] : bounds[v].lo,
                i+1<len(v) ? cuts[first[v]+i] : bounds[v].hi};
    }
    U find(U v,U a,Interval x) const {
        Point sample=x.sample().shift(a);
        auto l=cuts.begin()+first[v],r=cuts.begin()+first[v+1];
        U i=U(lower_bound(l,r,sample)-l);
        Interval y=span(v,i);
        check(y.contains(sample) && !(x.hi.shift(a)<y.lo) && !(y.hi<x.lo.shift(a)));
        return i;
    }
    U id(U v,U l,U r) const {
        U k=(v&1) ? r*len(v)+l : l*len(v^1)+r;
        return base[v/2]+k*2+(v&1);
    }
    Graph refine(U budget) const {
        L upper=0;
        for (U v=0;v<g.n();++v)
            g.each(v,[&](U w,U){upper+=L(len(v))*len(w^1);});
        check(upper<NIL && upper<=budget && base.back()<=budget);
        workspace(bytes()+4*(upper+base.back()+1),"interval refinement");
        Graph h;
        h.row.reserve(base.back()+1);
        h.arc.reserve(size_t(upper));
        vector<pair<U,U>> edges;
        for (U i=0;i<g.n()/2;++i) {
            edges.clear();
            for (U v:{2*i,2*i+1}) {
                Rows z=g.get(v,t.Q);
                g.each(v,[&](U w,U a) {
                    for (U l=0;l<len(v);++l) {
                        Interval left=span(v,l);
                        U xx=find(w,a,left);
                        for (U r=0;r<len(w^1);++r) {
                            Interval right=span(w^1,r);
                            if (!t.each(a,z,[&](const Test& e) {
                                return e.term(left.sample(),true)+e.term(right.sample(),false)<=e.bound(a,t.cap);
                            })) continue;
                            U yy=find(v^1,a,right);
                            edges.emplace_back(id(v,l,yy),pack(id(w,xx,r),a));
                        }
                    }
                });
            }
            sort(edges.begin(),edges.end());
            for (auto [u,e]:edges) {
                while (h.row.size()<=u) h.row.push_back(h.m());
                h.arc.push_back(e);
            }
            while (h.row.size()<base[i+1]) h.row.push_back(h.m());
        }
        h.row.push_back(h.m());
        return h;
    }
};

// Kosaraju with the transpose supplied by the reversal involution.
struct Components {
    vector<U> group;
    vector<B> kind;
    I cycles=0,branches=0;
    explicit Components(const Graph& g,bool peel) {
        if (peel) {
            cycles=branches=-1;
            vector<U> d(g.n()),pending;
            for (U v=0;v<g.n();++v) d[v]=g.row[v+1]-g.row[v];
            for (U v=0;v<g.n();++v) if (!d[v] && d[v^1]) pending.push_back(v);
            while (!pending.empty()) {
                U u=pending.back();pending.pop_back();
                g.each(u^1,[&](U w,U){
                    if (d[w] && d[w^1] && !--d[w^1]) pending.push_back(w^1);
                });
            }
            kind.resize(g.n());
            for (U v=0;v<g.n();++v) kind[v]=d[v] && d[v^1];
            return;
        }
        vector<U> order;
        order.reserve(g.n());
        {
            vector<B> seen(g.n());
            vector<pair<U,U>> pending;
            for (U v=0;v<g.n();++v) if (!seen[v]) {
                seen[v]=1;pending.emplace_back(v,g.row[v]);
                while (!pending.empty()) {
                    auto& [u,k]=pending.back();
                    if (k==g.row[u+1]) {
                        order.push_back(u);pending.pop_back();continue;
                    }
                    U w=to(g.arc[k++]);
                    if (!seen[w]) {seen[w]=1;pending.emplace_back(w,g.row[w]);}
                }
            }
        }
        group.assign(g.n(),NIL);
        vector<U> stack;
        for (U i=g.n();i>0;--i) {
            U v=order[i-1];
            if (group[v]!=NIL) continue;
            group[v]=v;
            stack.push_back(v);
            while (!stack.empty()) {
                U u=stack.back();stack.pop_back();
                g.each(u^1,[&](U w,U){
                    w^=1;
                    if (group[w]==NIL) {
                        group[w]=v;stack.push_back(w);
                    }
                });
            }
        }
        kind.assign(g.n(),0);
        for (U v=0;v<g.n();++v) {
            U d=0;
            g.each(v,[&](U w,U){ d+=group[v]==group[w]; });
            kind[group[v]]=max(kind[group[v]],B(min(d,2u)));
        }
        for (U k:kind) { cycles+=k>0;branches+=k==2; }
    }
    bool keep(U v,U w,bool branch) const {
        if (group.empty()) return kind[v] && kind[w];
        return group[v]==group[w] && kind[group[v]]>unsigned(branch);
    }
};
struct Result {
    U raw_n=0,raw_m=0,n=0,m=0,kept=0,cuts=0;
    I cycles=0,branches=0;
};
static Layer project(const Partition& p,Graph& g,bool branch,U peel,Result& out) {
    const Layer& raw=p.g;
    out.raw_n=raw.n();out.raw_m=raw.m();out.n=g.n();out.m=g.m();out.cuts=ix(p.cuts.size());
    bool skip=peel && g.n()>peel;
    workspace(p.bytes()+g.bytes()+max((skip ? 9 : 21)*L(g.n()),8*L(raw.n())+5*L(g.n())),
              "interval components");
    Components s(g,skip);
    out.cycles=s.cycles;out.branches=s.branches;
    vector<uint16_t> mask(raw.n());
    vector<Bounds> past(raw.n());
    vector<U> rank(raw.n()/2+1);
    U count=0;
    for (U i=0;i<raw.n()/2;++i) {
        for (U v=p.base[i];v<p.base[i+1];++v) {
            U u=2*i+(v&1);
            U z=(v-p.base[i])/2;
            U l=(v&1) ? z%p.len(2*i+1) : z/p.len(2*i+1);
            bool active=false;
            g.each(v,[&](U w,U a){
                if (s.keep(v,w,branch)) {
                    mask[u]|=uint16_t(1u<<a);
                    ++out.kept;
                    active=true;
                }
            });
            if (active) past[u].add(p.span(u,l));
        }
        check(bool(mask[2*i])==bool(mask[2*i+1]));
        rank[i+1]=rank[i]+!!mask[2*i];
        count+=pop(mask[2*i])+pop(mask[2*i+1]);
    }
    g=Graph{};
    vector<U>().swap(s.group);
    vector<B>().swap(s.kind);
    workspace(p.bytes()+8*L(raw.n())+32*L(rank.back())+4*L(count),"projection");
    Layer h;
    h.row.reserve(2*rank.back()+1);
    h.arc.reserve(count);
    h.even.reserve(rank.back());
    h.past.reserve(2*rank.back());
    for (U i=0;i<raw.n()/2;++i) if (mask[2*i]) {
        h.even.push_back(raw.even[i]);
        for (U v:{2*i,2*i+1}) {
            h.past.push_back(past[v]);
            h.row.push_back(h.m());
            raw.each(v,[&](U w,U a){
                if (mask[v]&(1u<<a)) {
                    check(mask[w]);
                    h.arc.push_back(pack(2*rank[w/2]+(w&1),a));
                }
            });
        }
    }
    h.row.push_back(h.m());
    check(h.m()==count);
    return h;
}
static Layer next(const Layer& old,U cap,U q,bool audit,bool branch,U budget,U rounds,
                  U part,U peel,Result& out) {
    Table table(cap,q);
    Layer g;
    if (q==4) g=Layer::first(table);
    else {
        workspace(table.bytes()+old.bytes()+43*L(old.n())+2*L(old.m()),"implicit lift");
        Lift work(old,table,audit,part);
        work.prune();
        g=work.emit(budget);
    }

    check(g.m()<=budget && g.n()<=budget);
    if (audit) g.validate(q);
    workspace(table.bytes()+g.bytes()+38*L(g.n()),"interval propagation");
    Partition parts(g,table,rounds);
    Graph h=parts.refine(budget);
    if (audit) h.audit();
    Layer z=project(parts,h,branch,peel,out);
    if (audit) z.validate(q);
    if (q>=8 && part<2) for (U i=0;i<z.even.size();++i) check(z.even[i].part()==part);
    return z;
}
// Cross-ratio prefixes are visited
// depth first. At the first two levels start with all 48 ordered triples.
static U reverse_bits(U x,U depth) {
    U y=0;
    for (U i=0;i<depth;++i) {y=2*y+(x&1);x>>=1;}
    return y;
}
struct Search {
    U cap,depth,fixed=0,peel=50000,tight=2;
    bool audit=false,branch=true,full=false;
    L bytes=760ull<<20;
    chrono::steady_clock::time_point start=chrono::steady_clock::now();
    bool descend(const Layer& parent,U n,U ratio,U part,L held) {
        U q=1u<<n;
        if (fixed && (fixed&(q-1))!=ratio) return true;
        U inverse=inv(ratio)&(q-1);
        if (!fixed && !full && reverse_bits(inverse,n)<reverse_bits(ratio,n)) return true;
        // Swap both pairs of a,b and d,e. This fixes the ratio but flips
        // the class of Delta exactly for ratios congruent to 3 modulo 8.
        if (!full && part==1 && (ratio&7)==3) return true;
        cross_ratio=ratio;
        Result z;
        estimated=0;
        if (held+parent.bytes()>=bytes) throw runtime_error("parents too large");
        max_bytes=bytes-held-parent.bytes();
        Layer g=next(parent,cap,q,audit,branch,25000000,4,part,peel,z);
        g.tighten(tight);
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        cout<<cap<<','<<n<<','<<ratio<<','<<part<<','<<z.raw_n<<','<<z.raw_m<<','
            <<z.n<<','<<z.m<<','<<z.cycles<<','<<z.branches<<','<<g.n()<<','<<g.m()<<','
            <<sec<<','<<(held+parent.bytes()+estimated)<<endl;
        if (!g.m()) return true;
        if (n==depth) return false;
        bool ok=true;
        for (U sub=part==2 ? 0 : part;sub<2;++sub) {
            for (U r:{ratio,ratio+q})
                if (!descend(g,n+1,r,sub,held+parent.bytes())) ok=false;
            if (part<2) break;
        }
        return ok;
    }
};
}
int main(int argc,char** argv) {
    using namespace equi;
    try {
        check(argc>=3);
        Search s;
        s.cap=stoul(argv[1]);s.depth=stoul(argv[2]);
        check(s.cap>=8 && s.cap<=31 && s.depth>=3 && s.depth<=16);
        for (int i=3;i<argc;++i) {
            string x=argv[i];
            if (x=="--audit") s.audit=true;
            else if (x=="--full") s.full=true;
            else if (x=="--cycles") s.branch=false;
            else if (x=="--fixed" && i+1<argc) s.fixed=stoul(argv[++i]);
            else if (x=="--peel" && i+1<argc) s.peel=stoul(argv[++i]);
            else if (x=="--tight" && i+1<argc) s.tight=stoul(argv[++i]);
            else throw runtime_error("usage: four C DEPTH [--audit] [--full] [--fixed R] [--cycles] [--peel N] [--tight N]");
        }
        check(s.fixed==0 || (s.fixed&3)==3);
        cout<<"cap,depth,ratio,part,raw_v,raw_e,v,e,cycles,branches,projected_v,projected_e,seconds,bytes"<<endl;
        if (s.descend(Layer{},2,3,2,0)) return 0;
        cerr<<"depth limit reached, inconclusive\n";
    } catch (const exception& e) {cerr<<e.what()<<", inconclusive\n";}
    return 2;
}
