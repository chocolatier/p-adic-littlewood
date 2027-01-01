// Equal-arm search with reversal and projected row/digit graphs.
// Independent implementation of DIRECTION-SEARCH.md sections 11,16,17.
// Build with C++17. See COMPACT.md for the hypotheses and procedure.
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
constexpr U MAXV=1u<<29;
#ifndef EQUI_EXT_BITS
#define EQUI_EXT_BITS 29
#endif
constexpr U EXT_BITS=EQUI_EXT_BITS;
constexpr U EXT_TAG=0x45515100+EXT_BITS;
static_assert(EXT_BITS>0 && EXT_BITS<=29);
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
struct Rows {
    U x,y,z;
    bool operator==(Rows v) const { return x==v.x && y==v.y && z==v.z; }
    Rows star(U q) const { return {(0-z)&(q-1),(0-inv(y))&(q-1),(0-x)&(q-1)}; }
    Rows shift(U a,U q) const {
        U v=(inv(y)-a)&(q-1),w=(z-a)&(q-1);
        U r=(x*inv(1-a*x))&(q-1);
        return (a&1) ? Rows{v,w,r} : Rows{w,v,r};
    }
    Rows lift(U c,U q) const {
        return {x|(c&1)*(q/2),y|((c>>1)&1)*(q/2),z|((c>>2)&1)*(q/2)};
    }
    U high(U q) const { return x/(q/2)+2*(y/(q/2))+4*(z/(q/2)); }
    U part() const {
        U d=(y-x)*(1-y*z)*(x*z-1)&7;
        check(d&1);
        return d==3 || d==5;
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
        return p[v.x]!=NIL && p[v.y]!=NIL && p[Q+v.z/2]!=NIL;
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
        for (U k:{v.x,v.y,Q+v.z/2}) {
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
#ifdef EQUI_MAPPED
    // Optional two high target bits per edge for large streamed layers.
    Flat<U> upper;
#endif
    U dest(U k) const {
        U v=to(arc[k]);
#ifdef EQUI_MAPPED
        if (upper.size()) v|=((upper[k/16]>>(2*(k&15)))&3u)<<EXT_BITS;
#endif
        return v;
    }
    L bytes() const { return 4*(row.capacity()+arc.capacity()); }
    U n() const { return ix(row.size()-1); }
    U m() const { return ix(arc.size()); }
    template<class F> void each(U v,F f) const {
        for (U k=row[v];k<row[v+1];++k) f(dest(k),digit(arc[k]));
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
    const B* mapped_bounds=nullptr;
#endif
    vector<Bounds> past;
    Bounds prior(U v) const {
#ifdef EQUI_MAPPED
        if (mapped_bounds) {
            Bounds b;memcpy(&b,mapped_bounds+sizeof(Bounds)*L(v),sizeof(Bounds));return b;
        }
#endif
        return past[v];
    }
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
        check(past.size()==n());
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
        U id[8];fill_n(id,8,NIL);
        for (U c=0;c<8;++c) if (id[c]==NIL) {
            Rows r=Rows{0,1,0}.lift(c,4);
            U d=r.star(4).high(4);
            check(c!=d && id[d]==NIL);
            id[c]=2*ix(g.even.size());id[d]=id[c]+1;
            g.even.push_back(r);
        }
        for (U i=0;i<8;++i) {
            g.row.push_back(g.m());
            Rows r=g.get(i,4);
            for (U a=1;a<=table.A;++a) if (table.valid(a,r))
                g.arc.push_back(pack(id[r.shift(a,4).high(4)],a));
        }
        g.row.push_back(g.m());
        return g;
    }
};

// Local checkpoints use the same native C++ layout on save and restart.
// A final rolling checksum detects partial or accidental changes.
struct Snapshot {
    string prefix;
    U start=0,resume=0,tight=0;
    L checksum=0;
    bool map_input=false,map_bounds=false;
    void update(const B* b,size_t count) {
        size_t i=0;
        for (;i+8<=count;i+=8) {
            L w;memcpy(&w,b+i,8);
            checksum=(checksum^w)*0x9e3779b185ebca87ULL;
        }
        for (;i<count;++i) checksum=(checksum^b[i])*0x9e3779b185ebca87ULL;
    }
    template<class T> void array_io(fstream& f,T* p,size_t n,bool read) {
        char* b=reinterpret_cast<char*>(p);
        for (size_t left=n*sizeof(T);left;) {
            size_t count=min<size_t>(left,1u<<22);
            if (read) f.read(b,streamsize(count)); else f.write(b,streamsize(count));
            update(reinterpret_cast<B*>(b),count);
            left-=count;b+=count;
        }
    }
    void transfer(Layer& g,U cap,U k,bool branch,U part,bool read) {
        fstream f;
        f.exceptions(ios::badbit|ios::failbit);
        string path=prefix+"."+to_string(k)+".dat";
        f.open(path,ios::binary|(read ? ios::in : ios::out|ios::trunc));
        checksum=0;
        array<U,5> tag{0x45515531,cap,k,U(branch),part},meta=tag;
        array_io(f,meta.data(),meta.size(),read);
#ifdef EQUI_MAPPED
        bool high=read && map_input && meta[0]==EXT_TAG;
        if (high) tag[0]=EXT_TAG;
#endif
        check(tag==meta);
        U n=read ? 0 : g.n(),m=read ? 0 : g.m();
        array_io(f,&n,1,read);array_io(f,&m,1,read);
        check(n && !(n&1) && m>=n && L(m)<=L(n)*(cap/2));
        L h=0;
#ifdef EQUI_MAPPED
        check(state_size(n,high));
        if (read && map_input) {
            static_assert(sizeof(Rows)==12 && sizeof(Bounds)==4);
            workspace(map_bounds ? 0 : 4*L(n),"mapped checkpoint intervals");
            f.close();
            size_t extra=high ? (L(m)+15)/16 : 0;
            size_t bytes=40+14*L(n)+4*L(m)+4*extra;
            g.mapping=make_unique<MappedInput<B>>(path,bytes);
            const B* p=g.mapping->data()+28;
            g.row.attach(p,n+1);update(p,4*L(n+1));p+=4*L(n+1);
            g.arc.attach(p,m);update(p,4*L(m));p+=4*L(m);
            g.even.attach(p,n/2);update(p,6*L(n));p+=6*L(n);
            if (map_bounds) g.mapped_bounds=p;
            else {g.past.resize(n);memcpy(g.past.data(),p,4*L(n));}
            update(p,4*L(n));p+=4*L(n);
            if (high) {g.upper.attach(p,extra);update(p,4*extra);p+=4*extra;}
            memcpy(&h,p,8);
            check(p+8==g.mapping->data()+bytes);
        } else
#endif
        {
            check(n<=MAXV);
            if (read) {
                workspace(14*L(n)+4*L(m),"checkpoint load");
                g.row.resize(n+1);g.arc.resize(m);g.even.resize(n/2);g.past.resize(n);
            }
            array_io(f,g.row.data(),n+1,read);array_io(f,g.arc.data(),m,read);
            array_io(f,g.even.data(),n/2,read);array_io(f,g.past.data(),n,read);
            if (read) f.read(reinterpret_cast<char*>(&h),8);
            else f.write(reinterpret_cast<char*>(&checksum),8);
            f.close();
        }
        if (read) {
            check(h==checksum && g.row[n]==m && g.row[0]==0);
            for (U i=0;i<n;++i) check(g.row[i]<g.row[i+1]);
            for (U i=0;i<m;++i) {
                U e=g.arc[i];check(g.dest(i)<n && digit(e) && digit(e)<=cap/2);
            }
        }
    }
#ifdef EQUI_MAPPED
    static bool state_size(U n,bool high) {
        return high ? n<=(1u<<(EXT_BITS+2)) : n<=MAXV;
    }
#endif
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
#ifdef EQUI_MAPPED
// A projected row has one edge per allowed digit. With at most eight
// digits, all eight lifted outdegrees fit in a single 32-bit word.
struct DegreeRow {
    U word=0;
    struct Slot {
        U& data;
        U shift;
        operator B() const {return B((data>>shift)&15);}
        void operator=(U x) {check(x<16);data=(data&~(15u<<shift))|(x<<shift);}
        B operator++() {check(B(*this)<8);data+=1u<<shift;return B(*this);}
        B operator--() {check(B(*this)>0);data-=1u<<shift;return B(*this);}
    };
    Slot operator[](U c) {return Slot{word,4*c};}
    B operator[](U c) const {return B((word>>(4*c))&15);}
    void include(U mask) {
        static constexpr auto expand=[] {
            array<U,256> a{};
            for (U x=0;x<256;++x) for (U i=0;i<8;++i)
                if (x&(1u<<i)) a[x]|=1u<<(4*i);
            return a;
        }();
        word+=expand[mask];
    }
};
static_assert(sizeof(DegreeRow)==4);
#else
using DegreeRow=array<B,8>;
#endif
struct Lift {
    const Layer& base;
    const Table& table;
    vector<Gate> gate;
    vector<DegreeRow> degree;
    vector<U> rank;
    vector<B> live;
    template<class T>
    Lift(const Layer& g,const T& t,bool audit,U part,bool masks=false):base(g),table(t),gate(g.m()),
        degree(masks ? 0 : g.n()),rank(g.even.size()+1),live(g.even.size()) {
#ifndef EQUI_MAPPED
        check(!masks);
#endif
        for (U v=0;v<g.n();++v) {
            Rows r[8];
#ifdef EQUI_MAPPED
            check(g.row[v+1]-g.row[v]<=8);
#endif
            for (U c=0;c<8;++c) {
                if (!audit && c!=0 && c!=7) continue;
                r[c]=g.even[v/2].lift(c,t.Q);
                if (v&1) r[c]=r[c].star(t.Q);
            }
            for (U k=g.row[v];k<g.row[v+1];++k) {
                U a=digit(g.arc[k]),w=g.dest(k);
                auto d=[&](U c) {
                    Rows s=r[c].shift(a,t.Q);
                    return (w&1 ? s.star(t.Q) : s).high(t.Q);
                };
                Gate& h=gate[k];
                h.code=B(8*((v&1)+2*(a&1)+4*(w&1))+d(0));
                Interval left=g.prior(v).get(),right=g.prior(w^1).get();
                // Each of the six line possibilities controls four lifts.
                auto bits=[&](Rows z) {
                    U x=t.possible(a,z.x,left,right) ? 0 : (v&1 ? 0xf0 : 0xaa);
                    U y=t.possible(a,z.y,left,right) ? 0 : 0xcc;
                    U zz=t.possible(a,t.Q+z.z/2,left,right) ? 0 : (v&1 ? 0xaa : 0xf0);
                    return array<U,3>{x,y,zz};
                };
                U mask=255;
                for (U b:bits(r[7])) mask&=~b;
                for (U b:bits(r[0])) if (b) mask&=b;
                if (t.Q==8 && part<2) for (U c=0;c<8;++c)
                    if (g.even[v/2].lift(c,t.Q).part()!=part) mask&=~(1u<<c);
                h.mask=B(mask);
#ifdef EQUI_MAPPED
                if (!masks) degree[v].include(mask);
                if (!audit) continue;
#endif
                for (U c=0;c<8;++c) {
#ifndef EQUI_MAPPED
                    if (mask&(1u<<c)) ++degree[v][c];
#endif
                    if (!audit) continue;
                    check(d(c)==h.apply(c));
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
            f(base.dest(k),gate[k].apply(c),digit(e));
        }
    }
    void prune() {
        check(base.n()<=NIL/8);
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
    U count_out(U v,U c) const {
#ifdef EQUI_MAPPED
        if (degree.empty()) {
            U count=0;
            each(v,c,[&](U w,U d,U){count+=((live[w/2]>>d)&1);});
            return count;
        }
#endif
        return degree[v][c];
    }
    Layer emit(U budget) const {
        Layer g;
        check(2*rank.back()<=min(budget,MAXV));
        g.even.reserve(rank.back());
        g.row.reserve(2*rank.back()+1);
        L count=0;
        for (U i=0;i<live.size();++i) for (U c=0;c<8;++c) if (live[i]&(1u<<c))
            count+=count_out(2*i,c)+count_out(2*i+1,c);
        check(count<NIL && count<=budget);
        workspace(table.bytes()+base.bytes()+(degree.empty()?3:11)*L(base.n())+2*L(base.m())+
                  20*L(rank.back())+4*count,"lifted graph");
        g.arc.reserve(size_t(count));
        for (U i=0;i<live.size();++i) for (U c=0;c<8;++c) if (live[i]&(1u<<c)) {
            g.even.push_back(base.even[i].lift(c,table.Q));
            for (U v:{2*i,2*i+1}) {
                check(vertex(v,c)==g.row.size());
                g.row.push_back(g.m());
                each(v,c,[&](U w,U d,U a){
                    if (live[w/2]&(1u<<d)) g.arc.push_back(pack(vertex(w,d),a));
                });
                check(g.m()-g.row.back()==count_out(v,c));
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
                    U w=g.dest(k++);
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
    workspace(p.bytes()+8*L(raw.n())+28*L(rank.back())+4*L(count),"projection");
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
static Layer next(Layer old,U cap,U q,bool audit,bool branch,U budget,U rounds,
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
    old=Layer{};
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
[[maybe_unused]] static bool run(U cap,U levels,U budget,bool audit,bool branch,U rounds,U part,U peel,
                const string& labels,ostream& log,Snapshot snap) {
    auto start=chrono::steady_clock::now();
    Layer g;
    ofstream output;
    if (!labels.empty()) {
        output.exceptions(ios::badbit|ios::failbit);
        output.open(labels);
    }
    log<<"C,branch,level,raw_vertices,raw_edges,cuts,vertices,edges,cycles,branches,kept,projected_vertices,projected_edges,seconds,part,estimate_bytes"<<endl;
    if (snap.resume) {
        snap.transfer(g,cap,snap.resume,branch,part,true);
        if (audit) g.validate(1u<<snap.resume);
    }
    for (U k=snap.resume ? snap.resume+1 : 2;k<=levels;++k) {
        Result z;
        estimated=0;
        g=next(move(g),cap,1u<<k,audit,branch,budget,rounds,part,peel,z);
        g.tighten(snap.tight);
        if (snap.start && k>=snap.start && g.m()) snap.transfer(g,cap,k,branch,part,false);
        if (!labels.empty()) for (U v=0;v<g.n();++v) {
            // Normalized row coordinates for comparison with thresholds.py.
            Rows r=g.get(v^1,1u<<k);
            g.each(v,[&](U,U a){
                output<<k<<' '<<r.x<<' '<<r.y<<' '<<r.z<<' '<<a<<'\n';
            });
        }
        double s=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        log<<cap<<','<<branch<<','<<k<<','<<z.raw_n<<','<<z.raw_m<<','<<z.cuts<<','
            <<z.n<<','<<z.m<<','<<z.cycles<<','<<z.branches<<','<<z.kept<<','
            <<g.n()<<','<<g.m()<<','<<s<<','<<part<<','<<estimated<<endl;
        if (!g.m()) return true;
    }
    return false;
}
}
#ifndef EQUI_LIBRARY
int main(int argc,char** argv) {
    using namespace equi;
    try {
        if (argc<2) return 1;
        U cap=stoul(argv[1]);
        U levels=argc>2 ? stoul(argv[2]) : 15;
        U budget=argc>3 ? stoul(argv[3]) : 3000000;
        U rounds=4,part=2,peel=0;
        Snapshot snap;
        string labels,path;
        bool audit=false,branch=true;
        for (int i=4;i<argc;++i) {
            string arg=argv[i];
            if (arg=="--audit") audit=true;
            else if (arg=="--cycles") branch=false;
            else if (arg=="--rounds" && i+1<argc) rounds=stoul(argv[++i]);
            else if (arg=="--labels" && i+1<argc) labels=argv[++i];
            else if (arg=="--part" && i+1<argc) part=stoul(argv[++i]);
            else if (arg=="--peel" && i+1<argc) peel=stoul(argv[++i]);
            else if (arg=="--memory" && i+1<argc) max_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--reserve" && i+1<argc) reserve_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--save" && i+2<argc) {
                snap.prefix=argv[++i];snap.start=stoul(argv[++i]);
            }
            else if (arg=="--resume" && i+1<argc) snap.resume=stoul(argv[++i]);
            else if (arg=="--tight" && i+1<argc) snap.tight=stoul(argv[++i]);
            else if (arg=="--log" && i+1<argc) path=argv[++i];
            else return 1;
        }
        check(cap>=4 && cap<=31 && levels>=2 && levels<=18 && rounds<=5 && part<=2);
        check(!snap.resume || (!snap.prefix.empty() && snap.resume>=2 && snap.resume<levels));
        ofstream log;
        if (!path.empty()) { log.exceptions(ios::badbit|ios::failbit);log.open(path); }
        if (run(cap,levels,budget,audit,branch,rounds,part,peel,labels,path.empty()?cout:log,snap)) return 0;
        cerr<<"Depth limit, inconclusive\n";
    } catch (const exception& e) { cerr<<e.what()<<", inconclusive\n"; }
    return 2;
}
#endif
