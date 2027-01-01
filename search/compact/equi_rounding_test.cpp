// Standalone C++17 regression for the cap-16 search, including --tight 2.
// Compile this file alone. The checks stay enabled in optimized builds.
#define EQUI_LIBRARY
#include "equi.cpp"

namespace {
using namespace equi;
constexpr I grid=65536;
L comparisons=0, endpoints=0, exactUpper=0, negative=0;

// Use the original fraction directly. The production code splits off
// corr/t and uses a signed remainder instead. All products below fit
// int64 for q <= 2^18, t <= 374, a <= 8, d <= 65536.
I floorRef(I n,I d) {
    check(d>0);
    return n/d-(n%d<0);
}
I refTerm(Test e,Point x,bool left,bool upper) {
    I n=I(e.q)*x.n,d=x.d;
    if(e.t) {
        I f=I(left ? e.s : e.u)*x.d+I(e.t)*x.n;
        d=I(e.t)*f;
        n=I(e.q)*(I(x.d)+(left ? I(e.c) : -I(e.c))*f);
    }
    ++endpoints;
    if(n<0) ++negative;
    if(upper && n%d==0) ++exactUpper;
    return upper ? -floorRef(-n,d)-1 : floorRef(n,d);
}
void verify(Test e,Interval x) {
    for(bool left:{false,true}) {
        auto bounds=e.range(x,left);
        auto low=e.t ? x.hi : x.lo,high=e.t ? x.lo : x.hi;
        check(bounds.first==refTerm(e,low,left,false));
        check(bounds.second==refTerm(e,high,left,true));
        check(bounds.first<=bounds.second);
    }
}
void roundTrip(Point lo,Point hi) {
    Bounds b;
    b.add({lo,hi});
    // Cross-multiplication checks both containment and sharpness.
    check(I(b.lo)*lo.d<=grid*lo.n && grid*lo.n<I(b.lo+1)*lo.d);
    check(I(b.hi-1)*hi.d<grid*hi.n && grid*hi.n<=I(b.hi)*hi.d);
    ++comparisons;
}
void twoRounds() {
    // Three reversal pairs. Include a transient pair whose intersection
    // is empty, and several vertices with multiple distinct predecessors.
    Layer g;
    g.row={0,2,4,5,6,7,8};
    g.arc={pack(2,1),pack(0,3),pack(3,8),pack(1,3),
           pack(0,8),pack(1,1),pack(4,8),pack(5,8)};
    g.audit();
    g.past={{7000,59000},{8500,58000},{8200,53000},{7500,51000},
            {42000,50000},{39000,51000}};
    // Independent graph specification in incoming-edge orientation.
    const vector<vector<pair<U,U>>> incoming={
        {{0,3},{2,8}},{{1,3},{3,1}},{{0,1}},{{1,8}},{{4,8}},{{5,8}}};
    auto expected=g.past;
    U empty=0,changed=0;
    for(U round=0;round<2;++round) {
        auto next=expected;
        for(U v=0;v<6;++v) {
            I lo=grid,hi=0;
            for(auto [w,a]:incoming[v]) {
                lo=min(lo,floorRef(grid*grid,I(a)*grid+expected[w].hi));
                hi=max(hi,-floorRef(-grid*grid,I(a)*grid+expected[w].lo));
            }
            lo=max(lo,I(expected[v].lo));
            hi=min(hi,I(expected[v].hi));
            if(lo>=hi) { ++empty; continue; }
            if(lo!=expected[v].lo || hi!=expected[v].hi) ++changed;
            next[v]={uint16_t(lo),uint16_t(hi)};
        }
        expected.swap(next);
    }
    check(empty && changed);
    g.tighten(2);
    for(U v=0;v<6;++v)
        check(g.past[v].lo==expected[v].lo && g.past[v].hi==expected[v].hi);
    cout<<"tight=2: 6 vertices, "<<changed<<" contractions, "<<empty<<" empty intersections retained\n";
}
void run() {
    twoRounds();
    roundTrip({1,4},{1,2});
    roundTrip({1,9},{9,10});
    roundTrip({123456,1000001},{123457,1000001});
    for(U a=1;a<=8;++a) for(U i=7281;i<=58982;++i)
        roundTrip({65536,a*65536+i+1},{65536,a*65536+i});
    // An open upper endpoint at exactly -32 must produce -33.
    Test neg{256,2,3,1,1};
    check(neg.term({1,5},false)==-32 && neg.term({1,5},false,true)==-33);
    verify(neg,{{1,5},{1,4}});
    Interval spans[]={{{1,9},{9,10}},{{1,4},{1,2}},{{1,5},{2,5}},
                      {{7281,65536},{58983,65536}},{{32767,65536},{32768,65536}}};
    L crossings=0;
    for(U q=2;q<=(1u<<18);q*=2) {
        for(auto x:spans) verify({q,0,0,0,0},x);
        for(U a=1;a<=8;++a) for(U t=1;34ull*t*t<18ull*q && 17ull*t<2ull*q;++t)
            for(U s=1;s<a*t;++s) {
                U u=a*t-s;
                if(17ull*s*u>=L(a)*q || gcd(s,t)!=1) continue;
                U c=0;
                while((s*c+1)%t) ++c;
                ++crossings;
                for(auto x:spans) verify({q,s,t,u,c},x);
            }
    }
    // Strict > cap, including equality and a one-unit excess at fixed q.
    Table t(16,16);
    Test axis{16,0,0,0,0};
    t.list.push_back({axis,0});
    t.head[t.stride]=ix(t.list.size());
    Interval tiny{{1,64},{2,64}},one{{4,64},{5,64}};
    check(t.possible(1,0,tiny,tiny));
    check(!t.possible(1,0,tiny,one));
    check(exactUpper>0 && negative>0);
    cout<<"outward intervals="<<comparisons<<", crossings="<<crossings
        <<", floor endpoints="<<endpoints<<", exact open upper="<<exactUpper
        <<", negative="<<negative<<"\ncap=16, q=2^1..2^18, cutoff equality and excess passed\n";
}
}
int main() {
    try { run(); return 0; }
    catch(const std::exception& e) { std::cerr<<e.what()<<"\n"; return 1; }
}
