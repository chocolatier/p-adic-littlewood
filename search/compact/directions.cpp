// A symmetric presentation of three transverse center lines through
// depth h. This tests selected local necessary conditions followed by
// actual doubling on one distinguished arm. See COMPACT.md.
#define MIRROR_LIBRARY
#include "mirror.cpp"
#include <numeric>

namespace directions {
constexpr U MAX_A=10;
constexpr U MAX_Q=64;
struct Point { U x,y; };
static U flag(U x) { return 1u<<x; }
static bool has(U set,U x) { return (set&flag(x))!=0; }
struct Ratio {
    U n,d;
    bool operator<(Ratio z) const { return L(n)*z.d<L(z.n)*d; }
};
// Coordinates of the reduced endpoints are x=1/theta, y=-eta.
// The transformation on y is the one on x for the dual state.
// Numerators and denominators grow by at most a factor 3 per lift.
struct Interval {
    Ratio lo,hi;
    bool push(B s,U cap) {
        if (s==S) lo=max(lo,Ratio{1,2});
        if (!(lo<hi)) return false;
        auto f=[s](Ratio z)->Ratio {
            auto [n,d]=z;
            check(n<=d && d<1000000);
            if (s==D) return {n,2*d};
            if (s==A) return {n,2*d+n};
            if (s==F) return {2*n,d};
            if (s==S) return {2*n-d,d};
            check(s==W);
            return {d-n,d+n};
        };
        lo=f(lo); hi=f(hi);
        if (s==W) swap(lo,hi);
        lo=max(lo,Ratio{1,cap+1});
        hi=min(hi,Ratio{cap+1,cap+2});
        return lo<hi;
    }
};
struct Box { Interval right,left; };
static Point step(B s,Point a) {
    U x=a.x,y=a.y;
    switch(s) {
        case D: return {2*x,y};
        case A: return {2*x+y,y};
        case F: return {x,2*y};
        case S: return {x,2*y-x};
        default: check(s==W);return {x+y,x-y};
    }
}
struct Model {
    U cap,h,Q,A,b,count;
    bool cross,weak;
    struct Crossing { U s,t,u,c; };
    vector<Crossing> columns[MAX_A+1];
    // The t-th triple contains one lift of each of the three mod-2 lines.
    vector<array<Point,3>> lines;
    vector<array<U,MAX_A+1>> shift;
    vector<U> power;
    vector<U> star;
    vector<array<array<U,MAX_A+1>,MAX_A+1>> next;
    U index[MAX_Q][MAX_Q]{};
    explicit Model(U cap,U depth,bool cross,bool weak):
        cap(cap),h(depth),Q(1u<<depth),A(cap/2),b(Q/2),count(b*b*b),cross(cross),weak(weak),
        lines(count),shift(count),power(count),star(count),next(count) {
        check(depth>=2 && depth<=6 && cap>=4 && A<=MAX_A);
        if (cross && !weak) for (U a=1;a<=A;++a) {
            // A sign crossing has s+u=a t. A failure would require
            // (at-1)(C+1) <= su(C+1) < a Q.
            for (U t=1;(a*t-1)*(cap+1)<a*Q;++t) for (U s=1;s<a*t;++s) {
                U u=a*t-s;
                if (s*u*(cap+1)>=a*Q || gcd(s,t)!=1) continue;
                U c=0;
                while ((s*c+1)%t) ++c;
                check(c<t);
                columns[a].push_back({s,t,u,c});
            }
        }
        // Line indices 0..b-1 lift (1,0), b..2b-1 lift (1,1), the
        // remaining b lift (0,1). Mark every unit multiple explicitly.
        auto representative=[&](U j) {
            return j<b ? Point{1,2*j} : j<2*b ? Point{1,2*(j-b)+1} : Point{2*(j-2*b),1};
        };
        for (U j=0;j<3*b;++j) {
            Point v=representative(j);
            for (U k=1;k<Q;k+=2) index[v.x*k%Q][v.y*k%Q]=j+1;
        }
        for (U t=0;t<count;++t) {
            U z=t;
            for (U i=0;i<3;++i) {
                lines[t][i]=representative(i*b+z%b);
                z/=b;
            }
            power[t]=annihilator(t,{1,0});
            star[t]=transform(t,[](Point p){return Point{0u-p.y,p.x};});
            check(star[t]!=t);
            for (U a=1;a<=A;++a) {
                shift[t][a]=transform(t,[a](Point p){return Point{p.y,p.x-a*p.y};});
                for (U l=1;l<=A;++l) for (U r=1;r<=A;++r)
                    if (allowed(t,l,a,r)) next[t][a][l]|=flag(r);
            }
        }
        for (U t=0;t<count;++t) {
            check(star[star[t]]==t);
            for (U a=1;a<=A;++a) {
                U u=star[shift[t][a]];
                check(shift[u][a]==star[t]);
                for (U l=1;l<=A;++l) for (U r=1;r<=A;++r)
                    check(has(next[t][a][l],r)==has(next[u][a][r],l));
            }
        }
    }
    U annihilator(U t,Point v) const {
        for (Point w:lines[t]) {
            U k=w.x*v.y-w.y*v.x;
            if (!(k&1)) return min(Q,(k|Q)&(0u-(k|Q)));
        }
        check(false);
        return 0;
    }
    template<class F> U transform(U t,F f) const {
        U seen=0,out=0;
        for (Point v:lines[t]) {
            Point p=f(v);
            U k=index[p.x%Q][p.y%Q];
            check(k);
            --k;
            U i=k/b;
            seen|=flag(i);
            out+=(k%b)*(i==0 ? 1 : i==1 ? b : b*b);
        }
        check(seen==7 && out<count);
        return out;
    }
    bool allowed(U t,U l,U a,U r) const {
        U q=power[t];
        if (q*a>cap) return false;
        if (weak) return true;
        if (q*a+q/(l+1)+q/(r+1)>cap) return false;
        if (!cross) return true;
        // The tail [0;d,...] is strictly less than (A+1)/(d(A+1)+1).
        // Apply the sign-crossing floor test with signed integer floors.
        auto lower=[&](U z,U s,U m,int c,U d)->int64_t {
            int64_t w=d*(A+1)+1, v=s*w+m*(A+1);
            int64_t n=z*(w+c*v), den=m*v;
            return n>=0 ? n/den : -((-n+den-1)/den);
        };
        for (auto [s,m,u,c]:columns[a]) {
            U z=annihilator(t,{s,m});
            if (s*u*(cap+1)>=a*z) continue;
            if (lower(z,s,m,int(c),l)+lower(z,u,m,-int(c),r)>cap) return false;
        }
        return true;
    }
    // For a cut with lines t and adjacent digits x,y, next[t][y][x]
    // records the valid right neighbors of y. Its mirrored counterpart
    // records valid left neighbors of x. Factor that table into disjoint
    // rectangles on which these choices are unambiguous.
    using Rectangles=vector<pair<U,U>>;
    Rectangles split(U t) const {
        using Signature=array<U,MAX_A+1>;
        map<Signature,U> rows;
        for (U x=1;x<=A;++x) {
            Signature s{};
            for (U y=1;y<=A;++y)
                if (next[star[t]][x][y]) s[y]=next[t][y][x];
            rows[s]|=flag(x);
        }
        Rectangles cuts;
        for (auto& [s,p]:rows) {
            map<Signature,U> cols;
            for (U y=1;y<=A;++y) if (s[y]) {
                Signature z{};
                for (U x=1;x<=A;++x) if (has(p,x)) z[x]=next[star[t]][x][y];
                cols[z]|=flag(y);
            }
            for (auto& entry:cols) cuts.emplace_back(p,entry.second);
        }
        return cuts;
    }
    struct Cut { U t,p,q; };
    Interval hull(U mask) const {
        U first=1,last=A;
        check(mask);
        while (!has(mask,first)) ++first;
        while (!has(mask,last)) --last;
        return {{A+2,last*(A+2)+A+1},{A+1,first*(A+1)+1}};
    }
    Graph initial(const Machine& m,vector<U>& triples,vector<Box>& boxes,bool range) const {
        vector<Cut> cuts;
        vector<vector<U>> at(count);
        for (U t=0;t<count;++t) if (t<star[t]) {
            auto a=split(t),z=split(star[t]);
            if (a.size()>z.size()) {
                a.clear();
                for (auto [p,q]:z) a.emplace_back(q,p);
            }
            for (auto [p,q]:a) {
                at[t].push_back(index32(cuts.size()));
                cuts.push_back({t,p,q});
                at[star[t]].push_back(index32(cuts.size()));
                cuts.push_back({star[t],q,p});
            }
        }
        for (U t=0;t<count;++t) for (U x=1;x<=A;++x) for (U y=1;y<=A;++y) {
            U owners=0;
            for (U j:at[t]) owners+=has(cuts[j].p,x)&&has(cuts[j].q,y);
            check(owners==U(bool(next[t][y][x]) && bool(next[star[t]][x][y])));
        }
        Graph g;
        for (U i=0;i<cuts.size();++i) {
            Cut c=cuts[i];
            g.vertex(i^1,0);
            triples.push_back(c.t);
            if (range) boxes.push_back({hull(c.q),hull(c.p)});
            for (U a=1;a<=A;++a) if (has(c.q,a)) {
                for (U j:at[shift[c.t][a]]) if (has(cuts[j].p,a)) {
                    bool good=false,bad=false;
                    for (U l=1;l<=A;++l) if (has(c.p,l))
                        for (U r=1;r<=A;++r) if (has(cuts[j].q,r))
                            (has(next[c.t][a][l],r) ? good : bad)=true;
                    check(good!=bad);
                    if (good) g.append(m,j,{B(a)});
                }
            }
        }
        g.finish();
        return g;
    }
    // On the first lift pick the line killed by the initial residual
    // modulo 2. On subsequent lifts propagate its reduced image by
    // v -> M v / 2, keeping only choices for which this is integral.
    Graph start(const Machine& t,const Graph& g,U level,
                const vector<U>& triples,vector<Point>& chosen,vector<Box>& boxes) const {
        Product p(g,t);
        vector<U> id(p.size,NIL);
        vector<Point> pending;
        vector<Box> live;
        U mod=Q>>(level-1);
        check(mod>=2);
        for (U x=0;x<p.size;++x) {
            B s=p.cur(x);
            if (s>=5) continue;
            U u=p.base(x);
            Point v{};
            if (level==1) {
                for (Point z:lines[triples[u]])
                    if ((z.x&1)+2*(z.y&1)==kernel[s]) v=z;
            } else v=chosen[u];
            check((v.x|v.y)&1);
            Point z=step(s,v);
            if ((z.x|z.y)&1) continue;
            if (!boxes.empty()) {
                Box box=boxes[u];
                if (!box.right.push(s,cap) || !box.left.push(dual_state[s],cap)) continue;
                live.push_back(box);
            }
            id[x]=index32(pending.size());
            pending.push_back({z.x%mod/2,z.y%mod/2});
        }
        Graph result;
        vector<B> buf;
        for (U x=0;x<p.size;++x) if (id[x]!=NIL) {
            check(id[p.dual(x)]!=NIL && result.n()==id[x]);
            result.vertex(id[p.dual(x)],image[p.cur(x)]);
            p.for_targets(x,[&](U j,U y){
                if (id[y]==NIL) { check(!boxes.empty());return; }
                buf.clear();
                t.emit(g.digits,g.arcs[j].offset,g.end(j),p.cur(x),p.cur(y),buf);
                result.append(t,id[y],buf);
            });
        }
        chosen.swap(pending);
        boxes.swap(live);
        result.finish();
        return result;
    }
};
[[maybe_unused]] static void run(U cap,U h,U levels,U limit,bool audit,bool cross,bool weak,bool range) {
    Machine t(cap);
    Model model(cap,h,cross,weak);
    vector<U> triples;
    vector<Point> chosen;
    vector<Box> boxes;
    Graph g=model.initial(t,triples,boxes,range);
    for (U level=0;;++level) {
        if (audit) g.audit();
        cout<<(weak ? "weak" : cross ? "cross" : "floor")<<(range ? "+range" : "")<<','<<cap<<','<<h<<','<<level
            <<','<<g.n()<<','<<g.m()<<','<<g.digits.size()<<endl;
        if (!g.m()) {
            cerr<<"Three-direction filter stopped at level "<<level<<'\n';
            break;
        }
        if (level>=levels || g.m()>limit) {
            cerr<<"Probe limit, inconclusive\n"; break;
        }
        if (level<h) g=model.start(t,g,level+1,triples,chosen,boxes);
        else {
            Product p(g,t);
            p.peel(audit);
            p.select();
            g=p.compact();
        }
    }
}
}
#ifndef DIRECTIONS_LIBRARY
int main(int argc,char** argv) {
    if (argc<3) return 1;
    U cap=stoul(argv[1]),h=stoul(argv[2]);
    U levels=argc>3 ? stoul(argv[3]) : 60;
    U limit=argc>4 ? stoul(argv[4]) : 300000;
    bool audit=false,cross=true,weak=false,range=false;
    for (int i=5;i<argc;++i) {
        string arg=argv[i];
        if (arg=="--audit") audit=true;
        else if (arg=="--weak") weak=true;
        else if (arg=="--floor") cross=false;
        else if (arg=="--range") range=true;
        else return 1;
    }
    check(cap>=4 && cap<=21 && h>=2 && h<=6);
    cout<<"mode,C,depth,level,vertices,edges,digits"<<endl;
    directions::run(cap,h,levels,limit,audit,cross,weak,range);
}
#endif
