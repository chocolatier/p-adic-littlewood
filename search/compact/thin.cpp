// Inexpensive overapproximation of the center graph on large layers.
// The bounds and the eightfold graph are kept implicit until emission.
#define EQUI_LIBRARY
#define EQUI_WIDE_ID
#define EQUI_MAPPED
#include "equi.cpp"
#include "cuts.hpp"

namespace equi {
// Arc consistency on the lift bits. The image tables encode the eight
// singleton transitions of each gate together with all of their unions.
struct MaskMap {
    B image[64][256]{},pre[64][256]{};
    MaskMap() {
        for (U i=0;i<64;++i) {
            Gate z{255,B(i)};
            for (U x=0;x<256;++x) for (U c=0;c<8;++c) {
                U d=z.apply(c);
                if (x&(1u<<c)) image[i][x]|=B(1u<<d);
                if (x&(1u<<d)) pre[i][x]|=B(1u<<c);
            }
            for (U x=0;x<256;++x) check(pre[i][image[i][x]]==x);
        }
    }
};
static void mask_peel(Lift& p,L held) {
    static const MaskMap table;
    const Layer& g=p.base;
    vector<L> todo;
    // Delete any of the candidate bits that have lost their last
    // continuation from v. An unprocessed neighbor still has its old
    // mask and will account for all its subsequent deletions.
    auto support=[&](U v,U wanted) {
        U ok=0;
        for (U k=g.row[v];k<g.row[v+1];++k) {
            Gate h=p.gate[k];
            if (!(h.mask&wanted)) continue;
            ok|=h.mask&table.pre[h.code][p.live[g.dest(k)/2]];
            if ((ok&wanted)==wanted) break;
        }
        return ok;
    };
    auto lose=[&](U i,U bits){
        if (todo.size()==todo.capacity()) workspace(held+24*todo.size()+1024,"mask stack");
        p.live[i]&=B(~bits);
        todo.push_back((L(i)<<8)|bits);
    };
    for (U i=0;i<p.live.size();++i) {
        U x=p.live[i];
        if (!x) continue;
        U y=x&support(2*i,x);
        if (y) y&=support(2*i+1,y);
        if (y!=x) lose(i,x^y);
        while (!todo.empty()) {
            L job=todo.back();todo.pop_back();
            U j=U(job>>8),delta=U(job&255);
            // The two outgoing rows of a pair are all the reversed
            // continuations into the pair. Recheck only affected bits.
            for (U k=g.row[2*j];k<g.row[2*j+2];++k) {
                Gate h=p.gate[k];
                if (!(delta&h.mask)) continue;
                U w=g.dest(k),q=w/2;
                if (q>i) continue;
                U bits=p.live[q]&table.image[h.code][delta&h.mask];
                if (!bits) continue;
                U r=w^1;
                if (g.row[r+1]-g.row[r]>1) bits&=~support(r,bits);
                if (bits) lose(q,bits);
            }
        }
    }
    for (U i=0;i<p.live.size();++i) {
        check(L(p.rank[i])+pop(p.live[i])<=NIL/2);
        p.rank[i+1]=p.rank[i]+pop(p.live[i]);
    }
}
// Process each initial dead end immediately, marking both orientations
// inactive before scanning its incoming edges. Only the descendants of
// a single deletion need be queued at any time.
static void stream_peel(Lift& p,L held) {
    if (p.degree.empty()) return mask_peel(p,held);
    vector<L> todo;
    auto push=[&](L x){
        if (todo.size()==todo.capacity()) workspace(held+24*todo.size()+1024,"deletion stack");
        todo.push_back(x);
    };
    for (U v=0;v<p.base.n();++v) for (U c=0;c<8;++c) {
        if (p.degree[v][c] || !p.degree[v^1][c]) continue;
        push(8*L(v)+c);
        while (!todo.empty()) {
            L x=todo.back();todo.pop_back();
            p.degree[U(x/8)^1][U(x%8)]=0;
            p.each(U(x/8)^1,U(x%8),[&](U w,U d,U){
                if (!p.degree[w][d] || !p.degree[w^1][d]) return;
                if (!--p.degree[w^1][d]) push(8*L(w^1)+d);
            });
        }
    }
    for (U i=0;i<p.live.size();++i) {
        U z=0;
        for (U c=0;c<8;++c) if (p.degree[2*i][c] && p.degree[2*i+1][c]) z|=1u<<c;
        check(L(p.rank[i])+pop(z)<=NIL/2);
        p.live[i]=B(z);p.rank[i+1]=p.rank[i]+pop(z);
    }
}
struct Thin {
    Lift& p;
    const Layer& g;
    const CutTable& t;
    vector<Bounds> box;
    bool audit;
    L held;
    explicit Thin(Lift& p,const CutTable& t,bool audit):p(p),g(p.base),t(t),audit(audit),
        held(g.bytes()+t.bytes()+(p.degree.empty()?3:7)*L(g.n())+2*L(g.m())) {
        workspace(held+8*L(p.rank.back()),"inherited intervals");
        box.reserve(2*p.rank.back());
        active([&](U v,U){ box.push_back(g.prior(v)); });
        check(box.size()==2*p.rank.back());
    }
    template<class F> void active(F f) const {
        for (U i=0;i<p.live.size();++i) for (U c=0;c<8;++c) if (p.live[i]&(1u<<c)) {
            f(2*i,c);f(2*i+1,c);
        }
    }
    Rows lift(U v,U c) const {
        Rows r=g.even[v/2].lift(c,t.Q);
        return (v&1) ? r.star(t.Q) : r;
    }
    // Restrict the left interval to values that pass each individual
    // floor test for some right coordinate. Different right coordinates
    // are permitted here, giving a necessary condition.
    bool clip(U a,Rows r,Interval& l,Interval right) const {
        if (t.fast()) return t.clip(a,r,l,right);
        return t.each(a,r,[&](const Test& e) {
            auto [lo,hi]=e.range(l,true);
            I bound=e.bound(a,t.cap)-e.range(right,false).first;
            if (lo>bound) return false;
            if (hi>bound) {
                Point x=e.jump(bound+1);
                check(l.contains(x));
                if (e.t) l.lo=x; else l.hi=x;
            }
            return true;
        });
    }
    // Each incoming edge supplies an enclosure of possible pasts via
    // the previous digit. Tighter earlier bounds may be used immediately.
    void propagate(bool use_clip) {
        active([&](U v,U c) {
            Bounds b;
            U id=p.vertex(v,c);
            Interval right=box[id^1].get();
            p.each(v^1,c,[&](U w,U d,U a){
                if (!(p.live[w/2]&(1u<<d))) return;
                Interval l=box[p.vertex(w^1,d)].get();
                if (use_clip && !clip(a,lift(w^1,d),l,right)) return;
                b.add({l.hi.shift(a),l.lo.shift(a)});
            });
            Bounds& z=box[id];
            U l=max(z.lo,b.lo),h=min(z.hi,b.hi);
            if (l<h) z={uint16_t(l),uint16_t(h)};
        });
    }
    void filter() {
        // Re-evaluate the current masks against fixed bounds in both
        // orientations before invoking paired deletion.
        fill(p.degree.begin(),p.degree.end(),DegreeRow{});
        active([&](U v,U c){
            Rows r=lift(v,c);
            Interval l=box[p.vertex(v,c)].get();
            for (U k=g.row[v];k<g.row[v+1];++k) {
                Gate& z=p.gate[k];
                if (!(z.mask&(1u<<c))) continue;
                U w=g.dest(k),a=digit(g.arc[k]),d=z.apply(c);
                bool ok=p.live[w/2]&(1u<<d);
                if (ok) {
                    auto right=box[p.vertex(w^1,d)].get();
                    if (t.fast()) ok=t.possible(a,r,l,right);
                    else ok=t.each(a,r,[&](const Test& e) {
                        return e.range(l,true).first+e.range(right,false).first<=e.bound(a,t.cap);
                    });
                }
                if (!ok) z.mask&=B(~(1u<<c));
                else if (!p.degree.empty()) ++p.degree[v][c];
            }
        });
        if (audit) active([&](U v,U c){
            p.each(v,c,[&](U w,U d,U a){
                check(p.live[w/2]&(1u<<d));
                U n=0;
                p.each(w^1,d,[&](U u,U b,U e){n+=u==(v^1)&&b==c&&e==a;});
                check(n==1);
            });
        });
        L cost=held+4*box.capacity()+L(g.n());
        workspace(cost,"implicit interval peeling");
        vector<B> old=move(p.live);
        if (p.degree.empty()) p.live=old;
        else p.live.resize(old.size());
        stream_peel(p,cost);
        U before=0,after=0;
        for (U i=0;i<old.size();++i) {
            check(!(p.live[i]&~old[i]));
            for (U c=0;c<8;++c) if (old[i]&(1u<<c)) {
                if (p.live[i]&(1u<<c)) {
                    box[after++]=box[before];box[after++]=box[before+1];
                }
                before+=2;
            }
        }
        check(before==box.size() && after==2*p.rank.back());
        box.resize(after);
    }
    Layer finish(U budget) {
        L edges=0;
        active([&](U v,U c){ edges+=p.count_out(v,c); });
        workspace(held+4*box.capacity()+20*L(p.rank.back())+4*edges,"implicit output");
        Layer h=p.emit(budget);
        h.past=move(box);
        if (h.past.size()<h.past.capacity()/2) h.past.shrink_to_fit();
        return h;
    }
    // Write directly from live masks and the parent graph. Each full
    // output chunk has an even number of 32-bit units for the checksum.
    void stream(Snapshot snap,U k,U part,Result& z) {
        L count=0;
        active([&](U v,U c){count+=p.count_out(v,c);});
        U n=2*p.rank.back(),m=ix(count);
        bool high=n>(1u<<EXT_BITS);
        if (!Snapshot::state_size(n,high) || m<n)
            throw runtime_error("target range, n="+to_string(n)+" m="+to_string(m));
        size_t extra=high ? (count+15)/16 : 0;
        workspace(held+4*box.capacity()+4*extra+(32u<<20),"streaming output");
        vector<U> upper(extra);
        fstream f;
        f.exceptions(ios::badbit|ios::failbit);
        f.open(snap.prefix+"."+to_string(k)+".dat",ios::binary|ios::out|ios::trunc);
        array<U,5> tag{high ? EXT_TAG : 0x45515531u,t.cap,k,0,part};
        snap.checksum=0;
        snap.array_io(f,tag.data(),tag.size(),false);
        snap.array_io(f,&n,1,false);snap.array_io(f,&m,1,false);
        vector<U> tmp;
        constexpr U chunk=1u<<20;
        tmp.reserve(chunk);
        auto flush=[&](){
            snap.array_io(f,tmp.data(),tmp.size(),false);tmp.clear();
        };
        auto put=[&](U x) {
            tmp.push_back(x);
            if (tmp.size()==chunk) flush();
        };
        U num=0;
        active([&](U v,U c){put(num);num+=p.count_out(v,c);});
        check(num==m);put(num);flush();
        num=0;
        active([&](U v,U c){
            U left=num;
            p.each(v,c,[&](U w,U d,U a){
                if (!(p.live[w/2]&(1u<<d))) return;
                U j=p.vertex(w,d);
                check(j<n);
                if (high) upper[num/16]|=(j>>EXT_BITS)<<(2*(num&15));
                put(pack(j&((1u<<EXT_BITS)-1),a));++num;
            });
            check(num-left==p.count_out(v,c));
        });
        check(num==m);flush();
        num=0;
        active([&](U v,U c){
            if (v&1) return;
            Rows r=lift(v,c);
            put(r.x);put(r.y);put(r.z);++num;
        });
        check(num==n/2 && box.size()==n);flush();
        snap.array_io(f,box.data(),box.size(),false);
        if (high) snap.array_io(f,upper.data(),upper.size(),false);
        f.write(reinterpret_cast<char*>(&snap.checksum),8);
        f.close();
        z.n=n;z.m=z.kept=m;z.cycles=z.branches=-1;
    }
};
struct Options {
    U cap=16,part=2,levels=18,exact=8,resume_below=2000000,passes=2;
    U budget=900000000;
    U pre_tight=0;
    bool audit=false,clip=true,stream=false,masks=false,cuts=false;
    Snapshot snap;
};
static Layer sparse(Layer g,U k,const Options& o,Result& z) {
    U q=1u<<k;
    CutTable table(o.cap,q,o.cuts);
    Layer h;
    L cost=table.bytes()+g.bytes()+(o.masks?3:7)*L(g.n())+2*L(g.m());
    workspace(cost,"implicit product");
    {
        Lift p(g,table,o.audit,o.part,o.masks);
        if (o.masks) fill(p.live.begin(),p.live.end(),B(255));
        stream_peel(p,cost);
        z.raw_n=2*p.rank.back();
        Thin job(p,table,o.audit);
        job.held-=4*g.past.capacity();
        vector<Bounds>().swap(g.past);
        L raw_edges=0;
        job.active([&](U v,U c){raw_edges+=p.count_out(v,c);});
        z.raw_m=ix(raw_edges);
        for (U step=0;step<o.passes && p.rank.back();++step) {
            job.propagate(o.clip);
            job.filter();
        }
        if (o.stream && 2*p.rank.back()>o.resume_below) {
            job.stream(o.snap,k,o.part,z);
            return Layer{};
        }
        h=job.finish(o.budget);
    }
    g=Layer{};
    if (o.audit) h.validate(q);
    if (h.n()<=o.resume_below) {
        Partition parts(h,table,4);
        Graph exact=parts.refine(o.budget);
        if (o.audit) exact.audit();
        U rn=z.raw_n,rm=z.raw_m;
        Layer result=project(parts,exact,false,0,z);
        z.raw_n=rn;z.raw_m=rm;
        if (o.audit) result.validate(q);
        return result;
    }
    z.n=h.n();z.m=h.m();z.kept=h.m();
    z.cycles=z.branches=-1;
    return h;
}
[[maybe_unused]] static bool run(Options o,ostream& log) {
    auto start=chrono::steady_clock::now();
    Layer g;
    log<<"C,part,level,raw_vertices,raw_edges,vertices,edges,cycles,branches,kept,projected_vertices,projected_edges,estimate_bytes,seconds"<<endl;
    if (o.snap.resume) {
        o.snap.transfer(g,o.cap,o.snap.resume,false,o.part,true);
        g.tighten(o.pre_tight);
        if (o.audit) g.validate(1u<<o.snap.resume);
    }
    for (U k=o.snap.resume ? o.snap.resume+1 : 2;k<=o.levels;++k) {
        Result z;
        estimated=0;
        U q=1u<<k;
        if (k<=o.exact)
            g=next(move(g),o.cap,q,o.audit,false,o.budget,4,o.part,3000000,z);
        else g=sparse(move(g),k,o,z);
        bool streamed=g.row.size()==0;
        if (!streamed) {
            g.tighten(o.snap.tight);
            if (o.snap.start && k>=o.snap.start && g.m()) o.snap.transfer(g,o.cap,k,false,o.part,false);
        }
        double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        log<<o.cap<<','<<o.part<<','<<k<<','<<z.raw_n<<','<<z.raw_m<<','<<z.n<<','<<z.m<<','
            <<z.cycles<<','<<z.branches<<','<<z.kept<<','<<(streamed?z.n:g.n())<<','<<(streamed?z.m:g.m())<<','
            <<estimated<<','<<elapsed<<endl;
        if (streamed) {check(k==o.levels && o.stream && z.m);break;}
        if (!g.m()) return true;
    }
    return false;
}
}
#ifndef THIN_LIBRARY
int main(int argc,char** argv) {
    using namespace equi;
    try {
        if (argc<3) return 1;
        Options o;
        o.cap=stoul(argv[1]);o.part=stoul(argv[2]);
        o.snap.tight=2;
        string path;
        for (int i=3;i<argc;++i) {
            string arg=argv[i];
            if (arg=="--audit") o.audit=true;
            else if (arg=="--masks") o.masks=true;
            else if (arg=="--cuts") o.cuts=true;
            else if (arg=="--no-clip") o.clip=false;
            else if (arg=="--map") o.snap.map_input=true;
            else if (arg=="--map-bounds") o.snap.map_input=o.snap.map_bounds=true;
            else if (arg=="--stream") o.stream=true;
            else if (arg=="--levels" && i+1<argc) o.levels=stoul(argv[++i]);
            else if (arg=="--exact" && i+1<argc) o.exact=stoul(argv[++i]);
            else if (arg=="--passes" && i+1<argc) o.passes=stoul(argv[++i]);
            else if (arg=="--small" && i+1<argc) o.resume_below=stoul(argv[++i]);
            else if (arg=="--memory" && i+1<argc) max_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--reserve" && i+1<argc) reserve_bytes=L(stoul(argv[++i]))<<20;
            else if (arg=="--save" && i+2<argc) {
                o.snap.prefix=argv[++i];o.snap.start=stoul(argv[++i]);
            }
            else if (arg=="--resume" && i+1<argc) o.snap.resume=stoul(argv[++i]);
            else if (arg=="--tight" && i+1<argc) o.snap.tight=stoul(argv[++i]);
            else if (arg=="--pre-tight" && i+1<argc) o.pre_tight=stoul(argv[++i]);
            else if (arg=="--log" && i+1<argc) path=argv[++i];
            else return 1;
        }
        check(o.cap>=4 && o.cap<=17 && o.levels>=2 && o.levels<=18 && o.part<=2 && o.exact>=2);
        for (U d:{0u,1u,(1u<<28)-1,(1u<<28),(1u<<28)+1,MAXV-1})
            for (U a=1;a<=8;++a) check(to(pack(d,a))==d && digit(pack(d,a))==a);
        check(!o.snap.resume || (!o.snap.prefix.empty() && o.snap.resume>=2 && o.snap.resume<o.levels));
        check(!o.snap.map_bounds || !o.pre_tight);
        check(!o.stream || (o.snap.resume+1==o.levels && o.levels>o.exact &&
                            o.snap.start>0 && o.snap.start<=o.levels));
        ofstream log;
        if (!path.empty()) {log.exceptions(ios::badbit|ios::failbit);log.open(path);}
        if (run(o,path.empty()?cout:log)) return 0;
        cerr<<"Depth limit, inconclusive\n";
    } catch (const exception& e) {cerr<<e.what()<<", inconclusive\n";}
    return 2;
}
#endif
