// Exact simultaneous tests at all depths <= h using the rational
// discontinuities in DIRECTION-SEARCH.md sec. 11. See COMPACT.md.
#define DIRECTIONS_LIBRARY
#include "directions.cpp"

namespace directions {
struct Farey : Model {
    using Band=pair<uint16_t,uint16_t>; // half-open interval of bucket IDs
    using Signature=array<Band,MAX_A+1>;
    using Key=array<U,MAX_A+1>;
    struct Memory {
        vector<Signature> row;
        vector<U> color,rep;
        vector<Interval> hull;
    };
    vector<Ratio> cuts,probe;
    vector<Key> push;
    vector<Memory> side;
    U cells=0;
    explicit Farey(U cap,U depth,bool audit):Model(cap,depth,true,false),side(count) {
        check(depth<=5);
        Ratio lo{1,A+1},hi{A+1,A+2};
        cuts.push_back(lo);cuts.push_back(hi);
        for (U d=2;d<=Q;++d) for (U n=1;n<d;++n) {
            Ratio x{n,d};
            if (lo<x && x<hi && gcd(n,d)==1) cuts.push_back(x);
        }
        sort(cuts.begin(),cuts.end());
        cells=index32(cuts.size()-1);
        check(cells<65535);
        push.resize(cells);
        for (U i=0;i<cells;++i) {
            Ratio x=cuts[i],y=cuts[i+1],m{x.n+y.n,x.d+y.d};
            check(x<m && m<y);
            probe.push_back(m);
            for (U a=1;a<=A;++a) {
                auto f=[a](Ratio z)->Ratio { return {z.d,a*z.d+z.n}; };
                auto j=lower_bound(cuts.begin(),cuts.end(),f(m))-cuts.begin();
                check(j>0 && size_t(j)<cuts.size());
                check(!(f(y)<cuts[j-1]) && !(cuts[j]<f(x)));
                push[i][a]=U(j-1);
            }
        }
        for (U t=0;t<count;++t) {
            auto& s=side[t];
            map<Signature,U> id;
            s.row.resize(cells);
            s.color.resize(cells);
            for (U i=0;i<cells;++i) {
                for (U a=1;a<=A;++a) {
                    Band bnd=band(t,i,a);
                    s.row[i][a]=bnd;
                    if (audit && cells<=80) for (U j=0;j<cells;++j)
                        check(hit(bnd,j)==(axis(t,a,probe[i],probe[j]) &&
                                            crossing(t,a,probe[i],probe[j])));
                }
                s.color[i]=id.emplace(s.row[i],index32(id.size())).first->second;
            }
        }
        refine();
    }
    static bool hit(Band bnd,U j) { return bnd.first<=j && j<bnd.second; }
    bool axis(U t,U a,Ratio x,Ratio y) const {
        U q=power[t];
        return q*a+q*x.n/x.d+q*y.n/y.d<=cap;
    }
    bool crossing(U t,U a,Ratio x,Ratio y) const {
        auto term=[](U q,U s,U m,int c,Ratio r)->int64_t {
            int64_t d=s*r.d+m*r.n;
            int64_t n=q*(r.d+c*d),den=m*d;
            return n>=0 ? n/den : -((-n+den-1)/den);
        };
        for (auto [s,m,u,c]:columns[a]) {
            U z=annihilator(t,{s,m});
            if (s*u*(cap+1)>=a*z) continue;
            if (term(z,s,m,int(c),x)+term(z,u,m,-int(c),y)>cap) return false;
        }
        return true;
    }
    Band band(U t,U i,U a) const {
        // As the right coordinate increases, the axis test goes from
        // allowed to forbidden. Each crossing test goes the other way.
        auto first=[&](auto ok) {
            U l=0,r=cells;
            while (l<r) {
                U m=(l+r)/2;
                if (ok(probe[m])) r=m; else l=m+1;
            }
            return l;
        };
        Ratio x=probe[i];
        if (!axis(t,a,x,probe[0])) return {};
        U r=first([&](Ratio y){return !axis(t,a,x,y);});
        U l=columns[a].empty() ? 0 : first([&](Ratio y){return crossing(t,a,x,y);});
        if (l>=r) return {};
        return {uint16_t(l),uint16_t(r)};
    }
    void refine() {
        vector<vector<U>> next_color(count,vector<U>(cells));
        for (;;) {
            bool done=true;
            for (U t=0;t<count;++t) {
                auto& s=side[t];
                map<Key,U> id;
                for (U i=0;i<cells;++i) {
                    Key k{};
                    k[0]=s.color[i];
                    for (U a=1;a<=A;++a) if (s.row[i][a].second)
                        k[a]=side[shift[t][a]].color[push[i][a]]+1;
                    next_color[t][i]=id.emplace(k,index32(id.size())).first->second;
                }
                if (next_color[t]!=s.color) done=false;
            }
            if (done) break;
            for (U t=0;t<count;++t) side[t].color.swap(next_color[t]);
        }
        for (U t=0;t<count;++t) {
            auto& s=side[t];
            for (U i=0;i<cells;++i) {
                U k=s.color[i];
                if (k==s.rep.size()) {
                    s.rep.push_back(i);
                    s.hull.push_back({cuts[i],cuts[i+1]});
                } else {
                    check(k<s.rep.size());
                    U j=s.rep[k];
                    check(s.row[i]==s.row[j]);
                    for (U a=1;a<=A;++a) if (s.row[i][a].second) {
                        auto& c=side[shift[t][a]].color;
                        check(c[push[i][a]]==c[push[j][a]]);
                    }
                    s.hull[k].hi=cuts[i+1];
                }
            }
        }
    }
    Graph exact(const Machine& m,vector<U>& triples,vector<Box>& boxes) const {
        vector<U> offset(count);
        auto size=[&](U t) { return index32(side[t].rep.size()); };
        U n=0;
        for (U t=0;t<count;++t) {
            offset[t]=n;
            n=index32(size_t(n)+size_t(size(t))*size(star[t]));
        }
        auto id=[&](U t,U x,U y) { return offset[t]+x*size(star[t])+y; };
        vector<vector<pair<U,B>>> edges(n);
        vector<U> rev(n),degree(n);
        for (U t=0;t<count;++t) {
            for (U x=0;x<size(t);++x) for (U y=0;y<size(star[t]);++y)
                rev[id(t,x,y)]=id(star[t],y,x);
            for (U a=1;a<=A;++a) {
                U u=shift[t][a],z=star[u];
                for (U x=0;x<size(t);++x) for (U y=0;y<size(z);++y) {
                    U i=side[t].rep[x],j=side[z].rep[y];
                    bool good=hit(side[t].row[i][a],j);
                    check(good==hit(side[z].row[j][a],i));
                    if (!good) continue;
                    U v=id(t,x,side[star[t]].color[push[j][a]]);
                    U w=id(u,side[u].color[push[i][a]],y);
                    edges[v].emplace_back(w,B(a));
                    ++degree[v];
                }
            }
        }
        // Remove dead ends before selecting the distinguished arm.
        vector<U> todo,rank(n,NIL);
        vector<B> live(n,1);
        for (U v=0;v<n;++v) if (!degree[v]) todo.push_back(v);
        while (!todo.empty()) {
            U v=todo.back();todo.pop_back();
            if (!live[v]) continue;
            live[v]=live[rev[v]]=0;
            for (U u:{v,rev[v]}) for (auto e:edges[u]) if (live[e.first]) {
                U w=rev[e.first];
                check(degree[w]);
                if (!--degree[w]) todo.push_back(w);
            }
        }
        U count_live=0;
        for (U v=0;v<n;++v) if (live[v]) rank[v]=count_live++;
        Graph g;
        for (U t=0;t<count;++t) for (U x=0;x<size(t);++x) for (U y=0;y<size(star[t]);++y) {
            U v=id(t,x,y);
            if (!live[v]) continue;
            check(g.n()==rank[v]);
            triples.push_back(t);
            boxes.push_back({side[star[t]].hull[y],side[t].hull[x]});
            g.vertex(rank[rev[v]],0);
            U before=g.m();
            for (auto [w,a]:edges[v]) if (live[w]) g.append(m,rank[w],{a});
            check(g.m()-before==degree[v] && degree[v]);
        }
        g.finish();
        return g;
    }
};
static void probe(U cap,U h,U levels,U limit,bool audit) {
    Machine t(cap);
    Farey model(cap,h,audit);
    vector<U> triples;
    vector<Point> chosen;
    vector<Box> boxes;
    Graph g=model.exact(t,triples,boxes);
    for (U level=0;;++level) {
        if (audit) g.audit();
        cout<<"farey,"<<cap<<','<<h<<','<<level<<','<<g.n()<<','<<g.m()<<','<<g.digits.size()<<endl;
        if (!g.m()) { cerr<<"Three-direction filter stopped at level "<<level<<'\n';break; }
        if (level>=levels || g.m()>limit) { cerr<<"Probe limit, inconclusive\n";break; }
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
#ifndef FAREY_LIBRARY
int main(int argc,char** argv) {
    if (argc<3) return 1;
    U cap=stoul(argv[1]),h=stoul(argv[2]);
    U levels=argc>3 ? stoul(argv[3]) : 60;
    U limit=argc>4 ? stoul(argv[4]) : 300000;
    bool audit=argc>5 && string(argv[5])=="--audit";
    check(cap>=4 && cap<=21 && h>=2 && h<=5);
    cout<<"mode,C,depth,level,vertices,edges,digits"<<endl;
    directions::probe(cap,h,levels,limit,audit);
}
#endif
