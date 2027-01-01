// Short return pairs for a sparse projected graph. Projection can create
// extra paths, so every proposed pair is checked again from its digits.
#define STAR_PATHS_LIBRARY
#include "star_paths.cpp"
#include <functional>
#include <queue>

namespace equi {
struct Link {
    U u,v;
    string word;
};
struct Short {
    const Layer& g;
    const Table& t;
    Access access;
    Finder test;
    vector<U> ids,root;
    vector<Link> edges;
    vector<vector<U>> out,in;
    U best=NIL,at=NIL,lower=NIL;
    string left,right;
    Short(const Layer& g,const Table& t):g(g),t(t),access{g,false,t.Q},
                                        test{access,t},ids(g.n(),NIL) {
        for (U v=0;v<g.n();++v) {
            auto degree=[&](U j) {return g.row[j+1]-g.row[j];};
            if (degree(v)>1 || degree(v^1)>1) {
                ids[v]=ix(root.size());root.push_back(v);
            }
        }
        out.resize(root.size());in.resize(root.size());
        for (U i=0;i<root.size();++i) {
            g.each(root[i],[&](U w,U a){
                string word(1,char('0'+a));
                while (ids[w]==NIL) {
                    U k=g.row[w];
                    check(k+1==g.row[w+1] && word.size()<g.n());
                    word+=char('0'+digit(g.arc[k]));
                    w=g.dest(k);
                }
                U j=ids[w],e=ix(edges.size());
                out[i].push_back(e);in[j].push_back(e);
                edges.push_back({i,j,move(word)});
            });
        }
    }
    void solve(U i) {
        if (out[i].size()<2) return;
        vector<U> d(root.size(),NIL),next(root.size(),NIL);
        using Item=pair<U,U>;
        priority_queue<Item,vector<Item>,greater<Item>> todo;
        d[i]=0;todo.push({0,i});
        U left_to_find=ix(out[i].size());
        while (!todo.empty() && left_to_find) {
            auto [dist,v]=todo.top();todo.pop();
            if (d[v]!=dist) continue;
            if (dist>=best) break;
            for (U e:in[v]) {
                const Link& z=edges[e];
                if (z.u==i) --left_to_find;
                U x=ix(dist+z.word.size());
                if (x<d[z.u]) {
                    d[z.u]=x;next[z.u]=e;
                    todo.push({x,z.u});
                }
            }
        }
        auto path=[&](U e) {
            string word;
            for (;;) {
                const Link& z=edges[e];
                word+=z.word;
                if (z.v==i) return word;
                e=next[z.v];check(e!=NIL);
            }
        };
        Rows r=access.get(root[i]);
        for (U a:out[i]) for (U b:out[i]) if (a<b) {
            const Link& x=edges[a];
            const Link& y=edges[b];
            L cost=L(d[x.v])+x.word.size()+d[y.v]+y.word.size();
            if (cost>=best) continue;
            lower=min(lower,U(cost));
            array<string,2> words{path(a),path(b)};
            check(words[0].front()!=words[1].front());
            bool ok=true;
            for (const auto& w:words) for (const auto& l:words) for (const auto& rgt:words)
                if (ok && !test.contexts(r,w,l,rgt)) ok=false;
            if (!ok) continue;
            best=U(cost);at=root[i];
            left=move(words[0]);right=move(words[1]);
        }
    }
    bool run(U h,const string& file) {
        for (U i=0;i<root.size();++i) solve(i);
        cout<<"junctions="<<root.size()<<" compressed_edges="<<edges.size()
            <<" projected_min_sum="<<lower<<endl;
        if (at==NIL) return false;
        cout<<"root="<<at<<" lengths="<<left.size()<<','<<right.size()<<endl;
        Rows r=access.get(at);
        ofstream f;
        f.exceptions(ios::failbit|ios::badbit);
        f.open(file);
        f<<"[\n  {\"cap\": "<<t.cap<<", \"depth\": "<<h<<", \"part\": "<<r.part()
         <<", \"kernel\": ["<<r.x<<", "<<r.y<<", "<<r.z<<"],\n"
         <<"   \"words\": [\""<<left<<"\", \""<<right<<"\"]}\n]\n";
        f.close();
        return true;
    }
};
}
int main(int argc,char** argv) {
    using namespace equi;
    try {
        if (argc!=6) return 1;
        U cap=stoul(argv[1]),part=stoul(argv[2]),h=stoul(argv[3]);
        check(cap>=4 && cap<=17 && part<=2 && h>=3 && h<=18);
        Snapshot snap;
        snap.prefix=argv[4];snap.map_bounds=snap.map_input=true;
        Layer g;
        snap.transfer(g,cap,h,false,part,true);
        check(g.n()<=10000000);
        Table t(cap,1u<<h);
        if (Short{g,t}.run(h,argv[5])) return 0;
    } catch (const exception& e) {cerr<<e.what()<<endl;}
    cerr<<"No checked pair, inconclusive\n";
    return 2;
}
