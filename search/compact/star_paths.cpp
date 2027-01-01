// Heuristic two-way search for short noncommuting returns at large depths.
// Verify any output separately with check_star.py. Failure is inconclusive.
#define EQUI_LIBRARY
#define EQUI_WIDE_ID
#define EQUI_MAPPED
#include "equi.cpp"
#include <unordered_map>

namespace equi {
// Optionally search one depth above a stored graph. A lazily lifted
// vertex carries its three added bits in positions 1 through 3, so
// reversal always toggles the low bit.
struct Access {
    const Layer& data;
    bool lift;
    U q;
    U old(L v) const {return lift ? U(2*(v/16)+(v&1)) : U(v);}
    L key(U v,U bits) const {return lift ? 16*L(v/2)+2*bits+(v&1) : L(v);}
    Rows get(L v) const {
        U id=old(v);
        if (!lift) return data.get(id,q);
        Rows x=data.even[id/2].lift(U(v/2)&7,q);
        return (v&1)?x.star(q):x;
    }
    Bounds prior(L v) const {return data.prior(old(v));}
    template<class F> void each(L v,F f) const {
        Rows x=get(v);
        data.each(old(v),[&](U w,U a){
            U c=0;
            if (lift) {
                Rows y=x.shift(a,q);
                c=((w&1)?y.star(q):y).high(q);
            }
            f(key(w,c),a);
        });
    }
};
struct Node {
    L v;
    U parent,a;
    Bounds past,future;
};
struct Tree {
    vector<Node> nodes;
    unordered_map<L,U> id;
    U head=0;
    void add(Node x) {
        if (id.emplace(x.v,ix(nodes.size())).second) nodes.push_back(x);
    }
    // Digits from the given node back to the root.
    string path(U i) const {
        string out;
        while (nodes[i].parent!=NIL) {
            out+=char('0'+nodes[i].a);
            i=nodes[i].parent;
        }
        return out;
    }
};
struct Finder {
    const Access& g;
    const Table& t;
    bool clip(U a,Rows r,Interval& l,Interval right) const {
        if (!t.valid(a,r)) return false;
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
    bool extend(const Node& u,Node& w) const {
        // Require the new digit and bound the remaining future by
        // removing this digit from the previous future cylinder.
        U a=w.a;
        Interval right=g.prior(w.v^1).get(),l=u.past.get(),f=u.future.get();
        Point low=right.hi.shift(a),high=right.lo.shift(a);
        if (!(low<f.hi && f.lo<high)) return false;
        auto remove=[&](Point z){
            check(L(z.d)>L(a)*z.n && L(z.d)<L(a+1)*z.n);
            return Point{z.d-a*z.n,z.n};
        };
        if (low<f.lo) right.hi=remove(f.lo);
        if (f.hi<high) right.lo=remove(f.hi);
        if (!clip(a,g.get(u.v),l,right) ||
            !clip(a,g.get(w.v^1),right,l)) return false;
        w.future.add(right);
        w.past.add({l.hi.shift(a),l.lo.shift(a)});
        Bounds known=g.prior(w.v);
        w.past.lo=max(w.past.lo,known.lo);
        w.past.hi=min(w.past.hi,known.hi);
        return w.past.lo<w.past.hi;
    }
    // Select a cylinder interior point after the denominator exceeds Q.
    // Long words allow testing each left and right neighbor independently.
    bool contexts(Rows start,const string& word,const string& left,const string& right) const {
        for (U i=0;i<word.size();++i) {
            auto sample=[&](bool forward) {
                U n=0,d=1,prev_n=1,prev_d=0;
                for (U step=1;d<=t.Q;++step) {
                    char c;
                    if (forward)
                        c=i+step<word.size()?word[i+step]:right[(i+step-word.size())%right.size()];
                    else c=step<=i?word[i-step]:left[left.size()-1-(step-i-1)%left.size()];
                    U a=U(c-'0');
                    U x=n*a+prev_n,y=d*a+prev_d;
                    prev_n=n;prev_d=d;n=x;d=y;
                }
                return Point{n+prev_n,d+prev_d};
            };
            Point x=sample(false),y=sample(true);
            U a=U(word[i]-'0');
            if (!t.each(a,start,[&](const Test& e){
                return e.term(x,true)+e.term(y,false)<=e.bound(a,t.cap);
            })) return false;
            start=start.shift(a,t.Q);
        }
        return true;
    }
    bool solve(L v,U limit,U h,const string& file) const {
        check(g.old(v)<g.data.n());
        Tree tree[2];
        for (U j=0;j<2;++j)
            tree[j].add({v^j,NIL,0,g.prior(v^j),g.prior(v^j^1)});
        vector<string> valid;
        U hits=0,contacts=0;
        Rows r=g.get(v);
        for (U step=0;step<limit;++step) {
            bool more=false;
            for (U j=0;j<2;++j) {
                Tree& a=tree[j];
                const Tree& b=tree[j^1];
                if (a.head>=a.nodes.size()) continue;
                more=true;
                U i=a.head++;
                Node x=a.nodes[i];
                bool done=false;
                g.each(x.v,[&](L w,U d) {
                    if (done) return;
                    Node y{w,i,d,{},{}};
                    if (!extend(x,y)) return;
                    a.add(y);
                    auto it=b.id.find(w^1);
                    if (it==b.id.end()) return;
                    ++contacts;
                    const Node& other=b.nodes[it->second];
                    auto disjoint=[](Bounds a,Bounds b){ return a.lo>=b.hi || a.hi<=b.lo; };
                    if (disjoint(y.past,other.future) || disjoint(y.future,other.past)) return;
                    ++hits;
                    string word=tree[0].path(j?it->second:i);
                    reverse(word.begin(),word.end());
                    word+=char('0'+d);
                    word+=tree[1].path(j?i:it->second);
                    if (!contexts(r,word,word,word)) return;
                    if (find(valid.begin(),valid.end(),word)!=valid.end()) return;
                    for (const string& u:valid) {
                        if (word+u==u+word) continue;
                        bool good=true;
                        array<const string*,2> choices{&u,&word};
                        for (const string* mid:choices)
                        for (const string* left:choices)
                        for (const string* right:choices)
                            good&=contexts(r,*mid,*left,*right);
                        if (!good) continue;
                        ofstream out;
                        out.exceptions(ios::failbit|ios::badbit);
                        out.open(file);
                        out<<"[\n  {\"cap\": "<<t.cap<<", \"depth\": "<<h<<", \"part\": "<<r.part()
                           <<", \"kernel\": ["<<r.x<<", "<<r.y<<", "<<r.z<<"],\n"
                           <<"   \"words\": [\""<<u<<"\", \""<<word<<"\"]}\n]\n";
                        out.close();
                        cout<<"root="<<v<<" step="<<step<<" hits="<<hits<<" lengths="
                            <<u.size()<<","<<word.size()<<endl;
                        done=true;return;
                    }
                    valid.push_back(move(word));
                });
                if (done) return true;
            }
            if (!more || (g.lift && (tree[0].head==tree[0].nodes.size() ||
                                      tree[1].head==tree[1].nodes.size()))) break;
        }
        cout<<"root="<<v<<" trees="<<tree[0].head<<","<<tree[1].head
            <<" hits="<<hits<<" viable="<<valid.size()<<" contacts="<<contacts<<endl;
        return false;
    }
};
}
#ifndef STAR_PATHS_LIBRARY
int main(int argc,char** argv) {
    using namespace equi;
    try {
        if (argc<8) return 1;
        U cap=stoul(argv[1]),part=stoul(argv[2]),h=stoul(argv[3]),limit=stoul(argv[4]);
        check(cap>=4 && cap<=17 && part<=2 && h>=3 && h<=18 && limit>0);
        Snapshot snap;
        snap.prefix=argv[5];
        snap.map_bounds=snap.map_input=true;
        Layer g;
        snap.transfer(g,cap,h,false,part,true);
        bool lift=string(argv[7])=="--lift";
        if (lift) {check(h<18 && argc>8);++h;}
        Table t(cap,1u<<h);
        Access a{g,lift,t.Q};
        for (int i=lift?8:7;i<argc;++i) {
            U root=stoul(argv[i]);
            check(root<g.n());
            for (U c=0;c<(lift?8u:1u);++c)
                if (Finder{a,t}.solve(a.key(root,c),limit,h,argv[6])) return 0;
        }
    } catch (const exception& e) {cerr<<e.what()<<endl;}
    cerr<<"No checked pair, inconclusive\n";
    return 2;
}
#endif
