// Memory-bounded doubling search. Build as C++17, e.g.
// c++ -O3 -std=c++17 search/compact/packed.cpp -o packed
// ./packed 1 12 3000000 150 --audit
// ./packed 16 16 1400000000 150 --spill .work/compact/p16 28000000
#ifdef COMPACT_MAPPED
#include "mapped.hpp"
#endif
#define MIRROR_LIBRARY
#include "mirror.cpp"
#include <cstring>
#include <unordered_map>
#include <utility>

namespace packed {
constexpr U TARGET = (1u<<29)-1, EXTERNAL=1u<<27, ROW=(1u<<31)-1;
constexpr U GROUP=1u<<15;
constexpr U BUILD=0x50323601;
constexpr B BIG_DEG=254, VISITING=255;
static U to(L arc) { return U(arc)&TARGET; }
static U code(L arc) { return U(arc>>29)&127; }
static U body(L arc) { return U(arc>>36); }
static U bit(U i) { return 1u<<i; }
static B key(B tag,U vertex) { return tag==3 && (vertex&1) ? 4 : tag; }
static B line(B p) { return p==4 ? 3 : p; }
constexpr B states[5][4]{
    {5,5,5,5},{F,S,W,5},{D,A,W,5},{D,A,F,S},{F,S,D,A}
};
// On each pair of reverse vertices use dual states in identical slots.
// This makes x xor 4 the other orientation of a product vertex.
struct Codec {
    const Machine& t;
    B ident[256][5][5];
    uint16_t rel[128]{};
    U counts[128]{};
    B width[17]{}, bits[17]{}, decode[64]{};
    explicit Codec(const Machine& t):t(t) {
        check(t.cap<=16);
        memset(ident,255,sizeof ident);
        map<U,U> known;
        for (B s=1; s<=4; ++s) {
            bool used[256][4]{};
            vector<pair<B,B>> q{{B(0),line(s)}};
            used[0][line(s)]=true;
            for (size_t i=0; i<q.size(); ++i) {
                auto [m,b]=q[i];
                for (B e=1;e<=4;++e) if (line(e)==b) {
                    U mask=0;
                    for (U j=0; j<4 && states[s][j]<5; ++j)
                        for (U k=0; k<4 && states[e][k]<5; ++k)
                            if (t.rel[m][states[s][j]]&bit(states[e][k]))
                                mask|=bit(4*j+k);
                    U id=known.emplace(mask,index32(known.size())).first->second;
                    check(id<128);
                    rel[id]=uint16_t(mask);
                    ident[m][s][e]=B(id);
                    for (U j=0; j<4; ++j) {
                        U n=pop((mask>>(4*j))&15);
                        check(n<=2);
                        counts[id]|=n<<(8*j);
                    }
                }
                for (B a=1; a<=t.cap; ++a) {
                    // Inverse H(a) acts on the line at the current cut.
                    B e=B((b>>1)|(((b&1)^((b>>1)&a))<<1));
                    B r=t.read[m][a];
                    if (!used[r][e]) {
                        used[r][e]=true;
                        q.push_back({r,e});
                    }
                }
            }
        }
        // Prefix code, read least significant bit first. Bit 1 after
        // the encoded word is an end marker when all higher bits vanish.
        for (B a=1;a<=16;++a) {
            width[a]=a==1 ? 1 : a==2 ? 3 : a<=4 ? 4 : a<=8 ? 5 : 6;
            bits[a]=B(a==1 ? 0 : a==2 ? 1 : a<=4 ? 5+8*(a-3) :
                      a<=8 ? 3+8*(a-5) : 7+8*(a-9));
            for (U i=bits[a]; i<64; i+=bit(width[a])) {
                check(!decode[i]); decode[i]=a;
            }
        }
        for (B a:decode) check(a);
    }
};

// When spooling, flush bounded chunks of each array to a separate file.
// The two slots alternate so the preceding completed layer is recoverable.
// Arithmetic hashes check that what is read equals what was written.
template<class T> struct Stream {
    vector<T> a;
    ofstream file;
    L written=0, hash=0;
    bool disk=false;
    static constexpr size_t chunk=(1u<<20)/sizeof(T);
    static L update(L h,const T* p,size_t n) {
        auto b=reinterpret_cast<const B*>(p);
        size_t bytes=n*sizeof(T);
        for (; bytes>=8; bytes-=8,b+=8) {
            L w;
            memcpy(&w,b,8);
            h=(h^w)*0x9e3779b185ebca87ULL;
        }
        for (;bytes;--bytes) h=(h^*b++)*0x9e3779b185ebca87ULL;
        return h;
    }
    L size() const { return written+a.size(); }
    void start(const string& path,size_t reserve) {
        if (!path.empty()) {
            disk=true;
            file.open(path,ios::binary|ios::trunc);
            check(bool(file));
            a.reserve(chunk);
        } else a.reserve(reserve);
    }
    void flush() {
        if (a.empty()) return;
        hash=update(hash,a.data(),a.size());
        file.write(reinterpret_cast<const char*>(a.data()),streamsize(a.size()*sizeof(T)));
        check(bool(file));
        written+=a.size();
        a.clear();
    }
    void push(T v) {
        if (disk && a.size()==chunk) flush();
        a.push_back(v);
    }
    void finish(ostream& meta) {
        flush(); file.close(); check(bool(file));
        meta<<written<<' '<<hash<<'\n';
    }
    static vector<T> load(istream& meta,const string& name,L limit) {
        L n,expected;
        check(bool(meta>>n>>expected) && n<=limit);
        ifstream f(name,ios::binary);
        check(bool(f));
        vector<T> a(n);
        L h=0;
        for (L i=0; i<n; i+=chunk) {
            size_t k=size_t(min<L>(chunk,n-i));
            f.read(reinterpret_cast<char*>(a.data()+i),streamsize(k*sizeof(T)));
            check(bool(f));
            h=update(h,a.data()+i,k);
        }
        check(h==expected && f.peek()==char_traits<char>::eof());
        return a;
    }
};

struct Layer {
    vector<U> row;
#ifdef COMPACT_MAPPED
    MappedInput<L> arc;
    vector<L> block;
    MappedInput<B> extra;
    template<class T>
    static MappedInput<T> mapped(istream& meta,const string& name,L limit) {
        L n,expected;
        check(bool(meta>>n>>expected) && n<=limit);
        MappedInput<T> data(name,n);
        check(Stream<T>::update(0,data.data(),data.size())==expected);
        return data;
    }
#else
    vector<L> arc,block;
    vector<B> extra;
#endif
    U n() const { return index32(row.size()-1); }
    U m() const { return index32(arc.size()); }
    U first(U v) const { return row[v]&ROW; }
    B tag(U v) const {
        U i=v&~1u;
        B t=B((row[i]>>31)|((row[i+1]>>31)<<1));
        return (v&1) ? dual_tag[t] : t;
    }
    B type(U v) const { return key(tag(v),v); }
    L memory() const {
        return 4*row.capacity()+8*(arc.capacity()+block.capacity())+extra.capacity();
    }
    template<class F> void each_digit(U j,const Codec& c,F f) const {
        U w=body(arc[j]);
        if (w<EXTERNAL) {
            check(w);
            while (w!=1) {
                B a=c.decode[w&63];
                w>>=c.width[a];
                check(w);
                f(a,w==1 ? -1 : int(!(w&1)));
            }
        } else {
            L offset=block[j/GROUP]+w-EXTERNAL;
            check(offset<extra.size());
            const B* p=extra.data()+offset;
            U len=*p++;
            if (len==255) {
                check(offset+5<=extra.size());
                memcpy(&len,p,4); p+=4; offset+=4;
            }
            check(offset+1+(L(len)+1)/2<=extra.size());
            for (U i=0; i<len; ++i) {
                B a=B(1+((p[i>>1]>>((i&1)*4))&15));
                U z=i+1;
                f(a,z==len ? -1 : int(((p[z>>1]>>((z&1)*4))&15)==0));
            }
        }
    }
    static Layer load(const string& path,U cap,U level,bool central) {
        ifstream meta(path+".info");
        U version,c,h; bool center;
        check(bool(meta>>version>>c>>h>>center) && version==BUILD &&
              c==cap && h==level && center==central);
        Layer g;
        g.row=Stream<U>::load(meta,path+".row",TARGET+1);
#ifdef COMPACT_MAPPED
        g.arc=mapped<L>(meta,path+".arc",ROW);
        g.block=Stream<L>::load(meta,path+".block",ROW/GROUP+1);
        g.extra=mapped<B>(meta,path+".extra",L(1)<<34);
#else
        g.arc=Stream<L>::load(meta,path+".arc",ROW);
        g.block=Stream<L>::load(meta,path+".block",ROW/GROUP+1);
        g.extra=Stream<B>::load(meta,path+".extra",L(1)<<34);
#endif
        check(g.row.size()%2 && g.first(g.n())==g.m() &&
              g.block.size()==(g.arc.size()+GROUP-1)/GROUP);
        return g;
    }
};

struct Builder {
    const Codec& c;
    Stream<U> row;
    Stream<L> arc,block;
    Stream<B> extra;
    L base=0,digits=0,long_count=0;
    U longest=0;
    string path;
    U level;
    bool center;
    Builder(const Codec& c,U level,bool center,string prefix):
        c(c), path(move(prefix)), level(level),center(center) {}
    void begin(size_t n,size_t m,size_t reserve) {
        check(n<=TARGET && !(n&1) && m<=ROW);
        auto name=[&](const string& ext){return path.empty() ? "" : path+ext;};
        if (!path.empty()) {
            ofstream pending(path+".info",ios::trunc);
            pending<<"incomplete\n";
            check(bool(pending));
        }
        row.start(name(".row"),n+1);
        arc.start(name(".arc"),m);
        block.start(name(".block"),(m+GROUP-1)/GROUP);
        extra.start(name(".extra"),reserve);
    }
    void vertex(B t) {
        check(t>0 && t<4);
        U hi=(row.size()&1) ? dual_tag[t]>>1 : t&1;
        row.push(U(arc.size())|(hi<<31));
    }
    void append(U dest,B source,B target,const vector<B>& word) {
        check(dest<=TARGET && arc.size()<ROW);
        if (arc.size()%GROUP==0) {base=extra.size();block.push(base);}
        U w=0,b=0;
        B r=0;
        for (B a:word) {
            r=c.t.read[r][a];
            if (b<27) { w|=U(c.bits[a])<<b; b+=c.width[a]; }
        }
        B mask=c.ident[r][source][target];
        check(mask<128);
        U len=index32(word.size());
        digits+=len;
        longest=max(longest,len);
        if (b<27) w|=bit(b);
        else {
            ++long_count;
            check(extra.size()-base<EXTERNAL);
            w=EXTERNAL+U(extra.size()-base);
            if (len<255) extra.push(B(len));
            else {
                extra.push(255);
                for (U j=0;j<4;++j) extra.push(B(len>>(8*j)));
            }
            for (U j=0;j<len;j+=2)
                extra.push(B((word[j]-1)|((j+1<len ? word[j+1]-1 : 0)<<4)));
        }
        arc.push(L(dest)|(L(mask)<<29)|(L(w)<<36));
    }
    void complete() {
        row.push(index32(arc.size()));
        if (!path.empty()) {
            ofstream meta(path+".info",ios::trunc);
            meta<<BUILD<<' '<<c.t.cap<<' '<<level<<' '<<center<<'\n';
            row.finish(meta); arc.finish(meta); block.finish(meta); extra.finish(meta);
            meta.close();
            check(bool(meta));
        }
    }
    Layer take() {
        if (!path.empty()) return Layer::load(path,c.t.cap,level,center);
        return Layer{move(row.a),move(arc.a),move(block.a),move(extra.a)};
    }
};
struct Pair {
    B d[8]{};
    U rank=0;   // four selection bits and number of earlier retained pairs
};
static_assert(sizeof(Pair)==12);
struct Lift {
    const Layer& g;
    const Codec& c;
    vector<Pair> p;
    unordered_map<U,U> big;
    U size,selected=0;
    L alive=0,edges=0,walks=0;
    U max_degree=0, max_stack=0;
    explicit Lift(const Layer& g,const Codec& c):
        g(g),c(c),p(g.n()/2),size(index32(L(g.n())*4)) {
        check(g.n()%2==0 && g.n()<=TARGET);
    }
    B& d(U x) {return p[x>>3].d[x&7];}
    B d(U x) const {return p[x>>3].d[x&7];}
    B cur(U x) const {return states[g.type(x>>2)][x&3];}
    U degree(U x) const {return d(x)==BIG_DEG ? big.at(x) : U(d(x));}
    B targets(L a,U x) const {
        return B((c.rel[code(a)]>>(4*(x&3)))&15);
    }
    template<class Fn> void each(U x,Fn f) const {
        for (U j=g.first(x>>2),end=g.first((x>>2)+1); j<end; ++j) {
            L a=g.arc[j];
            for (U b=targets(a,x); b; b&=b-1)
                f(to(a)*4+low(b));
        }
    }
    U only(U x) const {
        U y=NIL;
        each(x,[&](U z) { if (d(z)) {check(y==NIL); y=z;} });
        check(y!=NIL);
        return y;
    }
    void init() {
        for (U v=0; v<g.n(); ++v) {
            U start=g.first(v), end=g.first(v+1);
            if (end-start<=126) {
                // Every slot contributes 0, 1 or 2 to each byte.
                U sum=0;
                for (U j=start;j<end;++j) sum+=c.counts[code(g.arc[j])];
                for (U k=0;k<4;++k) {
                    d(4*v+k)=B(sum>>(8*k));
                    max_degree=max<U>(max_degree,d(4*v+k));
                }
            } else {
                for (U k=0;k<4;++k) {
                    L sum=0;
                    for (U j=start;j<end;++j) sum+=pop(targets(g.arc[j],k));
                    U n=index32(sum);
                    max_degree=max(max_degree,n);
                    d(4*v+k)=B(min<U>(BIG_DEG,n));
                    if (n>=BIG_DEG) big.emplace(4*v+k,n);
                }
            }
        }
    }
    void peel(bool audit) {
        vector<U> stack;
        for (U seed=0; seed<size; ++seed) {
            if (d(seed) || !d(seed^4)) continue;
            stack.push_back(seed);
            while (!stack.empty()) {
                U y=stack.back()^4;
                stack.pop_back();
                check(!d(y^4) && d(y));
                d(y)=0;
                each(y,[&](U u) {
                    U v=u^4;
                    B& m=d(v);
                    if (!m || !d(u)) return;
                    if (m==BIG_DEG) {
                        if (--big.at(v)<BIG_DEG) m=BIG_DEG-1;
                    } else if (--m==0) stack.push_back(v);
                });
            }
            max_stack=max(max_stack,index32(stack.capacity()));
        }
        for (U x=0;x<size;++x) {
            check(bool(d(x))==bool(d(x^4)));
            if (d(x)) {
                ++alive;
                edges+=degree(x);
                if (audit) {
                    U count=0;
                    each(x,[&](U u) {count+=bool(d(u));});
                    check(count==degree(x));
                }
            }
        }
    }
    void select() {
        for (U x=0;x<size;++x) {
            if (d(x)<2) continue;
            U z=x^4;
            if (d(z)>=2) {
                if (x>z) continue;
            } else {
                z=only(z);
                U steps=0;
                while (d(z)==1 && d(z^4)==1) {
                    check(++steps<=size);
                    z=only(z);
                }
                if (d(z^4)!=1 || x>z) continue;
                check(d(z)>=2);
            }
            U& r=p[x>>3].rank;
            check(!(r&bit(x&3)));
            r|=bit(x&3);
        }
        U rank=0;
        for (Pair& q:p) {
            check(rank<(1u<<28));
            q.rank|=rank<<4;
            rank+=pop(q.rank&15);
        }
        selected=rank*2;
        check(selected<=TARGET);
    }
    U id(U x) const {
        U mask=p[x>>3].rank;
        U b=bit(x&3);
        if (!(mask&b)) return NIL;
        return 2*((mask>>4)+pop(mask&(b-1)))+((x>>2)&1);
    }
    // F and S always occupy slots with opposite parity. This resolves
    // the last D/A move without a random access to the destination row.
    B emit(U j,B s,U y,vector<B>& buf) const {
        g.each_digit(j,c,[&](B a,int tail) {
            if (s==D || s==A) {
                bool one=tail<0 ? y&1 : tail;
                U v=2*a+s+one;
                check(v<=c.t.cap);
                buf.push_back(B(v)); s=one ? S : F;
            } else if (s==F) {
                check(a>1);
                buf.push_back(B(a/2));
                if (a&1) buf.push_back(1);
                s=(a&1) ? W : D;
            } else if (s==S) {
                check(a==1); s=W;
            } else if (a==1) s=A;
            else if (a==2) buf.push_back(2);
            else {
                buf.push_back(1);
                buf.push_back(B((a-1)/2));
                if (!(a&1)) buf.push_back(1);
                s=(a&1) ? D : W;
            }
        });
        return s;
    }
    struct Frame {
        U x,cur,end,restore,mask;
        B state;
    };
    void compact(Builder& h,bool audit) {
        check(edges>=alive);
        size_t max_edges=selected+edges-alive;
        h.begin(selected,max_edges,max(max_edges/4,g.extra.size()));
        vector<Frame> path;
        vector<B> buf;
        auto descend=[&](U x,U before,B s) {
            path.push_back({x,g.first(x>>2),g.first((x>>2)+1),before,0,s});
        };
        for (U i=0;i<p.size();++i) for (U b=p[i].rank&15;b;b&=b-1)
            for (U root:{8*i+low(b),8*i+4+low(b)}) {
                U v=id(root);
                check(h.row.size()==v);
                B s=cur(root), k=key(image[s],v);
                h.vertex(image[s]);
                descend(root,0,s);
                while (!path.empty()) {
                    Frame& f=path.back();
                    while (!f.mask && f.cur<f.end)
                        f.mask=targets(g.arc[f.cur++],f.x);
                    if (!f.mask) {
                        if (d(f.x)==VISITING) d(f.x)=1;
                        buf.resize(f.restore);
                        path.pop_back();
                        continue;
                    }
                    U j=f.cur-1;
                    U y=4*to(g.arc[j])+low(f.mask);
                    f.mask&=f.mask-1;
                    if (!d(y)) continue;
                    ++walks;
                    if (d(y)==VISITING) continue;
                    U before=index32(buf.size());
                    B last=emit(j,f.state,y,buf);
                    if (audit) check(cur(y)==last);
                    U u=id(y);
                    if (u!=NIL) {
                        h.append(u,k,key(image[last],u),buf);
                        buf.resize(before);
                    } else {
                        if (d(y)==1) d(y)=VISITING;
                        descend(y,before,last);
                    }
                }
                check(buf.empty());
            }
        check(h.row.size()==selected && h.arc.size()<=max_edges);
        h.complete();
    }
};

// The first two layers can have a fixed vertex of the involution. Use
// the plain implementation to remove these before numbering dual pairs.
static Layer pack(const Graph& g,const Codec& c) {
    Builder h(c,2,false,"");
    h.begin(g.n(),g.m(),0);
    vector<U> remap(g.n(),NIL),back;
    for (U i=0;i<g.n();++i) if (i<g.rev[i]) {
        for (U v:{i,g.rev[i]}) {
            remap[v]=index32(back.size());
            back.push_back(v);
        }
    }
    check(back.size()==g.n());
    vector<B> buf;
    for (U v:back) {
        h.vertex(g.tag[v]);
        for (U j=g.row[v];j<g.row[v+1];++j) {
            U u=g.arcs[j].to;
            buf.assign(g.digits.begin()+g.arcs[j].offset,g.digits.begin()+g.end(j));
            h.append(remap[u],key(g.tag[v],remap[v]),key(g.tag[u],remap[u]),buf);
        }
    }
    h.complete();
    return h.take();
}
static Graph expand(const Layer& g,const Codec& c) {
    Graph h;
    vector<B> buf;
    for (U v=0;v<g.n();++v) {
        h.vertex(v^1,g.tag(v));
        for (U j=g.first(v);j<g.first(v+1);++j) {
            U u=to(g.arc[j]);
            buf.clear();
            g.each_digit(j,c,[&](B a,int) {buf.push_back(a);});
            h.append(c.t,u,buf);
            check(c.ident[h.masks.back()][g.type(v)][g.type(u)]==code(g.arc[j]));
        }
    }
    h.finish();
    return h;
}

// Kosaraju on a paired graph. Outgoing edges at v xor 1 give the
// incoming edges at v after reversing the other endpoint as well.
static U prune_scc(Layer& g,const Codec& c) {
    const U n=g.n();
    vector<U> component(n,NIL),order,stack;
    vector<B> seen(n);
    struct Dfs { U v,j; };
    vector<Dfs> path;
    for (U v=0;v<n;++v) if (!seen[v]) {
        seen[v]=1;
        path.push_back({v,g.first(v)});
        while (!path.empty()) {
            auto& f=path.back();
            if (f.j==g.first(f.v+1)) {
                order.push_back(f.v);
                path.pop_back();
            } else {
                U u=to(g.arc[f.j++]);
                if (!seen[u]) {
                    seen[u]=1;
                    path.push_back({u,g.first(u)});
                }
            }
        }
    }
    check(order.size()==n);
    U groups=0;
    for (auto i=order.rbegin();i!=order.rend();++i) if (component[*i]==NIL) {
        stack.push_back(*i);
        component[*i]=groups;
        while (!stack.empty()) {
            U v=stack.back()^1;
            stack.pop_back();
            for (U j=g.first(v);j<g.first(v+1);++j) {
                U u=to(g.arc[j])^1;
                if (component[u]==NIL) {
                    component[u]=groups;
                    stack.push_back(u);
                }
            }
        }
        ++groups;
    }
    vector<U> size(groups),edges(groups);
    for (U v=0;v<n;++v) {
        U k=component[v];
        ++size[k];
        for (U j=g.first(v);j<g.first(v+1);++j)
            edges[k]+=k==component[to(g.arc[j])];
    }
    U keep=0,arcs=0,vertices=0;
    for (U k=0;k<groups;++k) if (edges[k]>size[k]) {
        ++keep;
        arcs+=edges[k];
        vertices+=size[k];
    }
    if (arcs==g.m() && vertices==n) return keep;
    vector<U> id(n,NIL);
    U count=0;
    for (U v=0;v<n;++v) {
        U k=component[v];
        if (edges[k]>size[k]) id[v]=count++;
    }
    check(count==vertices);
    Builder h(c,0,false,"");
    h.begin(vertices,arcs,0);
    vector<B> buf;
    for (U v=0;v<n;++v) if (id[v]!=NIL) {
        check((id[v]^1)==id[v^1] && (id[v]&1)==(v&1));
        h.vertex(g.tag(v));
        for (U j=g.first(v);j<g.first(v+1);++j) {
            U u=to(g.arc[j]);
            if (component[u]!=component[v]) continue;
            buf.clear();
            g.each_digit(j,c,[&](B a,int) {buf.push_back(a);});
            h.append(id[u],g.type(v),g.type(u),buf);
        }
    }
    h.complete();
    check(h.arc.size()==arcs);
    g=h.take();
    return keep;
}

// Closed walks are only candidates. Verify all resulting matrix
// identities separately before using them as a lower witness.
static void loops(const Layer& g,const Codec& c,const string& path,U level) {
    if (!g.m() || g.m()>50000 || path.empty()) return;
    vector<U> queue,mark(g.n()),prev(g.n()),edge(g.n()),back;
    auto add=[&](string& s,U j) {
        g.each_digit(j,c,[&](B a,int){s+="0123456789abcdefg"[a];});
    };
    U sequence=0;
    vector<pair<string,string>> pairs;
    for (U v=0;v<g.n() && pairs.size()<40;++v) {
        if (g.first(v)+1>=g.first(v+1)) continue;
        vector<string> words;
        for (U j=g.first(v);j<g.first(v+1) && words.size()<6;++j) {
            U source=to(g.arc[j]);
            queue.clear();
            mark[source]=++sequence;
            queue.push_back(source);
            for (size_t i=0;i<queue.size() && mark[v]!=sequence;++i) {
                U u=queue[i];
                for (U k=g.first(u);k<g.first(u+1);++k) {
                    U w=to(g.arc[k]);
                    if (mark[w]==sequence) continue;
                    mark[w]=sequence;
                    queue.push_back(w);
                    prev[w]=u;
                    edge[w]=k;
                }
            }
            if (mark[v]!=sequence) continue;
            string s;
            add(s,j);
            back.clear();
            for (U u=v;u!=source;u=prev[u]) back.push_back(edge[u]);
            for (auto i=back.rbegin();i!=back.rend();++i) add(s,*i);
            for (auto& w:words) if (w+s!=s+w) pairs.emplace_back(w,s);
            words.push_back(move(s));
        }
    }
    if (!pairs.empty()) {
        ofstream f(path+to_string(c.t.cap)+".txt",ios::trunc);
        f<<c.t.cap<<' '<<level<<'\n';
        for (const auto& p:pairs) f<<p.first<<' '<<p.second<<'\n';
        f.close(); check(bool(f));
    }
}

// Save small graphs for weighted shortest returns without another full run.
// Format: cap level n m, then one line per vertex with (v, tag, outdegree)
// followed by outdegree pairs (destination, base-36 digit word or "-").
static void dump(const Layer& g,const Codec& c,const string& path,U level) {
    string name=path+to_string(c.t.cap)+"."+to_string(level)+".graph";
    ofstream f(name,ios::trunc);
    f<<c.t.cap<<' '<<level<<' '<<g.n()<<' '<<g.m()<<'\n';
    for (U v=0;v<g.n();++v) {
        f<<v<<' '<<U(g.tag(v))<<' '<<g.first(v+1)-g.first(v);
        for (U j=g.first(v);j<g.first(v+1);++j) {
            f<<' '<<to(g.arc[j])<<' ';
            bool empty=true;
            g.each_digit(j,c,[&](B a,int){f<<"0123456789abcdefg"[a];empty=false;});
            if (empty) f<<'-';
        }
        f<<'\n';
    }
    f.close(); check(bool(f));
}
struct Options {
    U budget=5000000, levels=150, spill_above=0, resume=0,dump_max=0,scc=0;
    L memory=0;
    bool audit=false, center=false;
    string spill, witness, graph, log;
    string slot(U level) const {
        check(!spill.empty());
        return spill+((level&1) ? ".odd" : ".even");
    }
};
static L estimate(L n,L m,L blocks,L bytes) {
    // Exact four input array lengths and six bytes per old vertex for
    // the product, plus a soft allowance for queues, streams and allocator.
    return (n+1)*4+m*8+blocks*8+bytes+6*n+(L(512)<<20);
}
static bool fits(const Options& o,U level,L cost) {
    if (!o.memory || cost<=o.memory) return true;
    cerr<<"Soft memory limit before using level "<<level<<" (estimate "
        <<cost<<" bytes, limit "<<o.memory<<"). Inconclusive.\n";
    return false;
}
static bool run(U cap,const Options& o) {
    auto start=chrono::steady_clock::now();
    auto seconds=[&]() {
        return chrono::duration<double>(chrono::steady_clock::now()-start).count();
    };
    Machine t(cap);
    Codec c(t);
    Layer g;
    U level=o.resume;
    if (level) {
        check(level>=3 && level<=o.levels);
        if (o.memory) {
            ifstream meta(o.slot(level)+".info");
            U version,cc,h; bool center;
            L r,m,b,z,ignored;
            check(bool(meta>>version>>cc>>h>>center>>r>>ignored>>m>>ignored
                            >>b>>ignored>>z>>ignored));
            check(version==BUILD && cc==cap && h==level && center==o.center);
            check(r>0 && r<=TARGET+1 && m<=ROW && b<=ROW/GROUP+1 && z<=L(1)<<34);
            if (!fits(o,level,estimate(r-1,m,b,z))) return false;
        }
        g=Layer::load(o.slot(level),cap,level,o.center);
        if (o.scc && g.m()<=o.scc && g.n()<=o.scc) prune_scc(g,c);
        if (o.audit) expand(g,c).audit();
        check(g.m());
    } else {
        Graph base=o.center ? Graph::central(t) : Graph::initial(t);
        if (o.audit) base.audit();
        while (level<2) {
            Product p(base,t);
            p.peel(o.audit);
            p.select();
            base=p.compact();
            if (o.audit) base.audit();
            cout<<cap<<','<<++level<<','<<p.alive<<','<<p.live_edges<<','<<base.n()
                <<','<<base.m()<<','<<base.digits.size()<<",0,0,"<<p.peak_degree
                <<','<<base.memory()<<",0,0,0,0,"<<seconds()
                <<','<<base.n()<<','<<base.m()<<",-1"<<endl;
            if (!base.m()) {
                cerr<<"C="<<cap<<" stopped at "<<level<<'\n';
                return true;
            }
        }
        g=pack(base,c);
        if (o.audit) expand(g,c).audit();
    }
    while (level<o.levels) {
        if (!fits(o,level,g.memory()+6*L(g.n())+(L(512)<<20))) return false;
        if (!o.graph.empty() && g.m()<=o.dump_max) dump(g,c,o.graph,level);
        if (g.m()>o.budget) {
            cerr<<"C="<<cap<<" edge budget before level "<<level+1<<", inconclusive\n";
            return false;
        }
        ++level;
        bool disk=!o.spill.empty() && (g.m()>=o.spill_above ||
                  (o.memory && g.memory()+6*L(g.n())>=o.memory/4));
        Builder h(c,level,o.center,disk ? o.slot(level) : "");
        L alive=0,edges=0,aux=0;
        U max_degree=0;
        double begin=seconds(), initialized,peeled,selected;
        {
            Lift p(g,c);
            p.init();
            initialized=seconds();
            p.peel(o.audit);
            peeled=seconds();
            p.select();
            selected=seconds();
            p.compact(h,o.audit);
            alive=p.alive; edges=p.edges; max_degree=p.max_degree;
            aux=p.p.capacity()*sizeof(Pair)+4*L(p.max_stack);
        }
        if (disk && !fits(o,level,estimate(h.row.size()-1,h.arc.size(),
                                         h.block.size(),h.extra.size()))) {
            cerr<<"Checkpoint saved. Resume with --resume "<<level
                <<" and the same --spill prefix once enough memory is available.\n";
            return false;
        }
        Layer previous;
        if (g.m()<=50000 && !o.witness.empty()) previous=move(g);
        else g=Layer{};
        g=h.take();
        if (o.audit) expand(g,c).audit();
        U raw_n=g.n(),raw_m=g.m();
        int64_t groups=-1;
        if (o.scc && g.m()<=o.scc && g.n()<=o.scc) {
            groups=prune_scc(g,c);
            if (o.audit) expand(g,c).audit();
        }
        if (!g.m() && previous.m()) loops(previous,c,o.witness,level-1);
        cout<<cap<<','<<level<<','<<alive<<','<<edges<<','<<g.n()<<','<<g.m()
            <<','<<h.digits<<','<<h.longest<<','<<h.long_count<<','<<max_degree
            <<','<<g.memory()<<','<<aux<<','<<initialized-begin<<','<<peeled-initialized
            <<','<<selected-peeled<<','<<seconds()<<','<<raw_n<<','<<raw_m
            <<','<<groups<<endl;
        if (!g.m()) {
            cerr<<"C="<<cap<<" stopped at "<<level<<" in "<<seconds()<<" s\n";
            return true;
        }
    }
    cerr<<"C="<<cap<<" level limit, inconclusive\n";
    return false;
}

} // namespace packed

int main(int argc,char** argv) {
    if (argc<3) return 1;
    U lo=stoul(argv[1]),hi=stoul(argv[2]);
    packed::Options o;
    if (argc>3) o.budget=stoul(argv[3]);
    if (argc>4) o.levels=stoul(argv[4]);
    for (int i=5;i<argc;++i) {
        string arg=argv[i];
        if (arg=="--audit") o.audit=true;
        else if (arg=="--center") o.center=true;
        else if (arg=="--scc" && i+1<argc) o.scc=stoul(argv[++i]);
        else if (arg=="--memory" && i+1<argc) o.memory=L(stoul(argv[++i]))<<20;
        else if (arg=="--log" && i+1<argc) o.log=argv[++i];
        else if (arg=="--dump" && i+2<argc) {
            o.graph=argv[++i];
            o.dump_max=stoul(argv[++i]);
        }
        else if (arg=="--loops" && i+1<argc) o.witness=argv[++i];
        else if (arg=="--spill" && i+2<argc) {
            o.spill=argv[++i];
            o.spill_above=stoul(argv[++i]);
        } else if (arg=="--resume" && i+1<argc) o.resume=stoul(argv[++i]);
        else return 1;
    }
    check(lo>=1 && lo<=hi && hi<=16 && o.levels>=2 &&
          (!o.resume || (!o.spill.empty() && lo==hi)));
    ofstream log;
    streambuf* saved=nullptr;
    if (!o.log.empty()) {
        log.open(o.log,ios::trunc); check(bool(log));
        saved=cout.rdbuf(log.rdbuf());
        cout.exceptions(ios::badbit|ios::failbit);
    }
    cout<<"C,level,live_v,live_e,vertices,edges,digits,longest,external,maxdeg,"
          "layer_bytes,aux_bytes,init_s,peel_s,select_s,elapsed_s,"
          "before_scc_v,before_scc_e,branching_scc"<<endl;
    int result=0;
    for (U cap=lo;cap<=hi;++cap) if (!packed::run(cap,o)) {result=2;break;}
    if (saved) {
        cout.rdbuf(saved);
        log.close(); check(bool(log));
    }
    return result;
}
