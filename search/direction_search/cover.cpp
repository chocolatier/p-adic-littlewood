// An upper cover for single-ray continued-fraction ends at cap 17.
// This is a separate finite test. No large checkpoint files are used.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Z=int64_t;
constexpr U D=4096, DEAD=~U(0), C=17;

struct Span{
    U lo=D/18,hi=(18*D+18)/19;
    Span f(U a)const{
        return {D*D/(a*D+hi),(D*D+a*D+lo-1)/(a*D+lo)};
    }
};
struct Test{
    U q,s,u,t,c,link;
    Z value(U x,bool left)const{
        if(!t)return Z(q)*x/D;
        Z h=Z(left?s:u)*D+Z(t)*x;
        Z direct=Z(q)*D+(left?Z(c):-Z(c))*q*h;
        Z den=t*h;
        return direct<0 ? -((-direct+den-1)/den) : direct/den;
    }
    bool pass(U a,Span x,Span y)const{
        return value(t?x.hi:x.lo,true)+value(t?y.hi:y.lo,false)+(t?0:Z(a)*q)<=C;
    }
    bool automatic(U a)const{
        Span x;
        return value(t?x.lo:x.hi,true)+value(t?x.lo:x.hi,false)+(t?0:Z(a)*q)<=C;
    }
};
U inv(U x){
    assert(x&1);
    U v=x;
    for(int i=0;i<4;i++)v*=2-x*v;
    assert(v*x==1);
    return v;
}
struct Arc{U source,dest,digit,weight;};
struct Graph{
    U Q,n;
    vector<U> head,rev;
    vector<Span> box;
    vector<Test> all;
    vector<Arc> arcs;
    Graph(U q):Q(q),n(3*q/2),head(18*n),rev(n),box(n){
        assert(q>=4&&q<=(1u<<18));
        for(U v=0;v<n;v++){
            auto [x,y]=xy(v);rev[v]=encode(0-y,x);
        }
        for(U v=0;v<n;v++)assert(rev[rev[v]]==v);
        for(U m=2;m<=q;m*=2)for(U a=1;a<=C;a++){
            add(a,1,0,{m,0,0,0,0,0});
            for(U t=1;18*t*t<19*m;t++)for(U s=1;s<a*t;s++){
                U u=a*t-s;
                if(18*s*u>=a*m||18*min(s,u)*min(s,u)>=19*m||gcd(s,t)!=1)continue;
                U c=0;
                while((s*c+1)%t)++c;
                add(a,s,t,{m,s,u,t,c,0});
            }
        }
        for(U v=0;v<n;v++)for(U a=1;a<=C;a++){
            if(head[n*a+v]==DEAD)continue;
            auto [x,y]=xy(v);
            U w=encode(y,x-a*y);
            arcs.push_back({v,w,a,0});
        }
    }
    pair<U,U> xy(U v)const{
        return v<Q?make_pair(1u,v):make_pair(2*(v-Q),1u);
    }
    U encode(U x,U y)const{
        return x&1 ? (y*inv(x))&(Q-1) : Q+((x*inv(y))&(Q-1))/2;
    }
    void add(U a,U x,U y,Test test){
        if(test.automatic(a))return;
        bool kill=!test.pass(a,{},{});U q=test.q;
        bool primary=x&1;
        U z=(primary?y*inv(x):x*inv(y))&(q-1);
        for(;z<Q;z+=q){
            U index=primary?z:Q+z/2;
            U &p=head[n*a+index];
            if(kill)p=DEAD;
            else if(p!=DEAD){
                test.link=p;all.push_back(test);p=U(all.size());
            }
        }
    }
    bool step(){
        vector<Span> next(n,{D,0});
        size_t before=arcs.size(),j=0;
        for(Arc e:arcs){
            U v=e.source,w=e.dest,a=e.digit;
            Span l=box[v],r=box[rev[w]];
            if(l.lo>=l.hi||r.lo>=r.hi)continue;
            U p=head[n*a+v];
            while(p&&all[p-1].pass(a,l,r))p=all[p-1].link;
            if(p)continue;
            arcs[j++]=e;
            Span z=l.f(a);
            next[w]={min(next[w].lo,z.lo),max(next[w].hi,z.hi)};
        }
        arcs.resize(j);
        bool diff=before!=j;
        for(U v=0;v<n;v++){
            next[v]={max(next[v].lo,box[v].lo),min(next[v].hi,box[v].hi)};
            diff|=(next[v].lo!=box[v].lo||next[v].hi!=box[v].hi);
        }
        box.swap(next);
        return diff;
    }
    // (a+rho+1/2)/(1+rho/2), rounded down to a multiple of 1/256
    U factor(Arc e)const{
        auto z=box[e.source];
        U x=e.digit==1 ? z.lo : z.hi;
        return 256*((2*e.digit+1)*D+2*x)/(2*D+x);
    }
    // weight / 256 >= (z/256)^(-p/4).
    static U weight(U z,U p){
        assert(p>=1&&p<=8&&z>=256&&z<=18*256);
        if(p==4)return (65536+z-1)/z;
        L target=L(1)<<32;
        for(U i=0;i<p;i++)target=(target*256+z-1)/z;
        U lo=0,hi=256;
        while(hi>lo+1){
            U m=(lo+hi)/2;
            if(L(m)*m*m*m>=target)hi=m;
            else lo=m;
        }
        return hi;
    }
    bool verify(U p){
        U min_z=10000;
        for(Arc& e:arcs){
            U z=factor(e);min_z=min(z,min_z);
            e.weight=weight(z,p);
        }
        vector<L> h(n,1),d(n);
        for(U it=1;it<=2048;it++){
            fill(d.begin(),d.end(),0);
            for(Arc e:arcs)d[e.source]+=e.weight*h[e.dest];
            bool done=true;
            L mx=0;
            for(U v=0;v<n;v++){
                d[v]=max(h[v],(d[v]+255)>>8);
                if(d[v]!=h[v])done=false;
                mx=max(mx,d[v]);
            }
            if(done){
                printf("verified p=%u rounds=%u max=%llu min_z=%u\n",p,it,(unsigned long long)mx,min_z);
                return true;
            }
            if(mx>(L(1)<<48))return false;
            h.swap(d);
        }
        return false;
    }
};

#ifndef FINITE_COVER_LIBRARY
int main(int argc,char** argv){
    int depth=argc>1?atoi(argv[1]):15;
    assert(depth>=3&&depth<=18);
    Graph G(1u<<depth);
    printf("depth=%d states=%u tests=%zu initial=%zu\n",depth,G.n,G.all.size(),G.arcs.size());
    U it=0;
    while(it<150&&G.step())++it;
    printf("steps=%u arcs=%zu\n",it,G.arcs.size());
    U p=argc>2?U(atoi(argv[2])):6;
    if(!G.verify(p)){puts("no certificate");return 1;}
}
#endif
