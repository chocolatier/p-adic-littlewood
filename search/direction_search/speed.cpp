#define FINITE_COVER_LIBRARY
#include "cover.cpp"
#include <array>
#include <cmath>
struct M{
    U v,w,a;
};
int main(int argc,char** argv){
    U h=argc>1?U(atoi(argv[1])):6;
    assert(h>=3&&h<=6);
    U q=1u<<h;Graph g(q);
    U m=q/2,n=m*m*m;
    vector<M> edges;
    vector<array<U,9>> next(g.n);
    vector<array<U,81>> choices(g.n);
    for(auto& item:next)item.fill(DEAD);
    Span I{D/9,(9*D+9)/10};
    for(auto e:g.arcs)if(e.digit<=8){
        U p=g.head[e.digit*g.n+e.source];
        while(p&&g.all[p-1].pass(e.digit,I,I))p=g.all[p-1].link;
        if(!p)next[e.source][e.digit]=e.dest;
        for(U b=1;b<=8;b++)for(U c=1;c<=8;c++){
            U pp=g.head[e.digit*g.n+e.source];
            while(pp&&g.all[pp-1].pass(e.digit,I.f(b),I.f(c)))pp=g.all[pp-1].link;
            if(!pp)choices[e.source][b*9+e.digit]|=1u<<c;
        }
    }
    for(U v=0;v<n;v++)for(U a=1;a<=8;a++){
        U p=next[2*(v%m)][a],r=next[2*(v/m%m)+1][a],s=next[q+v/m/m][a];
        if(p==DEAD||r==DEAD||s==DEAD)continue;
        if(a%2)swap(r,s);
        assert(p>=q&&r<q&&r%2==1&&s<q&&s%2==0);
        U w=s/2+m*(r/2+m*(p-q));
        for(U b=1;b<=8;b++){
            U idx=9*b+a;
            U mask=choices[2*(v%m)][idx]&choices[2*(v/m%m)+1][idx]&choices[q+v/m/m][idx];
            for(U c=1;c<=8;c++)if(mask>>c&1)edges.push_back({81*v+b*9+a,81*w+a*9+c,a});
        }
    }
    int aweight[9]{};
    for(int i=1;i<=8;i++){
        aweight[i]=int(ceil(256*log2((i+sqrt(i*i+4.0))/2)));
        printf("%d ",aweight[i]);
    }
    printf("\ndepth=%u vertices=%u edges=%zu\n",h,n,edges.size());
    vector<U>L(81*n),R(81*n);
    for(U step=1;step<=100;step++){
        for(auto e:edges)R[e.v]=max(R[e.v],L[e.w]+aweight[e.a]);
        swap(L,R);
        fill(R.begin(),R.end(),0);
        if(step%20==0)printf("step=%u best=%u\n",step,*max_element(L.begin(),L.end()));
    }
}
