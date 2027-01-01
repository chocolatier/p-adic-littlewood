// A second variation above the mixed three-state case.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;

namespace {
constexpr int N=192;
using Box=array<unsigned,9>;
using Code=array<int,3>;
using StateSet=array<uint64_t,3>;
bool has(StateSet A,int x){return x>=0&&((A[x/64]>>(x%64))&1);}
bool subset(StateSet A,StateSet B){
    for(int i=0;i<3;i++)if(A[i] & ~B[i])return false;
    return true;
}
Code decode(int x) {return {x%4,x/4%4,x/16%4};}
int encode(Code c){return c[0]+4*c[1]+16*c[2];}
Code add(Code a,Code b){for(int i=0;i<3;i++)a[i]=(a[i]+b[i])&3;return a;}
// (r*x)[i]=x[i+1], (t*x)[i]=-x[-i].
Code rot(Code a){return {a[1],a[2],a[0]};}
Code ref(Code a){return {(-a[0])&3,(-a[2])&3,(-a[1])&3};}
int bit_count(unsigned x){int n=0;for(;x;x&=x-1)++n;return n;}
struct Model {
    int b,a,c,e,d;
    int f[N][2],back[N][2];
    set<StateSet> best;
    set<Box> seen;
    int qi=0;
    Model(int b,int a,int c,int e,int d):b(b),a(a),c(c),e(e),d(d) {
        Code u{a,a,a};
        Code v=decode(c),w=add(v,decode(e));
        if(b==1)w=add(w,u);
        for(int x=0;x<N;x++)for(int i=0;i<2;i++) f[x][i]=back[x][i]=-1;
        for(int x=0;x<N;x++){
            int z=x/64;
            Code y=decode(x%64),r=rot(y);
            if(z==2)r=add(r,u);
            f[x][0]=64*((z+1)%3)+encode(r);
            if(z)f[x][1]=64*((z+b+3)%3)+encode(add(ref(y),z==1?v:w));
            for(int i=0;i<2;i++)if(f[x][i]>=0){
                int t=f[x][i];assert(t<N&&back[t][i]<0);back[t][i]=x;
            }
        }
    }
    void check(Box allowed) {
        ++qi;
        if (!seen.insert(allowed).second)return;
        unsigned char live[N]{};
        int list[N],n=1;
        list[0]=0;live[0]=1;
        for(int j=0;j<n;j++) for(int i=0;i<2;i++){
            int y=f[list[j]][i];
            if(y<0||live[y])continue;
            int row=y/64*3;
            if(!((allowed[row]>>(y&3))&1))continue;
            if(!((allowed[row+1]>>(y>>2&3))&1))continue;
            if(!((allowed[row+2]>>(y>>4&3))&1))continue;
            live[y]=1;list[n++]=y;
        }
        n=1;list[0]=0;live[0]=2;
        for(int j=0;j<n;j++)for(int i=0;i<2;i++){
            int y=back[list[j]][i];
            if(y<0||live[y]!=1)continue;
            live[y]=2;list[n++]=y;
        }
        Box hit{};
        int edge_mask=0,degree=0;
        for(int j=0;j<n;j++){
            int x=list[j],row=x/64*3;
            for(int k=0;k<3;k++)hit[row+k]|=1u<<(x>>(2*k)&3);
            int cnt=0;
            for(int i=0;i<2;i++)if(f[x][i]>=0&&live[f[x][i]]==2) {
                edge_mask|=1<<(2*(x/64)+i);++cnt;
            }
            degree+=cnt==2;
        }
        if(edge_mask!=61||!degree)return;
        int split=-1;
        bool varied=false;
        for(int k=0;k<9;k++){
            varied|=(hit[k]&5)&&(hit[k]&10);
            if(split<0 && bit_count(hit[k])>2)split=k;
        }
        if(!varied)return;
        for(int i=0;i<3;i++){
            int j=(4-b-i)%3,l=3*i+j,r=3*((i+1)%3)+j;
            if(d<0){
                for(int k:{l,r})if((hit[k]&5)&&(hit[k]&10)){
                    for(unsigned q:{5u,10u}) {
                        if(!(q&hit[k])||(k<6&&!(q&1)))continue;
                        Box sub=hit;sub[k]&=q;
                        check(sub);
                    }
                    return;
                }
            } else {
                int t=(d+4-(i==2?a:0))%4;
                unsigned shifted=((hit[r]<<t)|(hit[r]>>(4-t)))&15;
                unsigned both=shifted|hit[l];
                if(bit_count(both)>2){
                    for(unsigned q:{3u,5u,9u,6u,10u,12u}) {
                        if((q&both)!=q)continue;
                        unsigned rr=((q>>t)|(q<<(4-t)))&15;
                        if(!(hit[l]&q)||!(hit[r]&rr)||(l<6&&!(q&1))||(r<6&&!(rr&1)))continue;
                        Box sub=hit;sub[l]&=q;sub[r]&=rr;
                        check(sub);
                    }
                    return;
                }
            }
        }
        if(split>=0) {
            for(unsigned q:{3u,5u,9u,6u,10u,12u}) {
                if((q&hit[split])!=q||(split<6&&!(q&1)))continue;
                Box sub=hit;sub[split]=q;
                check(sub);
            }
            return;
        }
        // Check the order-six phase over the component.
        unsigned char used[N]{};
        int queue[N*6],q=1;
        queue[0]=0;used[0]=1;
        for(int j=0;j<q;j++){
            int x=queue[j]/6,g=queue[j]%6,neg=g/3;
            for(int i=0;i<2;i++) {
                int y=f[x][i];
                if(y<0||live[y]!=2)continue;
                int h=i ? (g+3)%6 : neg*3+((g+(neg?2:1))%3);
                if(used[y]>>h&1)continue;
                used[y]|=1<<h;queue[q++]=6*y+h;
            }
        }
        if(q<6*n)return;
        StateSet A{};
        for(int i=0;i<n;i++)A[list[i]/64]|=uint64_t(1)<<(list[i]%64);
        for(auto B:best)if(subset(A,B))return;
        for(auto it=best.begin();it!=best.end();)if(subset(*it,A))it=best.erase(it);else ++it;
        best.insert(A);
    }
    bool grid(StateSet A, int step, int origin)const{
        int assigned[N];
        fill_n(assigned,N,-1);
        int queue[N],q=1;
        bool marked[3][3]{};
        queue[0]=0;assigned[0]=origin;
        for(int i=0;i<q;i++){
            int x=queue[i],j=assigned[x];
            if(marked[x/64][j])return false;
            marked[x/64][j]=true;
            for(int l=0;l<2;l++){
                int y=f[x][l];if(!has(A,y))continue;
                if(step==2){
                    if(!l&&x/64&&!j)return false;
                }else if(l&&!j)return false;
                int k=step==2?(j+l)%3:(j+(l?step:1)+3)%3;
                if(assigned[y]==k)continue;
                if(assigned[y]>=0)return false;
                assigned[y]=k;queue[q++]=y;
            }
        }
        return true;
    }
};
}
int main(){
    map<array<int,5>,int> counts;
    int calls=0;
    for(int b=-1;b<=1;b++)for(int a=0;a<4;a++)for(int e=0;e<64;e++){
        auto E=decode(e);
        // E + (t r^{-b}) E = 0
        Code reflected=E;
        for(int j=0;j<(3-b)%3;j++)reflected=rot(reflected);
        reflected=add(E,ref(reflected));
        if(encode(reflected))continue;
        for(int c=0;c<64;c++)for(int d=-1;d<4;d++){
            if((E[(b+3)%3]-(d<0?1:2*d))%(d<0?2:4))continue;
            Model M(b,a,c,e,d);
            Box all;all.fill(15);
            M.check(all);
            for(StateSet A:M.best){
                int chi=(2*a+E[0]+E[1]+E[2])&3;
                int n=0,degree=0,b2=9;
                for(int x=0;x<N;x++)if(has(A,x)){
                    ++n;
                    degree+=has(A,M.f[x][0])&&has(A,M.f[x][1]);
                }
                for(int t=-1;t<=2;t++)if(t!=b)for(int j=0;j<3;j++)
                    if(M.grid(A,t,j))b2=t;
                counts[{b,chi,n,degree,b2}]++;
                printf("%d %d %d %d %d %d %d",b,a,c,e,d,chi,b2);
                for(int x=0;x<N;x++)if(has(A,x))printf(" %d",x);
                printf("\n");
            }
            calls+=M.qi;
        }
    }
    for(auto [k,n]:counts)fprintf(stderr,"b=%d chi=%d states=%d degree=%d grid=%d models=%d\n",k[0],k[1],k[2],k[3],k[4],n);
    fprintf(stderr,"%d calls\n",calls);
}

