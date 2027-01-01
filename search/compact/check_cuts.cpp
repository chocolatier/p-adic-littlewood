// Exercise both sides of every dyadic cutoff using the unrearranged
// signed floor numerators. No input checkpoint is needed.
#define THIN_LIBRARY
#include "thin.cpp"

namespace equi {
static I direct(Test e,Point x,bool left,bool upper) {
    I n=I(e.q)*x.n,d=x.d;
    if (e.t) {
        I f=I(left?e.s:e.u)*x.d+I(e.t)*x.n;
        n=I(e.q)*(x.d+(left?I(e.c):-I(e.c))*f);
        d=I(e.t)*f;
    }
    n-=upper;
    return n/d-(n%d<0);
}
static void compare(const CutTable& t,U a,U index,Interval l,Interval r) {
    U p=t.head[a*t.stride+index];
    Interval ans=l;
    bool ok=true;
    while (p) {
        const auto& link=t.list[p-1];
        Test e=link.test;
        I f=direct(e,e.t?l.hi:l.lo,true,false);
        I g=direct(e,e.t?r.hi:r.lo,false,false);
        I top=direct(e,e.t?l.lo:l.hi,true,true);
        I b=e.bound(a,t.cap)-g;
        if (f>b) {ok=false;break;}
        if (top>b) {
            I j=b+1;
            if (e.t) {
                I d=j*e.t-I(e.q)*e.c,n=I(e.q)-d*e.s;
                check(n>0 && d>0 && n<d*e.t);
                ans.lo=max(ans.lo,Point{U(n),U(d*e.t)});
            } else {
                check(j>0 && j<e.q);
                ans.hi=min(ans.hi,Point{U(j),e.q});
            }
        }
        p=link.prev;
    }
    check(ok==t.possible(a,index,l,r));
    check(ok==t.Table::possible(a,index,l,r));
    bool expected=ok && ans.lo<ans.hi;
    check(expected==t.clip_one(a,index,l,r));
    auto equal=[](Point a,Point b) {return !(a<b || b<a);};
    if (expected) check(equal(ans.lo,l.lo) && equal(ans.hi,l.hi));
}
static void audit(U cap,U h) {
    CutTable t(cap,1u<<h,true);
    L count=0;
    for (U p=0;p<t.head.size();++p) {
        for (U i=t.offset[p];i<t.offset[p+1];++i) {
            auto c=t.forbidden[i];
            auto span=[&](U key,int delta,bool narrow) {
                U x=U(clamp(I(key)+delta,I(0),I(65535)));
                U y=narrow ? x+1 : 65536;
                return c.falling ? Interval{{65536-y,65536},{65536-x,65536}} :
                                   Interval{{x,65536},{y,65536}};
            };
            for (int l:{-1,0,1}) for (int r:{-1,0,1}) for (bool narrow:{false,true}) {
                compare(t,p/t.stride,p%t.stride,span(c.left,l,narrow),span(c.right,r,narrow));
                ++count;
            }
        }
    }
    cout<<cap<<','<<h<<','<<t.forbidden.size()<<','<<count<<','<<t.bytes()<<endl;
}
}
int main(int argc,char** argv) {
    using namespace equi;
    U top=argc>1?stoul(argv[1]):15;
    check(top>=2 && top<=18);
    cout<<"C,depth,rectangles,comparisons,table_bytes"<<endl;
    for (U h=2;h<=top;++h) audit(17,h);
}
