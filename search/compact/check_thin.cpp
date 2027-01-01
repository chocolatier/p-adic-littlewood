// C++17 regression. Check that the enclosure preserves every projected
// edge of the exact test, starting the cheaper method at depth three.
#define THIN_LIBRARY
#include "thin.cpp"

namespace equi {
static void compare(const Layer& exact,const Layer& coarse,U q) {
    U j=0;
    for (U i=0;i<exact.n();++i) {
        Rows x=exact.get(i,q);
        while (j<coarse.n() && !(x==coarse.get(j,q))) ++j;
        check(j<coarse.n());
        exact.each(i,[&](U v,U a){
            U matches=0;
            coarse.each(j,[&](U w,U b){
                if (a==b && exact.get(v,q)==coarse.get(w,q)) ++matches;
            });
            check(matches==1);
        });
        ++j;
    }
}
static void test(U cap,U part,bool cuts) {
    Options o;
    o.cap=cap;o.part=part;o.resume_below=0;o.audit=true;
    Layer exact,coarse,masks;
    for (U h=2;h<=14;++h) {
        U q=1u<<h;
        Result z,r;
        exact=next(move(exact),cap,q,true,false,3000000,4,part,0,z);
        if (h==2) coarse=next(move(coarse),cap,q,true,false,3000000,4,part,0,r);
        else coarse=sparse(move(coarse),h,o,r);
        coarse.tighten(2);
        compare(exact,coarse,q);
        Result s;
        o.masks=true;o.cuts=cuts;
        if (h==2) masks=next(move(masks),cap,q,true,false,3000000,4,part,0,s);
        else masks=sparse(move(masks),h,o,s);
        masks.tighten(2);
        o.masks=false;o.cuts=false;
        check(r.raw_n==s.raw_n && r.raw_m==s.raw_m);
        check(masks.n()==coarse.n() && masks.m()==coarse.m());
        for (U i=0;i<coarse.n();++i) {
            check(masks.row[i]==coarse.row[i] && masks.get(i,q)==coarse.get(i,q));
            check(masks.prior(i).lo==coarse.prior(i).lo && masks.prior(i).hi==coarse.prior(i).hi);
        }
        for (U i=0;i<coarse.m();++i) check(masks.arc[i]==coarse.arc[i]);
        cout<<cap<<','<<part<<','<<h<<','<<exact.n()<<','<<exact.m()<<','
            <<coarse.n()<<','<<coarse.m()<<endl;
        if (!exact.m()) return;
        check(coarse.m());
    }
    check(false);
}
}
int main(int argc,char** argv) {
    using namespace equi;
    bool cuts=argc==2 && string(argv[1])=="--cuts";
    check(argc==1 || cuts);
    cout<<"C,part,level,exact_vertices,exact_edges,enclosing_vertices,enclosing_edges"<<endl;
    for (U cap=4;cap<=13;++cap) for (U part:{0,1,2}) test(cap,part,cuts);
}
