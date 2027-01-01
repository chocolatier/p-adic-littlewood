// Apply full rational subdivision and SCC classification to an existing
// projected checkpoint, including one written by thin.cpp.
#define EQUI_LIBRARY
#define EQUI_WIDE_ID
#define EQUI_MAPPED
#include "equi.cpp"

int main(int argc,char** argv) {
    using namespace equi;
    try {
        if (argc<6) return 1;
        U cap=stoul(argv[1]),part=stoul(argv[2]),h=stoul(argv[3]);
        check(cap>=4 && cap<=17 && part<=2 && h>=3 && h<=18);
        Snapshot input,output;
        input.prefix=argv[4];output.prefix=argv[5];
        check(!input.prefix.empty() && !output.prefix.empty() && input.prefix!=output.prefix);
        input.map_bounds=input.map_input=true;
        U budget=MAXV,peel=0;
        bool audit=false;
        string path;
        for (int i=6;i<argc;++i) {
            string flag=argv[i];
            if (flag=="--memory" && i+1<argc) max_bytes=L(stoul(argv[++i]))<<20;
            else if (flag=="--reserve" && i+1<argc) reserve_bytes=L(stoul(argv[++i]))<<20;
            else if (flag=="--peel" && i+1<argc) peel=stoul(argv[++i]);
            else if (flag=="--log" && i+1<argc) path=argv[++i];
            else if (flag=="--audit") audit=true;
            else return 1;
        }
        auto start=chrono::steady_clock::now();
        Layer g;
        input.transfer(g,cap,h,false,part,true);
        U q=1u<<h;
        if (audit) g.validate(q);
        Table t(cap,q);
        workspace(t.bytes()+38*L(g.n())+16,"rational intervals");
        Partition p(g,t,4);
        Graph exact=p.refine(budget);
        if (audit) exact.audit();
        Result z;
        Layer result=project(p,exact,false,peel,z);
        if (audit) result.validate(q);
        if (result.m()) {
            workspace(p.bytes()+exact.bytes()+result.bytes()+4*L(result.n()),"final bounds");
            result.tighten(2);
            output.transfer(result,cap,h,false,part,false);
        }
        ofstream file;
        if (!path.empty()) {file.exceptions(ios::failbit|ios::badbit);file.open(path);}
        ostream& log=path.empty()?cout:file;
        double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        log<<"C,part,level,raw_vertices,raw_edges,cuts,vertices,edges,cycles,branches,kept,"
           <<"projected_vertices,projected_edges,estimate_bytes,seconds"<<endl;
        log<<cap<<','<<part<<','<<h<<','<<z.raw_n<<','<<z.raw_m<<','<<z.cuts<<','<<z.n<<','
           <<z.m<<','<<z.cycles<<','<<z.branches<<','<<z.kept<<','<<result.n()<<','
           <<result.m()<<','<<estimated<<','<<elapsed<<endl;
        return 0;
    } catch (const exception& e) {
        cerr<<e.what()<<", inconclusive\n";
        return 2;
    }
}
