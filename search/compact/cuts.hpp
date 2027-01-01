// Optional lookup tables for the enclosure stage. The original Table
// still supplies the predicates for exact subdivision and for auditing.
#pragma once

namespace equi {
struct CutTable : Table {
    // One forbidden rectangle per threshold pair. The left threshold
    // is retained as a rational for clipping. For dyadic enclosures use
    // the two integer tests on the endpoints instead of divisions.
    struct Cut {
        Point x;
        U left,right;
        bool falling;
        static U limit(Point z,bool falling) {
            L n=falling ? z.d-z.n : z.n;
            return U((65536*n+z.d-1)/z.d);
        }
        Cut(Point x,Point y,bool falling):x(x),
            left(limit(x,falling)),right(limit(y,falling)),falling(falling) {}
        U value(Interval z) const {
            check(z.lo.d==65536 && z.hi.d==65536);
            return falling ? 65536-z.hi.n : z.lo.n;
        }
    };
    vector<U> offset;
    vector<Cut> forbidden;
    bool fast() const {return !offset.empty();}
    L bytes() const {
        return Table::bytes()+sizeof(U)*offset.capacity()+sizeof(Cut)*forbidden.capacity();
    }
    static Point threshold(const Test& e,I j,bool left,bool always) {
        if (always) return {e.t?1u:0u,1};
        if (!e.t) {check(0<j && j<e.q);return {U(j),e.q};}
        I d=j*e.t-I(e.q)*(left?I(e.c):-I(e.c));
        I n=I(e.q)-(left?e.s:e.u)*d;
        check(d>0 && d<=e.q && n>0 && n%e.t==0 && n/e.t<d);
        return {U(n/e.t),U(d)};
    }
    CutTable(U cap,U q,bool build):Table(cap,q) {
        if (!build) return;
        offset.reserve(head.size()+1);
        constexpr Interval all{{0,1},{1,1}};
        for (U i=0;i<head.size();++i) {
            offset.push_back(ix(forbidden.size()));
            U p=head[i];
            if (p==NIL) continue;
            while (p) {
                auto& h=list[p-1];
                auto& e=h.test;
                auto [l0,l1]=e.range(all,true);
                auto [r0,r1]=e.range(all,false);
                I b=e.bound(i/stride,cap);
                check(l0+r0<=b);
                for (I j=max(l0,b+1-r1);j<=min(l1,b+1-r0);++j) {
                    I k=b+1-j;
                    Point x=threshold(e,j,true,j==l0),y=threshold(e,k,false,k==r0);
                    forbidden.emplace_back(x,y,e.t!=0);
                }
                p=h.prev;
            }
        }
        offset.push_back(ix(forbidden.size()));
    }
    bool possible(U a,U index,Interval l,Interval r) const {
        if (!fast()) return Table::possible(a,index,l,r);
        U p=a*stride+index;
        if (head[p]==NIL) return false;
        for (U i=offset[p];i<offset[p+1];++i) {
            const Cut& c=forbidden[i];
            if (c.value(l)>=c.left && c.value(r)>=c.right) return false;
        }
        return true;
    }
    bool possible(U a,Rows v,Interval l,Interval r) const {
        return possible(a,v.x,l,r) && possible(a,v.y,l,r) && possible(a,Q+v.z/2,l,r);
    }
    bool clip_one(U a,U index,Interval& l,Interval r) const {
        U p=a*stride+index;
        check(head[p]!=NIL);
        for (U i=offset[p];i<offset[p+1];++i) {
            const Cut& c=forbidden[i];
            if (c.value(r)<c.right) continue;
            if (c.falling) l.lo=max(l.lo,c.x);
            else l.hi=min(l.hi,c.x);
            if (!(l.lo<l.hi)) return false;
        }
        return true;
    }
    bool clip(U a,Rows v,Interval& l,Interval r) const {
        return clip_one(a,v.x,l,r) && clip_one(a,v.y,l,r) && clip_one(a,Q+v.z/2,l,r);
    }
};
}
