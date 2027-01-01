"""Exact, integer small-defect classification on the infinite triangular lattice.
No finite torus or floating-point energy test is used in this check.
The preliminary reduction to at most four holes uses the proof in the note.
"""
from itertools import combinations
from collections import Counter
import json

E=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
H=((1,1),(-1,2),(-2,1),(-1,-1),(1,-2),(2,-1))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def dist(a,b):
    u,v=a[0]-b[0],a[1]-b[1]
    return u*u+v*v+u*v
def check(b,s):
    if not b:raise ValueError(s)
def signature(h,p):
    ds=Counter(dist(a,b) for X in (h,p) for a,b in combinations(X,2))
    ds.subtract(dist(a,b) for a in h for b in p)
    return tuple(sorted((int(k),int(v)) for k,v in ds.items() if v))
def run():
    # If a <= 3 and 2 <= m <= 4, e_H >= 2m-3 implies H is connected.
    # A disconnected m-set here has at most choose(m-1,2) < 2m-3.
    # All its edges are covered by selected triangles. A new site
    # incident to no hole would imply e_H >= 2m-2, impossible.
    patches={((0,0),)}
    out={}
    for m in range(2,5):
        patches={tuple(sorted(h+(x,))) for h in patches for u in h for d in H
                 for x in [add(u,d)] if x not in h}
        sig=Counter();ex=dict(); inspected=0
        sets=[]
        for h in sorted(patches):
            fh=sum(dist(a,b)==3 for a,b in combinations(h,2))
            check(fh<=2*m-3,'too many hole edges')
            if fh<2*m-3: continue
            sets.append(h)
            nb=sorted({add(v,u) for v in h for u in E})
            incid={w:sum(dist(w,u)==1 for u in h) for w in nb}
            for p in combinations(nb,m):
                inspected+=1
                r=sum(incid[w] for w in p)
                if r<3*m-3:continue
                e=sum(dist(a,b)==1 for a,b in combinations(p,2))
                a=3*m-r+e
                if a>3:continue
                check(a==3,'low-energy cluster with a<3')
                z=signature(h,p)
                sig[z]+=1
                ex.setdefault(z,dict(holes=h,added=p))
        out[str(m)]=dict(connected_hole_sets=len(patches),eligible_hole_sets=len(sets),
              selected_position_sets=inspected, surviving=sum(sig.values()),
              data=[dict(coefficients=q,count=sig[q],example=ex[q]) for q in sorted(sig)])
        expected={2:{((1,-3),(3,1)),((1,-3),(3,2),(4,-1)),((1,-3),(3,1),(4,1),(7,-1)),
                     ((1,-3),(3,2),(7,-1))},
                  3:{((1,-6),(3,6),(4,-3))},4:set()}
        check(set(sig)==expected[m],'unexpected table')
    print(json.dumps(dict(status='PASS',meaning='total cost = m J + sum coefficient * V(sqrt(distance_squared))',
                          convention='hole sets contain the origin, no rotational quotient',rows=out),indent=2))
if __name__=='__main__':run()
