"""Pair test and exact counts for energy displacements. Python 3.10+, standard library.

Examples
  python scripts/overlap.py --radius 3 --group D6
  python scripts/overlap.py --sites '[[0,0],[1,0],[2,0]]' --group I --enumerate
  python scripts/overlap.py --mirror 8 --group mirror
Use a finite list of integer axial lattice sites. "mirror" is (-x-y,y).
For a general patch the program returns an exponent certificate, not an exact
rank unless --enumerate is requested. Hexagons use the proved closed forms.
"""
from __future__ import annotations
from collections import defaultdict
from itertools import combinations,product
import argparse, json
from typing import Iterable

Point=tuple[int,int]
Matrix=tuple[int,int,int,int]
I=(1,0,0,1)
R=(0,-1,1,1)
S=(0,1,1,0)
MIRROR=(-1,-1,0,1)

def mul(A:Matrix,B:Matrix) -> Matrix:
    a,b,c,d=A; e,f,g,h=B
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def action(g:Matrix,u:Point) -> Point:
    a,b,c,d=g; x,y=u
    return a*x+b*y,c*x+d*y

def plus(a:Point,b:Point): return a[0]+b[0],a[1]+b[1]
def minus(a:Point,b:Point): return a[0]-b[0],a[1]-b[1]

def group(gen:Iterable[Matrix]) -> tuple[Matrix,...]:
    seen={I}
    for g in gen:
        current=list(seen)
        while current:
            p=current.pop()
            for h in tuple(seen)+(g,):
                for w in (mul(p,h),mul(h,p)):
                    if w not in seen:
                        seen.add(w)
                        current.append(w)
                        if len(seen)>12: raise ValueError('Expected a finite lattice point group in dimension two')
    return tuple(sorted(seen))

GROUPS={'I':group(()),'C2':group(((-1,0,0,-1),)),'C3':group((mul(R,R),)),
        'C6':group((R,)),'D6':group((R,S)),'mirror':group((MIRROR,)),'swap':group((S,))}

def hexagon(r:int):
    if r<0: raise ValueError('Radius must be nonnegative')
    return {(x,y) for x,y in product(range(-r,r+1),repeat=2) if abs(x+y)<=r}

def sparse(n:int):
    if n<0: raise ValueError('Number of shells must be nonnegative')
    return {(0,0)}|{(x*5**j,y*5**j) for j in range(n) for x,y in hexagon(1)-{(0,0)}}

def mirror(n:int):
    if n<0: raise ValueError('Number of rows must be nonnegative')
    return {(s-3**j,2*3**j) for j in range(n) for s in (-1,1)}

def check_group(P,G):
    if len(set(G))!=len(G) or I not in G or any(mul(g,h) not in G for g,h in product(G,repeat=2)):
        raise ValueError('Not a finite group')
    for a,b,c,d in G:
        if abs(a*d-b*c)!=1: raise ValueError('Not an integer lattice automorphism')
    if any(action(g,p) not in P for g in G for p in P):
        raise ValueError('The patch is not stable under the specified point group')

def overlap_lists(P):
    """One append per ordered pair. No nonzero translation is repeated for a fixed start."""
    buckets=defaultdict(list)
    ordered=sorted(P)
    for p in ordered:
        for q in ordered:
            if q!=p: buckets[minus(q,p)].append(p)
    return buckets

def distinguishing_pair(K,v,G,Q):
    """The argument in LEL/PairWitness.lean needs at most one unequal-radius test."""
    for p in K:
        if all(action(g,p)!=plus(p,v) for g in G): return (p,p)
    # The surviving points lie on a single perpendicular bisector in the averaged norm.
    p=K[0]
    q=next((t for t in K if Q[t]!=Q[p]),None)
    if q is None:
        if len(K)>2: raise ArithmeticError('A line cannot meet one ellipse in three points')
        if len(K)<2: return None
        q=K[1]
    goal={plus(p,v),plus(q,v)}
    if any({action(g,p),action(g,q)}==goal for g in G): return None
    return p,q

def test(P,G):
    check_group(P,G)
    Q={p:sum(x*x+y*y for x,y in (action(g,p) for g in G)) for p in P}
    return {v:(len(K),distinguishing_pair(K,v,G,Q)) for v,K in overlap_lists(P).items()}

def exponent_certificate(P,G):
    rows=test(P,G)
    keep=[v for v in rows if rows[v][1] is not None]
    best=max(keep,key=lambda v:rows[v][0],default=None)
    m=0 if best is None else rows[best][0]
    z=len(P); k=len(G)
    # If a witness exists, LEL.lower_witness works directly with d instead of 1+d.
    lower=((1<<max(0,m-2*k))+k-1)//k if best else 0
    upper=min(1<<z,z*z*(1<<m)) if best else 0
    return dict(z=z,group_order=k,raw_overlap=max((k for k,_ in rows.values()),default=0),
        M=m,positive=bool(keep),best_shift=best,witness=rows[best][1] if best else None,
        lower_d=lower,upper_d=upper,nonzero_shifts=len(rows),distinguishing_shifts=len(keep))

def hex_counts(r:int,name:str):
    """Return (number of local structures, displacement dimension) exactly."""
    if name not in ('C6','D6') or r<0: raise ValueError('Expected C6 or D6 and r >= 0')
    z=3*r*(r+1)+1; b=3*r*r; m=b+r
    small=(1<<m)-(1<<(m//2))
    tri=(1<<b)+2*(1<<(r*r))
    count=(1<<z)+2*(1<<(1+(z-1)//6))+2*(1<<(1+(z-1)//3))+(1<<((z+1)//2))
    if name=='C6':
        val=3*small-2*(tri-3)
    else:
        count+=3*((1<<((z+2*r+1)//2))+(1<<((z+2*(r//2)+1)//2)))
        val=3*(small+(1<<(m//2+r))-(1<<(m//2+(r+1)//2)))-2*(tri-3*(1<<(m//2)))
    g=len(GROUPS[name])
    if count%g or val%g or not 0<=val<count: raise ArithmeticError('A dimension check failed')
    return count//g,val//g

def local_key(A,G):
    return min(tuple(sorted(action(g,p) for p in A)) for g in G)

def normalize(A):
    if not A:return ()
    a=min(x for x,y in A); b=min(y for x,y in A)
    return tuple(sorted((x-a,y-b) for x,y in A))

def direct(P,G):
    """Independent small-patch count by quotienting the full power set twice."""
    check_group(P,G)
    if len(P)>20: raise ValueError('Explicit enumeration beyond 20 sites is disabled')
    keys=set(); shapes=set()
    for k in range(len(P)+1):
        for A in combinations(sorted(P),k):
            key=local_key(A,G)
            if key in keys:continue
            keys.add(key)
            shapes.add(min(normalize(tuple(action(g,p) for p in A)) for g in G))
    return len(keys),len(keys)-len(shapes)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    opt=a.add_mutually_exclusive_group(required=True)
    opt.add_argument('--sites',help='JSON array of integer pairs')
    opt.add_argument('--radius',type=int,help='Full triangular-lattice hexagon')
    opt.add_argument('--mirror',type=int,help='Two symmetry-related sites per row')
    opt.add_argument('--sparse',type=int,help='Central site and radii 1,5,25,...')
    a.add_argument('--group',choices=GROUPS,default='D6')
    a.add_argument('--enumerate',action='store_true')
    args=a.parse_args()
    if args.radius is not None:P=hexagon(args.radius)
    elif args.mirror is not None:P=mirror(args.mirror)
    elif args.sparse is not None:P=sparse(args.sparse)
    else:
        raw=json.loads(args.sites)
        if not isinstance(raw,list) or not all(isinstance(k,list) and len(k)==2 and
                    all(type(x) is int for x in k) for k in raw): a.error('Expected integer pairs')
        P=set(map(tuple,raw))
        if len(P)!=len(raw):a.error('Duplicate site')
    G=GROUPS[args.group]
    out=exponent_certificate(P,G)
    out['group']=args.group
    if args.radius is not None and args.group in ('C6','D6'):
        out['n'],out['d']=hex_counts(args.radius,args.group)
    if args.enumerate:
        n,d=direct(P,G)
        if 'd' in out and (n,d)!=(out['n'],out['d']):raise ArithmeticError('Counts disagree')
        out.update(n=n,d=d)
    if 'd' in out and not out['lower_d']<=out['d']<=out['upper_d']:raise ArithmeticError('Bounds')
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
