"""Independent finite check, using the last feasible placement of each support.

The only inputs are the sites and point automorphisms to be checked. Fixed
translation classes have one lexicographically last placement. Subtract the
union of all supports that can still take a forward step. Count fixed subsets
as complete cyclic orbits of an affine lattice map. No formulas or helper
functions from the other finite checks are imported.
"""
from pathlib import Path
import json
from collections import defaultdict
from math import gcd
ROOT=Path(__file__).resolve().parents[1]
def dif(x,y):return tuple(a-b for a,b in zip(x,y))
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def act(A,x):
    a,b,c,d=A
    return a*x[0]+b*x[1],c*x[0]+d*x[1]
def symmetries(P):
    result={}
    for start in ((1,0,0,1),(0,1,1,0)):
        a,b,c,d=start
        for _ in range(6):
            A=(a,b,c,d)
            # Derive the compensating translation by comparing simple sums.
            cent=(sum(x for x,y in P),sum(y for x,y in P))
            t=dif(cent,act(A,cent))
            if all(n%len(P)==0 for n in t):
                t=tuple(n//len(P) for n in t)
                if {plus(act(A,x),t) for x in P}==P:result[A]=t
            a,b,c,d=a+c,b+d,-a,-b
    return result
def allowed(P):
    dirs=defaultdict(set)
    for p in P:
        for q in P:
            if q>p:dirs[dif(q,p)].add(p)
    weights={P:1}
    for v,K in sorted(dirs.items(),key=lambda item:-len(item[1])):
        d=defaultdict(int,weights)
        for T,c in weights.items():
            overlap=T&K
            if overlap: d[overlap]-=c
        weights={k:v for k,v in d.items() if v}
    return weights
def invariant_sets(P,A,b):
    """Reduce the partial affine action to its largest invariant subset."""
    R=set(P)
    while R:
        prev=len(R)
        R.intersection_update({plus(act(A,x),b) for x in R})
        if len(R)==prev:break
    count=1
    while R:
        x=R.pop()
        y=plus(act(A,x),b)
        while x!=y:
            R.remove(y)
            y=plus(act(A,y),b)
        count*=2
    return count-1

def admissible(P,A):
    if A==(1,0,0,1):return (1<<len(P))-1
    return sum(invariant_sets(P,A,b) for b in {dif(x,act(A,y)) for x in P for y in P})
def check():
    records=json.loads((ROOT/'data'/'finite_counts.json').read_text(encoding='utf8'))
    report={}
    for name,record in records.items():
        P=frozenset(tuple(p) for p in record['sites'])
        weights=allowed(P)
        checkset=[]
        for g,t in symmetries(P).items():
            L=invariant_sets(P,g,t)+1
            D=1+sum(c*admissible(T,g) for T,c in weights.items())
            checkset.append((g,t,L,D))
        expected={(tuple(s['linear']),tuple(s['offset']),s['local'],s['global_fixed'])
                  for s in record['result']['signatures']}
        if set(checkset)!=expected:raise ArithmeticError((name,set(checkset)^expected))
        report[name]=dict(terms=len(weights),verified_actions=len(checkset),status='PASS')
        print(name,len(weights),len(checkset),'PASS',flush=True)
    (ROOT/'data'/'last_placement.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':check()
