"""Exact finite counts by inclusion-exclusion over possible anchor sites.

Works for affine stabilizers of a finite triangular-lattice patch. A nonempty
translation class has a unique representative whose first point is (0,0)
in any translation-compatible total order. Possible patches for that
representative are a union of downsets, one for each anchor. We combine
equal intersections and count fixed sets of each affine permutation by
cycles. This is independent of the six canonical representatives in Lean.

The number of distinct intersections can be exponential for arbitrary inputs.
The checked examples have small intersection families. All arithmetic is integral.
"""
from __future__ import annotations
import sys, csv, json, argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
from overlap import GROUPS, plus, minus, action, I, hexagon, hex_counts
from check_closed import predicted_characters, GROUP as order12

ROOT=Path(__file__).resolve().parents[1]
ZERO=(0,0)

def order(p,mode):
    x,y=p
    # The second order is deliberately not an axial symmetry of the first.
    return (x,y) if mode==0 else (2*x+5*y,y)

def affine_group(P,mirrors):
    group=GROUPS['D6' if mirrors else 'C6']
    for g in group:
        trans={action(g,p) for p in P}
        t=minus(min(P),min(trans))
        if {plus(q,t) for q in trans}==P:yield g,t

def downsets(P,mode):
    keys={p:order(p,mode) for p in P}
    domains=[frozenset(minus(q,p) for q in P if keys[q]>=keys[p]) for p in P]
    # If D is contained in a larger domain it contributes no new support.
    maximal=[d for d in domains if not any(d<k for k in domains)]
    weights=Counter()
    for D in sorted(maximal,key=lambda z:(-len(z),sorted(z))):
        changes=Counter({D:1})
        for A,c in weights.items():
            changes[A&D]-=c
        weights.update(changes)
        weights=Counter({k:v for k,v in weights.items() if v})
    assert sum(weights.values())==1 and all(ZERO in k for k in weights)
    return weights

def count_cycles(P,g,t,mandatory_zero):
    """Count invariant subsets of P, including only those containing zero on request.

    The affine map is one-to-one on the infinite lattice. A closed cycle
    in P can be selected or omitted as a whole. Every chain leaving P is
    forbidden. The orbit of zero must close for an anchored support.
    """
    remaining=set(P)
    n=0
    if mandatory_zero:
        p=ZERO
        while p in remaining:
            remaining.remove(p)
            p=plus(action(g,p),t)
        if p!=ZERO:return 0
    while remaining:
        start=next(iter(remaining));p=start
        while p in remaining:
            remaining.remove(p)
            p=plus(action(g,p),t)
        n+=int(p==start)
    return 1<<n

def fixed_global(weights,g):
    # For gA+t=A, t is the image of 0 and must belong to A.
    # The translating offset is unique for nonempty finite A.
    if g==I:
        return 1+sum(c*(1<<(len(D)-1)) for D,c in weights.items())
    return 1+sum(c*sum(count_cycles(D,g,t,True) for t in D) for D,c in weights.items())

def count(P,mode=0):
    if not P:raise ValueError('The patch must be nonempty')
    weights=downsets(P,mode)
    syms=list(affine_group(P,True))
    proper=list(affine_group(P,False))
    loc={g:count_cycles(P,g,t,False) for g,t in syms}
    glo={g:fixed_global(weights,g) for g,t in syms}
    def take(gs):
        a,r=divmod(sum(loc[g] for g,t in gs),len(gs))
        b,s=divmod(sum(glo[g] for g,t in gs),len(gs))
        assert not (r or s) and 1<=b<=a
        return dict(order=len(gs),n=a,classes=b,d=a-b)
    signatures=[dict(linear=g,offset=t,local=loc[g],global_fixed=glo[g],difference=loc[g]-glo[g])
                for g,t in syms]
    return dict(z=len(P),proper=take(proper),all=take(syms),signatures=signatures),len(weights)

def direct_affine(P,mirrors):
    actions=list(affine_group(P,mirrors))
    local=set(); glob=set()
    for k in range(1,len(P)+1):
        for A in combinations(sorted(P),k):
            q=[tuple(sorted(plus(action(g,p),t) for p in A)) for g,t in actions]
            local.add(min(q))
            glob.add(min(tuple(minus(p,B[0]) for p in B) for B in q))
    return 1+len(local),len(local)-len(glob)

def original():
    H=hexagon(2)
    return {'edge':{(0,0),(1,0)},'triangle':{(0,0),(1,0),(0,1)},
            'rhombus':{(0,0),(1,0),(0,1),(1,1)},'hex1':hexagon(1),
            'triangle10':{(x,y) for x in range(4) for y in range(4-x)},
            'shell13':{(x,y) for x,y in H if x*x+x*y+y*y<=3},'hex2':H}

def verify():
    if not __debug__:raise RuntimeError('Do not run with -O')
    rows=original()
    orig={'edge':(3,0,None,None),'triangle':(4,0,None,None),'rhombus':(9,2,10,None),
          'hex1':(26,3,28,3),'triangle10':(208,20,352,37),
          'shell13':(828,59,1400,103),'hex2':(45336,3504,87600,6753)}
    U=hexagon(1)-{ZERO}
    rows.update(hex3=hexagon(3),hex4=hexagon(4),
                arm43=hexagon(3)|{(4*x,4*y) for x,y in U},
                sep43=hexagon(3)|{(5*x,5*y) for x,y in U})
    out={}
    differences=[]
    for name,P in rows.items():
        a,k=count(P,0);b,l=count(P,1)
        assert a==b,(name,a,b)
        A,B=a['all'],a['proper']
        tup=(A['n'],A['d'],B['n'],B['d'])
        if name in orig:
            for index,(x,y) in enumerate(zip(orig[name],tup)):
                if x is not None and x!=y:
                    differences.append((name,index,x,y))
                    print('PUBLISHED DIFFERENCE',name,index,x,y,flush=True)
        if name.startswith('hex'):
            r=int(name[3:])
            assert hex_counts(r,'C6')==tup[2:] and hex_counts(r,'D6')==tup[:2]
            ch={x['linear']:x['difference'] for x in a['signatures']}
            assert [ch[g] for g in order12]==predicted_characters(r,2)
        if len(P)<=13:
            assert direct_affine(P,True)==tup[:2] and direct_affine(P,False)==tup[2:]
        out[name]=dict(sites=sorted(P),intersections=[k,l],result=a,
                       direct_power_set_check=(len(P)<=13),raw_published_fields=orig.get(name))
        print(name,len(P),k,l,*tup,flush=True)
    assert out['arm43']['result']['all']['n']==out['sep43']['result']['all']['n']
    # Regression guard. Retain the discrepancy and keep the two conventions separate.
    assert differences==[('rhombus',1,2,1)],differences
    target=ROOT/'data'/'finite_counts.json'
    target.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print('PASS independent anchor orders, all shapes. Printed table differences:',differences)
if __name__=='__main__':verify()
