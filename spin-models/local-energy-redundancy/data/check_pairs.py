"""Exhaustive small-patch cross-check for the geometry and the bounds."""
import json, csv, argparse
from itertools import combinations
from pathlib import Path
from overlap import (action,plus,I,R,S,group,GROUPS,hexagon,mirror,sparse,local_key,
                     hex_counts,direct,overlap_lists,test,exponent_certificate)
ROOT=Path(__file__).resolve().parents[1]

def powerset(t):
    a=tuple(t)
    for i in range(len(a)+1):
        yield from combinations(a,i)

def orbits(t,G):
    seen=set()
    for p in sorted(t):
        if p in seen:continue
        orb={action(g,p) for g in G}
        seen.update(orb)
        yield orb
    if seen!=t:raise ValueError('Not a stable domain')

def slow_good(K,v,G):
    for W in powerset(K):
        target={plus(p,v) for p in W}
        if not any({action(g,p) for p in W}==target for g in G): return True
    return False

def check_patch(P,G,allsubs=True):
    report=exponent_certificate(P,G)
    rows=test(P,G)
    paironly=0
    for v,K in overlap_lists(P).items():
        wt=rows[v][1]
        if allsubs: assert slow_good(K,v,G)==(wt is not None),(P,G,v,wt)
        if wt:
            assert set(wt)<=set(K)
            assert all({action(g,p) for p in wt}!={plus(p,v) for p in wt} for g in G)
            if wt[0]!=wt[1]:
                assert all(any(action(g,p)==plus(p,v) for g in G) for p in K)
                paironly+=1
    n,d=direct(P,G)
    assert (d>0)==report['positive']
    assert report['lower_d']<=d<=report['upper_d'],(P,G,d,report)
    if allsubs and len(P)<=7:
        # Direct translation relations, with local point-group orbits retained.
        cols={local_key(W,G) for W in powerset(P)}
        edges=set()
        for v,K in overlap_lists(P).items():
            for W in powerset(K):
                u=local_key(W,G)
                b=local_key(tuple(plus(p,v) for p in W),G)
                if u!=b:edges.add(tuple(sorted((u,b))))
        # Each relation identifies two basis elements in the quotient.
        parent={k:k for k in cols}
        def rep(k):
            while k!=parent[k]:k=parent[k]
            return k
        for a,b in edges:
            a,b=rep(a),rep(b)
            if a!=b: parent[a]=b
        classes={rep(k) for k in parent}
        assert len(cols)==n and n-len(classes)==d
    return len(rows),paironly

def main():
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    report={}
    for name,G in GROUPS.items():
        domain=hexagon(1)
        cases=dirs=double=0
        for choice in powerset(orbits(domain,G)):
            P=set().union(*choice)
            a,b=check_patch(P,G)
            cases+=1;dirs+=a;double+=b
        report[name]=dict(stable_subsets_of_H1=cases,directions_checked=dirs,pair_needed=double)
    # Supplement with all small symmetry-stable selections in the next shell.
    extra=dirs=double=0
    for name in ['C2','C3','C6','D6','mirror','swap']:
        G=GROUPS[name]
        orb=list(orbits(hexagon(2),G))
        for k in (1,2,3):
            for choice in combinations(orb,k):
                P=set().union(*choice)
                if len(P)>10 or P<=hexagon(1):continue
                a,b=check_patch(P,G)
                extra+=1;dirs+=a;double+=b
    report['H2_orbit_unions']=dict(cases=extra,directions_checked=dirs,pair_needed=double)
    for i in range(2,26):
        c=exponent_certificate(mirror(i),GROUPS['mirror'])
        assert c['raw_overlap']==i and c['M']==2 and c['z']==2*i
        for name in ('C6','D6'):
            c=exponent_certificate(sparse(i),GROUPS[name])
            assert c['raw_overlap']==4 and c['M']==4 and c['z']==6*i+1
    for r in range(11):
        for name in ('C6','D6'):
            c=exponent_certificate(hexagon(r),GROUPS[name])
            assert c['M']==c['raw_overlap']==3*r*r+r
            n,d=hex_counts(r,name)
            assert c['lower_d']<=d<=c['upper_d']
    report.update(regular_hexagons_checked=[0,10],mirror_rows_checked=[2,25],
                  sparse_shell_counts_checked=[2,25],status='PASS')
    print(json.dumps(report,indent=2))
if __name__=='__main__': main()
