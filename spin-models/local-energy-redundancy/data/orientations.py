"""Audit orientation conventions in the four-site and ten-site Table I entries.

For the rhombus, compute integer Hamiltonian rows in actual pattern coordinates
on a side five torus. The full polynomial is multilinear of degree at most four,
so all configurations with <=4 up spins determine it exactly by triangularity.
For the ten-site triangle also check the finite shape counts (1024 supports).
No floating-point algebra. No loaded Lean results.
"""
from itertools import combinations
from fractions import Fraction
from pathlib import Path
from math import comb
import json
from overlap import GROUPS, normalize, action, plus, I
from finite_counts import affine_group, original
ROOT=Path(__file__).resolve().parents[1]

def rref(M):
    a=[[Fraction(x) for x in row] for row in M]
    piv=[]
    for j in range(len(a[0])):
        i=len(piv)
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None: continue
        a[i],a[k]=a[k],a[i]
        p=a[i][j]
        a[i]=[v/p for v in a[i]]
        for t,row in enumerate(a):
            if t==i or not row[j]: continue
            p=row[j]; a[t]=[v-p*w for v,w in zip(row,a[i])]
        piv.append(j)
    null=[]
    for j in range(len(a[0])):
        if j in piv: continue
        v=[Fraction(0)]*len(a[0]); v[j]=Fraction(1)
        for i,k in enumerate(piv):v[k]=-a[i][j]
        assert all(sum(e*b for e,b in zip(row,v))==0 for row in M)
        null.append(list(map(str,v)))
    return len(piv),null

def shape_rank(P,mirrors,all_orientations):
    acts=list(affine_group(P,mirrors))
    G=GROUPS['D6' if mirrors else 'C6'] if all_orientations else [g for g,t in acts]
    local=set(); global_terms=set()
    for n in range(len(P)+1):
        for A in combinations(P,n):
            local.add(min(tuple(sorted(plus(action(g,p),t) for p in A)) for g,t in acts))
            global_terms.add(min(normalize(tuple(action(g,p) for p in A)) for g in G))
    return len(local),len(global_terms)

def from_hamiltonian(mirrors,L=5):
    # The rhombus is listed in the order 0,e,f,e+f. Its two inequivalent
    # diagonals have squared triangular lengths 3 and 1.
    P=[(0,0),(1,0),(0,1),(1,1)]
    # Local relabelings preserve the rhombus as an unlabelled lattice set.
    rot=(3,2,1,0);swap=(0,2,1,3);cross=(3,1,2,0)
    perm=[(0,1,2,3),rot]+([swap,cross] if mirrors else [])
    def label(m):
        return min(sum(((m>>a)&1)<<g[a] for a in range(4)) for g in perm)
    labels=sorted(set(map(label,range(16))))
    idx=[labels.index(label(m)) for m in range(16)]
    # Explicit rotations by 0,60,120 degrees suffice. The half turn of
    # each template is just a translation with the local order reversed.
    templates=[P,[(0,0),(0,1),(-1,1),(-1,2)],
                 [(0,0),(-1,1),(-1,0),(-2,1)]]
    assert all(max(u[d] for u in q)-min(u[d] for u in q)<=2 for q in templates for d in (0,1))
    assert L>4
    patterns=[[tuple(1<<((x+u)%L+L*((y+v)%L)) for u,v in T)
                for x in range(L) for y in range(L)] for T in templates]
    n=len(labels)
    grams=[[[0]*n for _ in range(n)] for _ in range(2)]
    samples=0
    for k in range(5):
        for A in combinations(range(L*L),k):
            mask=sum(1<<j for j in A);samples+=1
            row=[0]*n
            for t,stencils in enumerate(patterns):
                for a,b,c,d in stencils:
                    m=(1 if a&mask else 0)+(2 if b&mask else 0)+(4 if c&mask else 0)+(8 if d&mask else 0)
                    row[idx[m]]+=1
                if t==1:continue
                assert sum(row)==(t+1)*L*L
                M=grams[t//2]
                nz=[j for j,v in enumerate(row) if v]
                for i in nz:
                    for j in nz: M[i][j]+=row[i]*row[j]
    assert samples==sum(comb(L*L,k) for k in range(5))
    records=[]
    for M in grams:
        rank,null=rref(M)
        records.append(dict(n=n,rank=rank,d=n-rank,gram=M,kernel=null))
    return dict(side=L,samples=samples,local_representatives=labels,
                fixed=records[0],rotated=records[1])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    results={}
    for mirrors in [True,False]:
        h=from_hamiltonian(mirrors)
        results['with_mirrors' if mirrors else 'rotations_only']=h
        for key in ('rhombus','triangle10'):
            for which in ('fixed','rotated'):
                n,rank=shape_rank(original()[key],mirrors,which=='rotated')
                if key=='rhombus':
                    assert n==h[which]['n'] and rank==h[which]['rank']
                else:h['triangle10_'+which]=dict(n=n,rank=rank,d=n-rank)
                print(key,'mirrors' if mirrors else 'proper',which,n,rank,n-rank)
    (ROOT/'data'/'orientations.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
