"""Symbolic seven-site spectrum using integer polynomial arithmetic.
Polynomial keys are (power of E, power of t), with t=2 cos(k).
No floating-point operations are used in the polynomial checks.
"""
from pathlib import Path
import itertools, json, math
from collections import defaultdict
edges={(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(5,6)}
bridge={2,3}
def plus(*args):
    v=defaultdict(int)
    for p in args:
        for key,a in p.items():v[key]+=a
    return {k:a for k,a in v.items() if a}
def times(*args):
    v={(0,0):1}
    for p in args:
        w=defaultdict(int)
        for (a,b),x in v.items():
            for (c,d),y in p.items():w[a+c,b+d]+=x*y
        v={k:a for k,a in w.items() if a}
    return v
def const(c):return {(0,0):c} if c else {}
X={(1,0):1}
T={(0,1):1}
def entry(i,j):
    return plus(X if i==j else {},const(-1) if tuple(sorted((i,j))) in edges else {},
                {(0,1):-1} if i in bridge and j in bridge else {})
def determinant():
    result={}
    for perm in itertools.permutations(range(7)):
        entries=[entry(i,j) for i,j in enumerate(perm)]
        if not all(entries):continue
        inv=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
        result=plus(result,times(const((-1)**inv),*entries))
    return result
def reduce_quad(p):
    p=dict(p)
    while any(i>=2 for i,j in p):
        i,j=max(p)
        a=p.pop((i,j))
        p=plus(p,{(i-2,j):4*a,(i-1,j):-a})
    return p
def check(p,msg):
    if not p:raise RuntimeError(msg)
def main():
    poly=determinant()
    quad={(2,0):1,(1,0):1,(0,0):-4}
    cubic={(3,0):1,(2,0):-2,(1,0):-2,(2,1):-2,(1,1):2,(0,1):1}
    expected=times(X,plus(X,const(1)),quad,cubic)
    check(poly==expected,'factorization')
    check(reduce_quad(cubic)==reduce_quad(times({(1,0):4,(0,0):-7},plus(T,X,const(4)))),'crossing')
    substituted=plus({(2,0):3,(1,0):-4,(0,0):-2},
                      times({(1,0):-4,(0,0):2},{(1,0):-1,(0,0):-4}))
    check(reduce_quad(substituted)=={(0,0):18,(1,0):3},'simple crossing of the cubic branch')
    psi=[const(-4),const(-4),{(1,0):2},{(1,0):-2},{(1,0):-2},plus(X,const(4)),plus(X,const(4))]
    for i in range(7):
        check(not reduce_quad(plus(*(times(entry(i,j),psi[j]) for j in range(7)))),'eigenvector')
    hi=(-1+math.sqrt(17))/2
    lo=-1-hi
    star=math.acos((-4-lo)/2)
    def coeff(p):return [[i,j,p[i,j]] for i,j in sorted(p,reverse=True)]
    print(json.dumps(dict(status='PASS',exact_method='integer bivariate determinant and quadratic reduction',
        intracell_edges=sorted(edges),forward_bridge=sorted(itertools.product(bridge,repeat=2)),
        terms='[E power, t power, integer coefficient]',characteristic_polynomial=coeff(poly),cubic=coeff(cubic),
        remainder=coeff(reduce_quad(cubic)),all_site_residuals_zero=True,
        approx=dict(high=hi,low=lo,positive_contact_k_for_low=star,k_over_pi=star/math.pi)),indent=2))
if __name__=='__main__':main()
