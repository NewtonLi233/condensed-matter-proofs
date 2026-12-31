"""Generate the exact hopping sets and plot data for both figures. No drawing.
Python 3.10+ standard library only. The analytic formulas fix the extrema.
Integer elimination checks all finite rings without a rank tolerance.
"""
from pathlib import Path
from collections import Counter
import math, cmath, csv, json, hashlib
here=Path(__file__).resolve().parent
models={'short':((0,1,4),(0,2,7)),'m4':((0,1,4),(0,2,10)),'m5':((0,1,5),(0,2,10))}
def write(name,cols,rows):
    with (here/name).open('w',newline='',encoding='utf-8') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(cols)
        w.writerows(rows)
def diff(P,Q):return [i-j for i in P for j in Q]
def hopping(P,Q):
    A=sorted(d for d in diff(P,P) if d)
    B=sorted(d for d in diff(Q,Q) if d)
    C=sorted(diff(P,Q))
    assert (len(set(A)),len(set(B)),len(set(C)))==(6,6,9)
    assert set(A).isdisjoint(B) and 1 in A and 0 in C
    assert Counter(diff(A+[0]*3,B+[0]*3))==Counter(diff(C,C))
    return [A,C,sorted(-i for i in C),B]
hops={s:hopping(*pq) for s,pq in models.items()}
assert [max(abs(d) for row in a for d in row) for a in hops.values()]==[7,10,10]
assert Counter(diff((0,4,5,7),(0,4,5,7)))==Counter(hops['short'][0]+hops['short'][3]+[0]*4)
write('hoppings.csv',['model','source','target','shift','weight'],
      ((s,'AB'[i//2],'AB'[i%2],d,1) for s,ls in hops.items() for i,row in enumerate(ls) for d in row))
write('fig1_state.csv',['cell','A','B'],((i,int(i in models['short'][1]),-int(i in models['short'][0])) for i in range(8)))
def symbol(z,X):return sum(z**a for a in X)
def pair(s,z):
    P,Q=models[s]
    D=abs(symbol(z,P))**2+abs(symbol(z,Q))**2
    A,C,Cm,B=hops[s]
    a,c,cm,b=(symbol(z,X) for X in (A,C,Cm,B))
    assert max(abs(a.imag),abs(b.imag),abs(c.conjugate()-cm))<1e-12
    v=math.sqrt((a.real-b.real)**2+4*abs(c)**2)
    bands=((a.real+b.real-v)/2,(a.real+b.real+v)/2)
    return D,max(abs(bands[0]+3),abs(bands[1]-(D-3)))
rows=[]
err=0
for j in range(3601):
    x=j/3600
    z=cmath.exp(1j*math.pi*x)
    (d,r),(g4,r4),(g5,r5)=[pair(s,z) for s in models]
    err=max(err,r,r4,r5,abs(d-2-abs(1+z**4+z**5+z**7)**2))
    # Preserve exact values at rational phases used in the manuscript.
    anchors={0:(18,18,18),1200:(5,1,4),1800:(6,6,6),2400:(3,3,0),3600:(2,10,10)}
    if j in anchors:
        assert max(abs(a-b) for a,b in zip((d,g4,g5),anchors[j])) < 1e-10
        d,g4,g5=anchors[j]
    rows.append((j,x,-3,d-3,d,g4,g5))
assert err<1e-11
write('bands.csv',['j','k_over_pi','E_flat','E_plus_short','Delta_short','Delta_4','Delta_5'],rows)
def rank(Z):
    A=[r.copy() for r in Z]
    n=0
    for j in range(len(A[0])):
        i=next((k for k in range(n,len(A)) if A[k][j]),None)
        if i is None:continue
        A[n],A[i]=A[i],A[n]
        p=A[n]
        for k in range(n+1,len(A)):
            q=A[k]
            if q[j]:
                row=[p[j]*x-q[j]*y for x,y in zip(q,p)]
                div=math.gcd(*row) or 1
                A[k]=[v//div for v in row]
        n+=1
    return n
def check_ring(s,L):
    P,Q=models[s]
    H=[[0]*(2*L) for _ in range(2*L)]
    W=[[0]*L for _ in range(2*L)]
    for x in range(L):
        for i,entries in enumerate(hops[s]):
            for d in entries:
                H[2*x+i//2][2*((x+d)%L)+i%2]+=1
        for y in Q: W[2*((x+y)%L)][x]=1
        for y in P: W[2*((x+y)%L)+1][x]=-1
    assert all(sum(row)==15 and row[i]==0 and max(row)==1 for i,row in enumerate(H))
    assert all(list(col)==row for col,row in zip(zip(*H),H))
    for i in range(2*L):H[i][i]+=3
    for col in zip(*W):
        support=[(j,a) for j,a in enumerate(col) if a]
        assert all(sum(row[j]*a for j,a in support)==0 for row in H)
    d=2*L-rank(H)
    r=rank(W)
    t=2 if s=='m5' and L%3==0 else 0
    assert (d,r)==(L+t,L-t)
    return d,r
rings=[]
for L in range(21,37):
    d4,r4=check_ring('m4',L)
    d5,r5=check_ring('m5',L)
    rings.append((L,d4,r4,d5,r5,d5-L,r5-L))
write('rings.csv',['L','D4','T4','D5','T5','D5_minus_L','T5_minus_L'],rings)
out=dict(status='PASS',momenta=len(rows),models=list(models),max_abs_error=err,ring_matrices=2*len(rings),
         rank_method='exact integer row elimination',anchors_k_over_pi=['0','1/3','1/2','2/3','1'],
         sha256={x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in sorted(here.glob('*.csv'))})
print(json.dumps(out,indent=2))
(here/'validation.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
