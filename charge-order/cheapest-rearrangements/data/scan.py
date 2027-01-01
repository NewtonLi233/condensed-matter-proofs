"""Floating-point physics checks. No proof or optimization uses this sampled grid.
Requires NumPy and SciPy. Distances use the moire lattice constant a.
d = total separation between the two gates divided by a. Symmetric gates.
"""
from pathlib import Path
import csv, math, json
from math import exp,pi,erfc,sqrt,log,ceil
import numpy as np
from scipy.special import k0,zeta
out=Path(__file__).resolve().parent
t0=.6
Omega=sqrt(3)/2
Eunit=1439.9645478/(7.98*3.9)
hop=1.81
def write(name,rows):
    with (out/name).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        w.writeheader();w.writerows(rows)
def bessel(q,d):
    """Poisson sum in the gate normal, q is squared radius."""
    r=np.sqrt(np.asarray(q,dtype=float))
    result=np.zeros_like(r)
    for l in range(ceil(23*d/pi)+2):
        term=k0((2*l+1)*pi/d*r)
        result+=term
        if np.max(abs(term))<1e-22:break
    return result*(4/d)
def images(q,d):
    """Euler transform of the alternating image-charge series."""
    a=np.arange(1,98,dtype=float)
    v=1/np.sqrt(q+(d*a)**2)
    terms=[]
    for j in range(96):
        terms.append(float(v[0])/(2**(j+1)))
        v=v[:-1]-v[1:]
    return 1/sqrt(q)-2*math.fsum(terms)
def W(j,d=None):
    def w(x):return erfc(sqrt(x*t0))/sqrt(x)
    if d is None:return w(j)
    return w(j)+2*math.fsum((-1)**n*w(j+(n*d)**2) for n in range(1,ceil(10/d)+1))
def rec_norms(L):
    for i in range(-L,L+1):
        for j in range(-L,L+1):
            p=i+1/3;q=j-1/3
            yield (4*pi/sqrt(3))*sqrt(p*p-p*q+q*q)
def sector(R=14):
    for i in range(1,R+1):
        for j in range(R+1):
            yield i,j,i*i+i*j+j*j
def Jinf():
    soft=2*sqrt(t0/pi)-(2*pi/Omega)*math.fsum(erfc(g/(2*sqrt(t0)))/g for g in rec_norms(9))
    high=math.fsum((-6 if (i-j)%3==0 else 3)*W(k) for i,j,k in sector())
    return soft+high
J0=Jinf()
def J_gate(d):
    return J0-2*log(2)/d+(4*pi/Omega)*math.fsum(exp(-d*g)/(g*(1+exp(-d*g))) for g in rec_norms(ceil(12/d)+6))
def kappa(d):
    T=math.fsum((i+j)*W(3*k,d) for i,j,k in sector())
    return W(1,d)-5*T+4*W(4,d),T-2*W(4,d)
def direct(d,rc):
    i,j=np.mgrid[-rc*2:rc*2+1,-rc*2:rc*2+1]
    q=i*i+j*j+i*j
    sel=(q>0)&(q<=rc*rc)
    i=i[sel];j=j[sel];q=q[sel]
    unique,ids=np.unique(q,return_inverse=True)
    a=bessel(unique,d)[ids]
    J=np.where((i-j)%3==0,-a,.5*a).sum()
    R=a.sum()
    return float(J),float(R),i,j,a,q
def examples(d,J):
    rows=[]
    tests={'hop':([(0,0)],[(1,0)]),
           'pair':([(0,0),(1,1)],[(1,0),(0,1)]),
           'flip':([(0,0),(1,1),(-1,2)],[(1,0),(-1,1),(0,2)])}
    for label,(holes,new) in tests.items():
        pts=holes+new
        assert len(set(pts))==len(pts)
        assert all((i-j)%3==0 for i,j in holes) and all((i-j)%3!=0 for i,j in new)
        delta={p:(-1 if p in holes else 1) for p in pts}
        assert sum(delta.values())==0
        def q(x,y):
            i=x[0]-y[0]; j=x[1]-y[1]
            return i*i+j*j+i*j
        cost=len(holes)*J+math.fsum(delta[p]*delta[w]*images(q(p,w),d) for p in pts for w in pts if p<w)
        if d==10:
            for i in range(-5,6):
                for j in range(-5,6):
                    occ=int((i-j)%3==0)
                    diff=delta.get((i,j),0)
                    rows.append(dict(state=label,i=i,j=j,x_over_a=i+j/2,y_over_a=j*sqrt(3)/2,before=occ,after=occ+diff,delta=diff))
        yield cost
    if d==10:write('defect_sites.csv',rows)
def main():
    rows=[];err_F=err_V=0
    for d in [.5,.75,1,1.25,1.5,1.75,2,2.5,3,3.5,4,4.5,5,6,7,8,9,10,12,14,16,18,20,25,30]:
        j,R,*_=direct(d,ceil(13*d+8))
        J=J_gate(d)
        r=np.array([1,3,4,7]);A,B,C,D=bessel(r,d)
        err_F=max(err_F,abs(j-J))
        err_V=max(err_V,float(np.max(np.abs([w-images(int(l),d) for l,w in zip(r,(A,B,C,D))]))))
        K,s=kappa(d)
        dh=J-A
        u=J-2*A+B;v=2*J-5*A+6*B-3*C
        assert min(K,s,dh,u,v,4*K-dh-v,u-v,dh/2-v,3*K-.47889*A)>0
        assert np.allclose(list(examples(d,J)),[dh,dh+u,dh+v],rtol=0,atol=2e-14)
        rows.append(dict(d_over_a=d,V1_meV=Eunit*A,V2_meV=Eunit*B,V3_meV=Eunit*C,
            J_meV=Eunit*J,neutral_min_meV=Eunit*dh,nearest_match_meV=Eunit*dh/2,
            Veff_over_t=Eunit*dh/(2*hop),universal_gap_floor_meV=.47889*Eunit*A,
            charge_gap_floor_3kappa_meV=3*Eunit*K,
            four_bond_floor_meV=4*Eunit*K,excess_two_meV=Eunit*u,excess_three_meV=Eunit*v,
            large_d_deficit_meV=Eunit*(J0-1-dh),asymptotic_meV=Eunit*.75*zeta(3,1)/d**3,
            tri_flip_meV=Eunit*(dh+v),two_move_low_meV=Eunit*(dh+u),
            nn_second_meV=1.5*Eunit*dh,nn_error_meV=Eunit*(dh*.5-v),
            tri_asymptotic_meV=Eunit*22.5*(1-2**-6)*zeta(7,1)/d**7,
            tri_deficit_meV=Eunit*((3*J0-6+6/sqrt(3)-3/2)-(dh+v)),
            J_in_E0=J,neutral_in_E0=dh,kappa_in_E0=K))
    assert err_F<1e-9 and err_V<1e-10
    for col in ('neutral_min_meV','tri_flip_meV','nn_error_meV'):
        assert all(r[col]<s[col] for r,s in zip(rows,rows[1:]))
    assert all(r['tri_deficit_meV']>0 for r in rows)
    write('gates.csv',rows)
    result=dict(status='PASS',scope='Floating-point cross-checks, distinct from theorem certificates',
       sampled_d=len(rows),gate_is_total_spacing=True,base_meV=Eunit,a_nm=7.98,epsilon=3.9,t_reference_meV=hop,
       J_infinite=J0,hop_infinite=J0-1,max_K_discrepancy_E0=err_F,max_potential_discrepancy_E0=err_V,
       d10=next(j for j in rows if j['d_over_a']==10))
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
