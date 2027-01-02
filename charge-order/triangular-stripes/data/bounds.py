"""Numerical test of the three Fourier inequalities, with the coefficients given in the supplement.

theta is the Gaussian sum of width t, M an edge midpoint and K a corner of the Brillouin zone.
  (1) theta >= theta(M) + a (P-1) + b D          (2) theta >= theta(K) + k P
  (3) theta >= theta(M) P^p + b' D  for t <= 3/4, with p = ceil(3/(5t))
This is a check on a mesh. The proof for all k and all t is in the supplement and in Lean.
"""
from math import ceil,exp,pi,sqrt
import numpy as np
from interactions import theta,P,D,M,K
g=np.linspace(0,2*pi,97);x,y=[z.ravel() for z in np.meshgrid(g,g,indexing='ij')]
h=np.linspace(-.05,.05,11);u,w=[z.ravel() for z in np.meshgrid(h,h,indexing='ij')]
for p in (M,K):x=np.r_[x,p[0]+u];y=np.r_[y,p[1]+w]        # finer near M and K, where the bounds are sharp
def Z(s,u):j=np.arange(-9,10);return np.exp(-(s-2*pi*j)**2/u).sum()
def slope(q):
    """Half the derivative of theta at M with respect to Re(z), z = exp(ix)+exp(-iy)+exp(i(y-x))."""
    F=[3.,-1.,3.];G=[0.,1.,-4.]           # power sums at z = -1 and their derivatives
    for n in range(20):
        F.append(-F[-1]+F[-2]+F[-3]);G.append(F[n+2]-G[n+2]-F[n+1]+G[n+1]+G[n])
    s=0
    for i in range(20):
        for j in range(20):
            if i+j and i+j<20:
                d=abs(i-j);s+=q**(i*i+i*j+j*j)*(G[i]*F[j]+F[i]*G[j]-G[d] if i*j else G[i+j])
    return s/2
worst=[9.,9.,9.];ts=np.r_[np.linspace(.03,.8,78),np.linspace(.85,6,60)]
for t in ts:
    q=exp(-t);v=theta(t,x,y);vm=theta(t,*M)[0];vk=theta(t,*K)[0];F=2*pi/(sqrt(3)*t);size=vm
    if t<=1.1:
        A,B=Z(pi,3*t)*Z(0,t),Z(0,3*t)*Z(pi,t);a,b=3*F*A/(4*t),F*(A/100-B)/(12*t);k=vk/600
    else:b=q**3/8;a=slope(q)-2*b;k=q*(1-8.1*q*q);size=q
    assert a>0 and b>0 and k>0
    worst[0]=min(worst[0],((v-vm-a*(P(x,y)-1)-b*D(x,y))/size).min())
    worst[1]=min(worst[1],((v-vk-k*P(x,y))/size).min())
    if t<=.75:
        p=ceil(3/(5*t)-1e-12);b=vm/1200*(exp(-4/t) if t<=.6 else 1)
        worst[2]=min(worst[2],((v-vm*P(x,y)**p-b*D(x,y))/np.maximum(v,vm)).min())
print('smallest relative differences (1), (2), (3): %.1e %.1e %.1e'%tuple(worst))
assert min(worst)>-1e-9
print('PASS: %d widths, %d wave vectors'%(len(ts),len(x)))
