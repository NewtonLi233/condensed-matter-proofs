"""Fourier sums of the repulsion on the triangular lattice, from its Gaussian mixture.

V(r) = integral of W(t) exp(-t |r|^2) dt, and v(k) is the sum of V(r) exp(i k.r)
over all sites r except r = 0. Lengths are in lattice constants.
"""
import numpy as np
from math import gamma, pi, sqrt
R=6
I,J=[a.ravel() for a in np.meshgrid(np.arange(-R,R+1),np.arange(-R,R+1),indexing='ij')]
Q=I*I+I*J+J*J
def theta(t,x,y):
    """Sum of exp(-t|r|^2) cos(ix+jy) over all sites. Direct sum for t >= 1.1, Poisson sum below."""
    x=np.atleast_1d(x).astype(float);y=np.atleast_1d(y).astype(float)
    if t>=1.1:return np.cos(np.outer(x,I)+np.outer(y,J))@np.exp(-t*Q)
    a=x[:,None]-2*pi*I;b=y[:,None]-2*pi*J
    return 2*pi/(sqrt(3)*t)*np.exp(-(a*a-a*b+b*b)/(3*t)).sum(1)
def nodes(n=560):
    """Trapezoid rule in log t. It converges very fast, because the integrands vanish at both ends."""
    u=np.linspace(-40,5.2,n);return np.exp(u),np.exp(u)*(u[1]-u[0])
def power(alpha):
    return lambda t:t**(alpha/2-1)/gamma(alpha/2)
def gates(d,xi):
    """Point charges between two metal plates, distances xi*d and (1-xi)*d to the plates."""
    n=np.arange(1,400)
    return lambda t:2/(d*t)*(np.sin(pi*n*xi)**2*np.exp(-(pi*n/(2*d))**2/t)).sum() if t<400 else 1/sqrt(pi*t)
def table(x,y):
    """The Gaussian sums without the site r = 0, for all nodes. One table serves every repulsion."""
    return np.array([theta(t,x,y)-1 for t in nodes()[0]])
def fourier(W,x,y,tab=None):
    """v(k) at the points (x,y) = (k.e, k.f), between -pi and 2 pi."""
    t,w=nodes()
    return (w*np.array([W(s) for s in t]))@(table(x,y) if tab is None else tab)
def P(x,y):return np.abs(1+np.exp(1j*x)+np.exp(1j*y))**2
def D(x,y):return 3-np.cos(2*x)-np.cos(2*y)-np.cos(2*(x-y))
M=(pi,0.);K=(4*pi/3,2*pi/3)
if __name__=='__main__':
    # Test against a direct sum in real space for r^-6, where it converges fast.
    g=np.arange(-60,61);a,b=[z.ravel() for z in np.meshgrid(g,g,indexing='ij')];q=(a*a+a*b+b*b).astype(float);m=q>0
    pts=np.array([(0,0),M,K,(1.,.3)]);direct=[(q[m]**-3*np.cos(a[m]*x+b[m]*y)).sum() for x,y in pts]
    err=np.abs(fourier(power(6),*pts.T)-direct).max();print('largest difference for r^-6: %.1e'%err);assert err<1e-6
