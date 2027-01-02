"""Patterns in which a site may hold up to three charges, on all cells with up to 9 sites.

The repulsion is a Gaussian exp(-t r^2) with its own on-site value 1, for several t,
or a Gaussian charge between two gates. The script also varies the on-site value alone
at filling 2/3 with at most two charges per site. It does not use the proof.
"""
import itertools,time
import numpy as np
from interactions import theta,nodes,gates,K
from enumerate_cells import cells,FILLINGS
def smeared(d,xi,h):
    """Fourier sum with the on-site term. The width t becomes t/(1+h t), with weight 1/(1+h t)."""
    W=gates(d,xi);t,w=nodes()
    return lambda x,y:sum(a*W(s)/(1+h*s)*theta(s/(1+h*s),x,y) for s,a in zip(t,w))
CASES=[('Gaussian t=%g'%t,lambda x,y,t=t:theta(t,x,y)) for t in (.15,.3,.5,.8,1.5,3)]+\
      [('gates d=%g xi=%g h=%g'%c,smeared(*c)) for c in ((1,.5,.1),(3,.3,.2),(10,.5,.5))]
def patterns(N,total,cap):
    n=np.array(list(itertools.product(range(cap+1),repeat=N)),dtype=np.int8)
    return n[n.sum(1)==total]
def spectra(name,den,num,cap):
    for N in range(den,10,den):
        n=patterns(N,N*num//den,cap).astype(float)
        for a,b,s in cells(N):
            i,j=np.arange(N)%a,np.arange(N)//a;p,q=np.meshgrid(np.arange(a),np.arange(b),indexing='ij')
            x=2*np.pi*p.ravel()/a;y=(2*np.pi*q.ravel()-s*x)/b%(2*np.pi)
            # The term k = 0 is the same for all patterns of one filling. Leave it out, it would hide small differences.
            w=np.abs(n@np.exp(-1j*(np.outer(i,x)+np.outer(j,y))))**2/N**2;w[w<1e-28]=0
            yield N,(a,b,s),n,w[:,1:],x[1:],y[1:]
def main():
    t0=time.time();tested=0
    for name,den,num,_,count in FILLINGS:
        data=list(spectra(name,den,num,3))
        for label,f in CASES:
            E=[(c,n,.5*w@f(x,y)) for N,c,n,w,x,y in data];best=min(e.min() for *_,e in E);tol=1e-7*abs(best)
            square=(2,2,0) if den!=3 else (3,3,0)
            low=[(c,n[e<best+tol]) for c,n,e in E]
            assert all(m.max(initial=0)<=1 for _,m in low) and sum(len(m) for c,m in low if c==square)==count,(name,label)
            tested+=sum(len(e) for *_,e in E)
    print('PASS: %d cases, up to three charges per site, %d energies'%(len(CASES)*len(FILLINGS),tested))
    data=list(spectra('2/3',3,2,2))
    for label,f in CASES:
        vk=f(*map(np.atleast_1d,K))[0];assert vk>0
        for shift,count in ((-.5*vk,3),(0,3),(-vk,6),(-1.5*vk,3)):       # change of the on-site value
            E=[(c,n,.5*w@(f(x,y)+shift)) for N,c,n,w,x,y in data];best=min(e.min() for *_,e in E);tol=1e-9*max(vk,1e-6)
            low=[n[e<best+tol] for c,n,e in E if c==(3,3,0)][0]
            assert len(low)==count and {int(m.max()) for m in low}==({1} if shift>-vk else {2} if shift<-vk else {1,2}),(label,shift,len(low))
    print('PASS: one transition at filling 2/3, with 3, 6 and 3 patterns, %.0f s'%(time.time()-t0))
if __name__=='__main__':main()
