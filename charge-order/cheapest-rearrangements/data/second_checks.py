"""Exact rational comparisons for the second defect level. Run after gaussian_checks.py."""
from gaussian_checks import Q,show,lin,high,low,add
def check():
    if not __debug__: raise RuntimeError("Do not disable assertions")
    # Lower comparison for 4 kappa - D_triangle. Sign changes once.
    bottom=lin({0:-3,1:6,3:-6,4:3},low)
    top=lin({1:1,3:-8,4:10,7:-18,9:-22,12:-67,21:-200},high)
    show('low',bottom,'-0.068684','-0.068683')
    show('high',top,'0.112895','0.112896')
    show('4*kappa-D_triangle lower function',add(bottom,top),'0.044212','0.044213')
    x=Q(11,20)
    assert 1-6*x**4-9*x**9>0
    assert 3*Q(54,100)**2+Q(54,100)-1>0
    assert -16+30*Q(1,2)<0 and -16+30*x-108*Q(1,2)**4<0
    v=Q(1,2)
    assert 1-8*v**2+10*v**3-18*v**6-22*v**8-67*v**11-200*v**20<0
    # Squared-distance moments, and leading image-power coefficient.
    sr={1:-6,3:6,4:-3}
    assert sum(sr.values())==-3
    assert [sum(c*r**j for r,c in sr.items()) for j in [1,2,3]]==[0,0,-36]
    assert 36*Q(5,8)==Q(45,2)
    print("Second-level signs and first three moments verified.")
if __name__=='__main__':check()
