"""Optional data for illustrating the one-dimensional secondary spectral calculation."""
from pathlib import Path
import csv, math, json
import numpy as np
from fiber import bridge,edges
out=Path(__file__).resolve().parent
A=np.zeros((7,7))
for i,j in edges:A[i,j]=A[j,i]=1
b=np.array([float(j in bridge) for j in range(7)])
u=(math.sqrt(17)-1)/2
v=-1-u
ks=math.acos((-4-v)/2)
grid=sorted([i*math.pi/2400 for i in range(2401)]+[ks])
err=0.
contact_residual=0.
with (out/'bands.csv').open('w',encoding='utf8',newline='') as f:
 w=csv.writer(f,lineterminator='\n')
 w.writerow(['k_over_pi','alpha','beta','zero','minus_one','cubic_low','cubic_mid','cubic_high','is_beta_crossing'])
 for k in grid:
  t=2*math.cos(k)
  roots=np.roots([1,-2*(1+t),2*(t-1),t])
  if np.max(abs(roots.imag))>1e-10:raise ValueError('Unexpected complex root')
  r=sorted(roots.real)
  H=A+t*np.outer(b,b)
  err=max(err,float(np.max(abs(np.linalg.eigvalsh(H)-sorted([u,v,0,-1,*r])))))
  if k==ks: contact_residual=float(min(abs(y-v) for y in r))
  w.writerow([k/math.pi,u,v,0,-1,*r,int(k==ks)])
if err>1e-9 or contact_residual>1e-9:raise ValueError('Spectral mismatch')
print(json.dumps(dict(status='PASS',sample_count=len(grid),k_over_pi=ks/math.pi,
                       max_energy_discrepancy=err,crossing_residual=contact_residual),indent=2))
