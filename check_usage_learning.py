"""Learning on cumulative usage: (1) exact reduction to Model A without saturation; (2) launch length with saturation."""
import math, itertools
import numpy as np
from scipy.optimize import brentq
def hw(w,lam,sig): return (1-lam)*w-(-math.expm1(-sig*w))/sig
def w_star(lam,sig):
    wt=-math.log(1-lam)/sig; hi=wt+1
    while hw(hi,lam,sig)<=0: hi*=2
    return brentq(lambda w:hw(w,lam,sig),wt,hi,xtol=1e-14)
def run(b,eu,s,x0,start=1.0,q=0.5,n=100000,saturation=True,xmax=0.5):
    a=1-eu; Q0=start*x0*(1-b*eu+b*s)/q
    def d(lx,Q):
        x=math.exp(lx); L=b*math.log(Q/Q0); sat=(1-x) if saturation else 1.0
        return x*math.exp((eu-s)*L)/(q*sat), 1/(sat*math.exp(s*L))
    lx=math.log(x0); h=(math.log(xmax)-lx)/n; Q=Q0; tau=0.0; rows=[]
    for i in range(n):
        k1=d(lx,Q);k2=d(lx+h/2,Q+h/2*k1[0]);k3=d(lx+h/2,Q+h/2*k2[0]);k4=d(lx+h,Q+h*k3[0])
        Q+=h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); tau+=h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); lx+=h
        rows.append((lx,b*math.log(Q/Q0),tau))
    return np.array(rows)
# (1) without saturation, on the natural start: L = beta*ln(m) and ln R = h(m), exactly
worstL=0; worstR=0; n=0
for b,eu,s in itertools.product([0.1,0.15,0.32,0.45],[0,0.3,0.5,0.8],[0.25,0.5,1.0,1.5]):
    beta=b/(1-b*eu+b*s); lam=beta*(1-eu); sig=beta*s; x0=1e-8
    r=run(b,eu,s,x0,saturation=False,xmax=1e-2,n=40000); w=r[:,0]-math.log(x0); L=r[:,1]; tau=r[:,2]
    worstL=max(worstL,float(np.max(np.abs(L-beta*w))))
    lnR=w-tau-(1-eu)*L                       # frozen world: ln(y/x0) = q t
    hv=np.array([hw(v,lam,sig) for v in w])
    worstR=max(worstR,float(np.max(np.abs(lnR-hv)))); n+=1
print('(1) no saturation, natural start: %d parameter sets, worst |L - beta ln m| = %.1e, worst |ln R - h(m)| = %.1e'%(n,worstL,worstR))
# (2) with saturation: crossover multiple vs formula, fall-back before 50%
print('(2) with saturation: crossover multiple / formula m*, by start (natural, 3x experience, 1/3 experience) and x0')
fb=0; tot=0
for b in (0.15,0.32):
  for eu,s in ((0.0,1.0),(0.5,0.5),(0.0,0.5),(0.8,0.5),(0.5,1.0),(0.8,1.0),(0.3,0.25)):
    beta=b/(1-b*eu+b*s); lam=beta*(1-eu); sig=beta*s; ms=math.exp(w_star(lam,sig)); out=[]
    for x0,start in ((1e-9,1.0),(1e-6,1.0),(1e-9,3.0),(1e-9,1/3)):
        r=run(b,eu,s,x0,start); lx=r[:,0]; L=r[:,1]; tau=r[:,2]
        x=np.exp(lx); wy=x0/(1-x0)*np.exp(tau); y=wy/(1+wy); lnR=np.log(x/y)-(1-eu)*L
        i0=int(np.argmin(lnR)); pos=np.where(lnR[i0:]>0)[0]; tot+=1
        if len(pos)==0: out.append('none'); continue
        i=i0+pos[0]; fb+=int(np.any(lnR[i:]<=0)); out.append('%.4f'%(x[i]/x0/ms))
    print('   b=%.2f eu=%.1f es=%.2f beta=%.3f m*=%.4g doublings=%.1f |'%(b,eu,s,beta,ms,math.log2(ms)),'  '.join(out))
print('   runs: %d, fall-backs before 50%%: %d'%(tot,fb))
