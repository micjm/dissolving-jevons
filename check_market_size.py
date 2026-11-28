"""How large the market must be, relative to the initial adopter base, for Jevons to hold from the crossover through 50%."""
import math, numpy as np
from scipy.integrate import cumulative_simpson
from scipy.optimize import brentq
LN2=math.log(2)
def hw(w,lam,sig): return (1-lam)*w-(-math.expm1(-sig*w))/sig
def w_star(lam,sig):
    wt=-math.log(1-lam)/sig; hi=wt+1
    while hw(hi,lam,sig)<=0: hi*=2
    return brentq(lambda w:hw(w,lam,sig),wt,hi,xtol=1e-14)
def w_one(lam,sig):
    wt=-math.log(1-lam)/sig; f=lambda w:hw(w,lam,sig)-LN2*math.exp(-sig*(1-lam)*w); hi=wt+1
    while f(hi)<=0: hi*=2
    return brentq(f,wt,hi,xtol=1e-14)
def ok(x0,lam,sig,n=40001):
    """True if lnR crosses zero once and stays positive through x=1/2."""
    w=np.linspace(math.log(x0),math.log(0.5),n); x=np.exp(w); m=x/x0
    f=np.exp(-sig*(w-w[0]))/(1-x); tau=np.concatenate([[0.0],cumulative_simpson(f,x=w)])
    wy=x0/(1-x0)*np.exp(tau); y=wy/(1+wy); lnR=np.log(x/y)-lam*np.log(m)
    pos=np.where(lnR[5:]>0)[0]
    if len(pos)==0: return False
    return bool(np.all(lnR[5+pos[0]:]>0))
print('  b    es   eu |    m*   doublings | proven sufficient market multiple 2*m1 | smallest multiple that works in simulation | 2*m*')
for beta,s,eu in ((0.32,1.0,0.0),(0.32,0.5,0.5),(0.32,0.5,0.0),(0.32,0.25,0.0),(0.32,0.5,0.8),(0.32,1.0,0.8),(0.15,1.0,0.0),(0.15,0.5,0.5)):
    lam=beta*(1-eu);sig=beta*s; ms=math.exp(w_star(lam,sig)); m1=math.exp(w_one(lam,sig))
    lo,hi=math.log(1/(2*m1))-1e-9, math.log(0.49)       # ok at lo (theorem), search largest ok x0
    assert ok(math.exp(lo),lam,sig)
    # scan from large x0 downward to find the largest x0 below which ok holds throughout
    grid=np.linspace(hi,lo,400); flags=[ok(math.exp(g),lam,sig) for g in grid]
    last_bad=max([i for i,f in enumerate(flags) if not f],default=-1)
    x0c=math.exp(grid[min(last_bad+1,len(grid)-1)])
    print(' %.2f %.2f %.1f | %9.4g  %5.1f | %10.4g | %10.4g | %10.4g'%(beta,s,eu,ms,math.log2(ms),2*m1,1/x0c,2*ms))
