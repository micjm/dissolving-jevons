"""Sharpness of the launch length, bounds on the saturation correction, and threshold tables."""
import math, itertools
import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.optimize import brentq
import importlib.util, sys
spec=importlib.util.spec_from_file_location('p2','/home/claude/jevons/check_theorem_a_part2.py')
LN2=math.log(2)
def hw(w,lam,sig): return (1-lam)*w-(-math.expm1(-sig*w))/sig
def w_turn(lam,sig): return -math.log(1-lam)/sig
def w_star(lam,sig):
    wt=w_turn(lam,sig); hi=wt+1
    while hw(hi,lam,sig)<=0: hi*=2
    return brentq(lambda w:hw(w,lam,sig),wt,hi,xtol=1e-14,rtol=1e-14)
def w_one(lam,sig):
    wt=w_turn(lam,sig); f=lambda w:hw(w,lam,sig)-LN2*math.exp(-sig*(1-lam)*w); hi=wt+1
    while f(hi)<=0: hi*=2
    return brentq(f,wt,hi,xtol=1e-14,rtol=1e-14)
def path(x0,lam,sig,n=200001):
    w=np.linspace(math.log(x0),math.log(0.5),n); x=np.exp(w); m=x/x0
    f=np.exp(-sig*(w-w[0]))/(1-x); tau=np.concatenate([[0.0],cumulative_simpson(f,x=w)])
    wy=x0/(1-x0)*np.exp(tau); y=wy/(1+wy)
    lnR=np.log(x/y)-lam*np.log(m)
    z=x*m**(-lam)
    hv=(1-lam)*np.log(m)-(-np.expm1(-sig*np.log(m)))/sig
    G=hv+np.log((1-x0)/(1-z))-(tau-(-np.expm1(-sig*np.log(m)))/sig)
    C=G-hv
    lo=-m**(-sig*(1-lam))*np.log((1-z)/(1-x)); up=np.log((1-x0)/(1-z))
    return m,lnR,G,hv,C,lo,up
# (b) two-sided bound on the saturation correction C
bad=0;n=0
for beta,s,eu,x0 in itertools.product([0.05,0.15,0.32,0.6,0.9],[0.1,0.25,0.5,1,1.5,3],[0,0.3,0.5,0.8,0.95],[1e-9,1e-6,1e-4,1e-3,1e-2,0.1]):
    lam=beta*(1-eu);sig=beta*s
    m,lnR,G,hv,C,lo,up=path(x0,lam,sig,20001); n+=1
    bad+=int(np.sum(C<lo-1e-9))+int(np.sum(C>up+1e-9))
print('(b) two-sided bound on C: %d runs, violations %d'%(n,bad))
# (d) sharpness and single crossing
print('(d) crossover multiple relative to m*, and whether spending ever falls back before 50%:')
print('    b     es   eu  |   m*    | universal m1 | x0=1e-2  1e-3  1e-4  1e-6  1e-9 | fall-back')
for beta,s,eu in ((0.32,1.0,0.0),(0.32,0.5,0.5),(0.32,0.5,0.0),(0.32,0.25,0.0),(0.32,0.5,0.8),(0.15,1.0,0.0),(0.15,0.5,0.0),(0.6,1.5,0.3)):
    lam=beta*(1-eu);sig=beta*s; ms=math.exp(w_star(lam,sig)); m1=math.exp(w_one(lam,sig)); row=[]; fb=False
    for x0 in (1e-2,1e-3,1e-4,1e-6,1e-9):
        m,lnR,G,hv,C,lo,up=path(x0,lam,sig)
        i0=int(np.argmin(lnR)); idx=np.where(lnR[i0:]>0)[0]
        if len(idx)==0: row.append('  none'); continue
        i=i0+idx[0]; fb|=bool(np.any(lnR[i:]<=0))
        mc=m[i-1]+(m[i]-m[i-1])*(-lnR[i-1])/(lnR[i]-lnR[i-1])
        row.append('%.4f'%(mc/ms))
    print('   %.2f %.2f %.1f | %8.4g | %8.4g | %s | %s'%(beta,s,eu,ms,m1,'  '.join(row),fb))
