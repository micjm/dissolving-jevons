"""Checks for the single-crossing part of Theorem A."""
import math, itertools
import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.optimize import brentq
LN2=math.log(2)
def hw(w,lam,sig): return (1-lam)*w-(-math.expm1(-sig*w))/sig
def w_one(lam,sig):
    wt=-math.log(1-lam)/sig; f=lambda w:hw(w,lam,sig)-LN2*math.exp(-sig*(1-lam)*w); hi=wt+1
    while f(hi)<=0: hi*=2
    return brentq(f,wt,hi,xtol=1e-14,rtol=1e-14)
def path(x0,lam,sig,n=60001):
    w=np.linspace(math.log(x0),math.log(0.5),n); x=np.exp(w); m=x/x0
    f=np.exp(-sig*(w-w[0]))/(1-x); tau=np.concatenate([[0.0],cumulative_simpson(f,x=w)])
    wy=x0/(1-x0)*np.exp(tau); y=wy/(1+wy)
    lnR=np.log(x/y)-lam*np.log(m)
    return w,x,y,m,tau,lnR
stats=dict(runs=0,cond=0,cond_nonempty=0,cond_multi=0,all_multi=0,D_not_incr=0,D_neg_after_zero=0,deriv_identity=0.0,first_cross_below_mD=0)
for beta,s,eu,x0 in itertools.product([0.05,0.15,0.32,0.6,0.9],[0.1,0.25,0.5,1,1.5,3],[0,0.3,0.5,0.8,0.95],[1e-9,1e-7,1e-6,1e-5,1e-4,1e-3,1e-2,0.1]):
    lam=beta*(1-eu);sig=beta*s
    w,x,y,m,tau,lnR=path(x0,lam,sig)
    z=x0*m**(1-lam)
    D=(1-lam)*(1-x)*m**sig-(1-z)
    stats['runs']+=1
    # identity: d lnR / d(q t) = D + (y - z), compared with finite differences of lnR.
    # checked in the clock w = ln x, where d(q t)/dw = 1/((1-x) m^sig)
    num=np.gradient(lnR,w,edge_order=2); ana=(D+(y-z))/((1-x)*m**sig)
    sel=slice(20,-20)
    stats['deriv_identity']=max(stats['deriv_identity'],float(np.max(np.abs(num[sel]-ana[sel]))))
    # D strictly increasing while x <= sig/(1+sig)
    inc=x<=sig/(1+sig)
    if np.sum(inc)>2: stats['D_not_incr']+=int(np.sum(np.diff(D[inc])<=0))
    # crossings of lnR (ignore the starting point)
    sgn=np.sign(lnR[5:]); sgn=sgn[sgn!=0]; ncross=int(np.sum(sgn[1:]!=sgn[:-1]))
    stats['all_multi']+=int(ncross>1)
    cond=(sig>=1) or (x0<=sig/(1+sig)*((1-lam)/2)**(1/sig))
    if cond:
        stats['cond']+=1
        # under the condition D must stay positive after its first zero
        pos=np.where(D>0)[0]
        if len(pos): stats['D_neg_after_zero']+=int(np.any(D[pos[0]:]<=0))
        stats['cond_multi']+=int(ncross>1)
        if ncross>=1:
            i=5+int(np.where(lnR[5:]>0)[0][0])
            stats['first_cross_below_mD']+=int(D[i]<0)
        if math.log(x0)+w_one(lam,sig)<=math.log(0.5):
            stats['cond_nonempty']+=1
            assert ncross==1, (beta,s,eu,x0,ncross)
print(stats)
