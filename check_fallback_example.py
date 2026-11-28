"""A fall-back example outside the theorem's premises, confirmed with an independent time integrator."""
import math, numpy as np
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
def ode_run(beta,s,eu,x0,q=0.7,c=0.0005):
    lam=beta*(1-eu); sig=beta*s; X=math.log(x0/(1-x0)); Y=X; t=0.0; lx0=math.log(x0)
    fX=lambda X: q*math.exp(sig*(-math.log1p(math.exp(-X))-lx0))
    out=[]
    while X<0:
        dt=c/fX(X); k1=fX(X);k2=fX(X+dt/2*k1);k3=fX(X+dt/2*k2);k4=fX(X+dt*k3)
        X+=dt/6*(k1+2*k2+2*k3+k4); Y+=q*dt; t+=dt
        x=1/(1+math.exp(-X)); y=1/(1+math.exp(-Y)); out.append((x,math.log(x/y)-lam*math.log(x/x0)))
    return np.array(out),lam,sig
for beta,s,eu,x0 in ((0.32,0.10,0.5,1e-6),(0.15,0.25,0.0,1e-5),(0.05,0.5,0.0,1e-3)):
    o,lam,sig=ode_run(beta,s,eu,x0); x=o[:,0]; lnR=o[:,1]
    sg=np.sign(lnR); ch=np.where(sg[1:]!=sg[:-1])[0]
    ms=math.exp(w_star(lam,sig)); m1=math.exp(w_one(lam,sig))
    print('b=%.2f es=%.2f eu=%.1f x0=%g: m*=%.4g (x0*m*=%.3f), m1=%.4g (x0*m1=%.3g) | sign changes at x ='%(beta,s,eu,x0,ms,x0*ms,m1,x0*m1),[round(float(x[i+1]),4) for i in ch],'| max lnR between = %.2e'%(lnR[ch[0]+1:ch[-1]].max() if len(ch)>1 else float('nan')))
