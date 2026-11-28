"""Further checks for Theorem A: identities, the shape of h, and an independent time integration of the ODEs."""
import math, random
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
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

# C2: time identity  q t = (1-m^-sig)/sig + J(x), both sides by quadrature in w = ln xi
random.seed(2); worst=0
for _ in range(200):
    beta=random.choice([0.05,0.15,0.32,0.6,0.9]); s=random.choice([0.1,0.25,0.5,1,1.5,3]); x0=10**random.uniform(-9,-1); sig=beta*s
    lx0=math.log(x0); lx=random.uniform(lx0,math.log(0.5))
    pts=np.linspace(lx0,lx,12)
    full=sum(quad(lambda w: math.exp(-sig*(w-lx0))/(1-math.exp(w)),a,b,epsabs=1e-14,epsrel=1e-13)[0] for a,b in zip(pts[:-1],pts[1:]))
    J=sum(quad(lambda w: math.exp(-sig*(w-lx0))*math.exp(w)/(1-math.exp(w)),a,b,epsabs=1e-14,epsrel=1e-13)[0] for a,b in zip(pts[:-1],pts[1:]))
    rhs=(-math.expm1(-sig*(lx-lx0)))/sig+J
    worst=max(worst,abs(full-rhs)/max(1,abs(full)))
print('C2 time identity, worst relative diff:',worst)

# C5: shape of h in w = ln m
worst=0; n=0
for lam in (0.02,0.16,0.32,0.6,0.9,0.99):
    for sig in (0.0125,0.08,0.32,1.0,2.7):
        wt=w_turn(lam,sig); ws=w_star(lam,sig); v=sig*ws; n+=1
        assert ws>wt>0 and hw(wt,lam,sig)<0
        assert abs((-math.expm1(-v))-(1-lam)*v)<1e-9*max(1,v)
        assert all(hw(w,lam,sig)<0 for w in np.linspace(ws*1e-6,ws*0.999,200))
        assert all(hw(w,lam,sig)>0 for w in np.linspace(ws*1.001,ws*8,200))
        for w in (wt*0.3,wt,ws,ws*3):   # derivative dh/dw = 1-lam-exp(-sig w)
            d=(hw(w*(1+1e-6),lam,sig)-hw(w*(1-1e-6),lam,sig))/(2e-6*w)
            worst=max(worst,abs(d-(1-lam-math.exp(-sig*w))))
print('C5 shape of h: %d parameter pairs OK; derivative formula worst diff %.2e'%(n,worst))

# C1/C6 independent check: integrate the ODEs in time (log-odds variables), no use of the x-clock formulas
def ode_run(beta,s,eu,x0,q=0.7,c=0.002):
    """Own RK4 in time on log-odds (X for learning world, Y for frozen world); step sized so X moves ~c per step."""
    lam=beta*(1-eu); sig=beta*s; X=math.log(x0/(1-x0)); Y=X; t=0.0
    lx0=math.log(x0)
    def fX(X):
        lx=-math.log1p(math.exp(-X)); return q*math.exp(sig*(lx-lx0))
    T=[t];XS=[X];YS=[Y]
    while X<0:
        dt=c/fX(X)
        k1=fX(X);k2=fX(X+dt/2*k1);k3=fX(X+dt/2*k2);k4=fX(X+dt*k3)
        X+=dt/6*(k1+2*k2+2*k3+k4); Y+=q*dt; t+=dt
        T.append(t);XS.append(X);YS.append(Y)
    t=np.array(T);X=np.array(XS);Y=np.array(YS)
    x=1/(1+np.exp(-X)); y=1/(1+np.exp(-Y)); m=x/x0
    lnR=np.log(x/y)-lam*np.log(m)
    return t,x,y,m,lnR,lam,sig,q
random.seed(3); viol=0; tested=0; lin=0; wc=[]
for _ in range(300):
    beta=random.choice([0.05,0.15,0.32,0.6,0.9]); s=random.choice([0.25,0.5,1,1.5,3]); eu=random.choice([0,0.3,0.5,0.8,0.95]); x0=10**random.uniform(-9,-1.5)
    t,x,y,m,lnR,lam,sig,q=ode_run(beta,s,eu,x0)
    lin=max(lin,float(np.max(np.abs(np.log(y/(1-y))-math.log(x0/(1-x0))-q*t))))   # C1: frozen log-odds linear in t
    w1=w_one(lam,sig)
    if math.log(x0)+w1<=math.log(0.5):
        tested+=1; sel=np.log(m)>=w1; viol+=int(np.sum(lnR[sel]<=0))
print('independent ODE runs: %d with a non-empty window, Theorem A violations: %d; frozen log-odds linearity error %.1e'%(tested,viol,lin))
