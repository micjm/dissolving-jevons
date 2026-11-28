"""Numerical checks for Theorem A (Model A: price tied to adoption)."""
import math, itertools, random
import numpy as np
from scipy.integrate import quad, solve_ivp, cumulative_simpson
from scipy.optimize import brentq

LN2 = math.log(2)

def h(m, lam, sig):               # early-phase function
    return (1-lam)*math.log(m) - (1 - m**(-sig))/sig
def hw(w, lam, sig):              # same, in w = ln m
    return (1-lam)*w - (1-math.exp(-sig*w))/sig
def m_turn(lam, sig): return (1-lam)**(-1/sig)
def m_star(lam, sig):
    wt = -math.log(1-lam)/sig
    hi = wt+1
    while hw(hi,lam,sig) <= 0: hi *= 2
    return math.exp(brentq(lambda w: hw(w,lam,sig), wt, hi, xtol=1e-14, rtol=1e-14))
def m_one(lam, sig):
    wt = -math.log(1-lam)/sig
    f = lambda w: hw(w,lam,sig) - LN2*math.exp(-sig*(1-lam)*w)
    hi = wt+1
    while f(hi) <= 0: hi *= 2
    return math.exp(brentq(f, wt, hi, xtol=1e-14, rtol=1e-14))

def tau_grid(x0, sig, xmax=0.5, n=40001):
    """q*t as a function of x, by Simpson on w=ln xi."""
    w = np.linspace(math.log(x0), math.log(xmax), n)
    f = np.exp(-sig*(w-w[0]))/(1-np.exp(w))
    tau = np.concatenate([[0.0], cumulative_simpson(f, x=w)])
    return np.exp(w), tau

results = dict(n=0, crit_mismatch=0, bound_viol=0, thmA_viol=0, thmA_tested=0, empty_window=0,
               min_margin=float('inf'))
betas=[0.05,0.15,0.32,0.6,0.9]; ss=[0.1,0.25,0.5,1.0,1.5,3.0]; eus=[0.0,0.3,0.5,0.8,0.95]
x0s=[1e-9,1e-6,1e-4,1e-3,1e-2,0.1]
for beta,s,eu,x0 in itertools.product(betas,ss,eus,x0s):
    lam=beta*(1-eu); sig=beta*s
    x,tau=tau_grid(x0,sig)
    m=x/x0; w0=x0/(1-x0)
    wy=w0*np.exp(tau); y=wy/(1+wy)
    lnR=np.log(x/y)-lam*np.log(m)
    z=x*m**(-lam)
    G=(1-lam)*np.log(m)+np.log((1-x0)/(1-z))-tau
    hv=(1-lam)*np.log(m)-(1-m**(-sig))/sig
    lower=hv-m**(-sig*(1-lam))*np.log((1-z)/(1-x))
    results['n']+=1
    # C3: criterion sign agreement (ignore points within numerical noise of zero)
    mask=np.abs(lnR)>1e-9
    results['crit_mismatch']+=int(np.sum(np.sign(lnR[mask])!=np.sign(G[mask])))
    # C4: lower bound G >= h - correction
    results['bound_viol']+=int(np.sum(G<lower-1e-9))
    # C6: Theorem A on [x0*m1, 1/2]
    m1=m_one(lam,sig)
    if x0*m1<=0.5:
        sel=m>=m1
        results['thmA_tested']+=1
        results['thmA_viol']+=int(np.sum(lnR[sel]<=0))
        results['min_margin']=min(results['min_margin'],float(lnR[sel].min()))
    else:
        results['empty_window']+=1
print('grid runs:',results)

# quadrature cross-check of the Simpson grid on a few points
random.seed(1); worst=0
for _ in range(40):
    beta=random.choice(betas); s=random.choice(ss); x0=random.choice(x0s[:5]); sig=beta*s
    x,tau=tau_grid(x0,sig)
    i=random.randrange(1,len(x))
    val,err=quad(lambda w: math.exp(-sig*(w-math.log(x0)))/(1-math.exp(w)), math.log(x0), math.log(x[i]), epsabs=1e-13, epsrel=1e-13, limit=500)
    worst=max(worst,abs(val-tau[i]))
print('Simpson vs quad, worst abs diff in q*t:',worst)

# elementary inequality used in Part 3: -ln(1-x) <= 2 ln2 x on [0,1/2]
xs=np.linspace(0,0.5,100001); print('chord inequality violations:',int(np.sum(-np.log1p(-xs)>2*LN2*xs+1e-15)))
