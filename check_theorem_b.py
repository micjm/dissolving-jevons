"""Theorem B (learning on cumulative usage, with saturation): checks the three inequalities and the conclusion."""
import math
def deriv(st,b,eu,s,q,Q0):
    x,y,Q,A=st
    L=b*math.log(Q/Q0)
    return (q*x*(1-x)*math.exp(s*L), q*y*(1-y), x*math.exp(eu*L), q*(math.exp(s*L)-1))
def rk4(st,dt,*args):
    k1=deriv(st,*args)
    k2=deriv(tuple(v+dt/2*k for v,k in zip(st,k1)),*args)
    k3=deriv(tuple(v+dt/2*k for v,k in zip(st,k2)),*args)
    k4=deriv(tuple(v+dt*k for v,k in zip(st,k3)),*args)
    return tuple(v+dt/6*(a+2*b_+2*c+d) for v,a,b_,c,d in zip(st,k1,k2,k3,k4))
def Lstar(b,eu,s,c0):
    a=1-eu; k=b/(1-eu*b)
    Phi=lambda L:(1/k)*(L-(1-math.exp(-s*L))/s)-a*L
    lo=max(0.0,-math.log(1-a*k)/s); hi=lo+1
    while Phi(hi)<c0: hi*=2
    for _ in range(200):
        mid=(lo+hi)/2
        if Phi(mid)<c0: lo=mid
        else: hi=mid
    return hi
def run(b,eu,s,x0,q=0.5,f=1.0,dt=0.002):
    a=1-eu; c=1-eu*b; k=b/c
    Q0=x0/(q*f); st=(x0,x0,Q0,0.0)
    Ls=Lstar(b,eu,s,math.log(2))
    mx=dict(rho=-9,A=-9,ident=0); bad=0; n=0
    while st[0]<0.5:
        x,y,Q,A=st; L=b*math.log(Q/Q0)
        rho=x*math.exp(eu*L)/Q
        mx['rho']=max(mx['rho'],rho/(q*math.exp(s*L)/c)-1)
        Alow=(1/k)*(L-(1-math.exp(-s*L))/s)
        mx['A']=max(mx['A'],Alow-A)
        R=(x/y)*math.exp(-a*L); w=x/(1-x)
        mx['ident']=max(mx['ident'],abs(R/((math.exp(A)+w)*math.exp(-a*L)/(1+w))-1))
        if L>=Ls and R<1: bad+=1
        st=rk4(st,dt*math.exp(-s*L)/(1+rho),b,eu,s,q,Q0); n+=1
    return mx,bad
print('worst violations (positive = inequality broken)')
tot=0
for b in (0.15,0.32,0.5):
  for eu,s in ((0.5,0.5),(0.0,0.5),(0.5,0.25),(0.0,1.0),(0.0,1.5),(0.5,1.0),(0.9,0.1)):
    for f in (1.0,0.5,1/(1-eu*b)):
      for x0 in (1e-9,1e-4):
        mx,bad=run(b,eu,s,x0,f=f); tot+=1
        flag='' if (mx['rho']<1e-9 and mx['A']<1e-9 and mx['ident']<1e-5 and bad==0) else '  <-- CHECK'
        if flag: print(b,eu,s,f,x0,mx,bad,flag)
print('runs:',tot,'done')
