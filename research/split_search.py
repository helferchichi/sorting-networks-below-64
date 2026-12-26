"""Experimental: remembering the next split. No floating test is used in the proof."""
import numpy as np
from scipy.special import entr
from scipy.optimize import minimize
import sys
LOG2=np.log(2.)
def dataset(p,t):
    d=p*t
    z = np.array([p,p-d,p+d])
    x = z*(1-z)
    hh = entr(z)-(1-z)*np.log1p(-z,where=z!=1,out=np.zeros_like(z))
    q = hh[0]-LOG2*d
    b = entr(z[1])+entr(2*d)-(1-z[2])*np.log1p(-z[2],where=z[2]!=1,out=np.zeros_like(p))
    return p,d,z,x,hh,q,b
def mesh(n):
    p,t=np.meshgrid(np.r_[np.linspace(.001,.5,n+1),np.geomspace(1.e-24,.04,n//2)],
                    np.linspace(0.,1.,n*2+1))
    return dataset(p.ravel(),t.ravel())
def values(par,tab,kind=0):
    p,d,z,x,hh,q,b=tab
    lam,a,alpha,ah,bh,ch=par[:6]
    kappa=par[6] if len(par)>6 else 1.
    A=x**alpha-a*x
    Y=ah*hh-bh*x+ch*x**2
    if kind==1:
        r=d/(p+d); l=d/(1-p+d)
    elif kind==2:
        r=np.log1p(d/p); l=np.log1p(d/(1-p))
    else:
        r=d/(p+.5*d); l=d/(1-p+.5*d)
    u=kappa*x[1]
    v=kappa*x[2]
    if kind==3: l=r=d/(.5+.5*d)*.5
    if kind==4: l=r=2*d/(1+2*d)*.5
    if kind==5: l=np.zeros_like(d)
    if kind==6:
        r=d/(p+.5*d)+d/(p+1.5*d)
        l=d/(1-p+.5*d)+d/(1-p+1.5*d)
    ra = (A[1]+A[2])/(2*A[0])
    k = 2*(Y[0]+q+lam*np.minimum(d,kappa*x[0]))
    j = Y[1]+Y[2]+b
    def ratio(e,t):
        return (j+lam*e-t)/(k-t)
    t=u*l
    R=[j/k,ratio(u+np.minimum(v,t/np.maximum(r,1e-50)),t),ratio(u+v,np.maximum(r*v,t))]
    if kind in [3,4]:
        R=[j/k,ratio(2*p,2*p*l)]
    if kind in [0,1,2,5,6]: R=[j/k,ratio(u+v,l*u+r*v),ratio(u,l*u),ratio(v,r*v)]
    return np.sqrt(ra*np.maximum.reduce(R))

def optimize(p0,inds,kind,n=92,loops=25):
    p0=np.array(p0,dtype=float)
    grid=mesh(n)
    active=set()
    def unpack(w):
        p=p0.copy()
        p[inds]=w[1:]
        return p
    def dom(w):
        par=unpack(w)
        lam,a,alpha,ah,bh,ch=par[:6]
        kappa=par[6] if len(par)>6 else 1.
        return np.array([lam,.05-lam,a,.49-a,ah-.04,.65-ah,alpha-.68,.8-alpha,
            2*ah-bh-.2,.5-ch,ch,2*ah-bh-ch,kappa-.5,.95-kappa])
    w=np.r_[values(p0,grid,kind).max()*1e3,p0[inds]]
    for step in range(loops):
        p=unpack(w)
        res=values(p,grid,kind)
        iv=res.reshape(2*n+1,-1).argmax(axis=0)*len(res.reshape(2*n+1,-1)[0])+np.arange(len(res.reshape(2*n+1,-1)[0]))
        if step and res.max()*1e3<=w[0]+2e-7: break
        active.update(iv[res[iv].argsort()[-20:]])
        active.update(np.argsort(res)[-12:])
        sub=tuple(x[...,list(active)] for x in grid)
        def cons(w):
            return np.r_[w[0]-1e3*values(unpack(w),sub,kind),dom(w)]
        result=minimize(lambda w:w[0],w,method='SLSQP',constraints=dict(type='ineq',fun=cons),
                      options=dict(maxiter=200,ftol=1e-10))
        w=result.x
    p=unpack(w)
    res=values(p,grid,kind)
    i=res.argmax()
    print(kind,inds,'worst %.10f at %.6g %.6g'%(res[i],grid[0][i],grid[1][i]/grid[0][i]),p,dom(w).min(),flush=True)
    return p
def table(v,kind=0):
    for p in [.5,.45,.4,.35,.3,.25,.2,.15,.1,.08,.06,.04,.02,.01,.005,.002,.001,.0001,1e-6,1e-9,1e-12,1e-15,1e-18,1e-24,1e-50,1e-100]:
        t=np.arange(0,10001)/1.e4
        g=dataset(p+0*t,t)
        r=values(v,g,kind)
        i=r.argmax()
        print('%10.4g %.6f %.10f'%(p,t[i],r[i]))
base=[.019,.375,7/9,.26,.19,.08,.7]
if __name__=='__main__':
    for kind in [0,1,2]:
        for inds in [[0,3,4,5],[0,1,3,4,5],[0,1,3,4,5,6],[0,1,2,3,4,5,6]]:
            v=optimize(base,inds,kind,150)
