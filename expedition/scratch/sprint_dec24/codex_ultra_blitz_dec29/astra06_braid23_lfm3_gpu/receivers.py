"""Readout controls. Model hidden states have shape (batch,time,2048)."""
import torch
import math

def fit(z,t):
    a=z.reshape(-1,1024,2).transpose(0,1).double()
    b=t.reshape(-1,1024,2).transpose(0,1).double()
    s=a.mT@a
    c=b.mT@a
    reg=.01*s.diagonal(dim1=1,dim2=2).mean(1)[:,None,None]*torch.eye(2,device=z.device,dtype=torch.double)
    blind=torch.linalg.solve(s+reg,(c+reg).mT).mT.float()
    ema=torch.tensor([.02,.98],device=z.device).repeat(2048,1)
    # Unit quaternion in the 1,i plane. Each lane stores the physical
    # parameters and both components, normalized again in double.
    u=torch.tensor([.95,1.,.01,.10,math.cos(.04),math.sin(.04),1.,.25],device=z.device).repeat(512,1)
    return dict(blind_pair=blind,ema_ctrl=ema,u7_observer=u)

def observer(x,coeff,reverse,scan):
    rho,q,r0,cap,c,s,base,inv=coeff.double().unbind(-1)
    u=torch.complex(c,s)
    u=(u/u.abs()).unsqueeze(-1)
    z=x.double().reshape(*x.shape[:2],512,4)
    r=torch.minimum(cap,r0*(base+inv*z.square().sum(-1)))
    if reverse: r=r.flip(1)
    # (a+bi)⊗(w+xi+yj+zk) acts as complex multiplication on
    # both (w,x) and (y,z), with no cross-lane communication.
    z=torch.view_as_complex(z.reshape(*z.shape[:-1],2,2))
    p=torch.zeros_like(r[:,0])
    state=torch.zeros_like(z[:,0])
    al=[]; bs=[]; states=[]
    for obs,noise in zip(z.unbind(1),r.unbind(1)):
        v=rho.square()*p+q
        beta=v/(v+noise)
        p=(1-beta)*v
        a=(rho*(1-beta)).unsqueeze(-1)*u
        b=beta.unsqueeze(-1)*obs
        state=a*state+b
        states.append(state)
        if scan: al.append(a); bs.append(b)
    serial=torch.stack(states,1)
    if scan:
        a=torch.stack(al,1)
        b=torch.stack(bs,1)
        peak=a.abs().max().item()
        k=1
        while k<x.shape[1]:
            b=torch.cat([b[:,:k],b[:,k:]+a[:,k:]*b[:,:-k]],1)
            a=torch.cat([a[:,:k],a[:,k:]*a[:,:-k]],1)
            k*=2
        return dict(discrepancy=(b-serial).abs().max().item(),max_alpha=peak)
    return torch.view_as_real(serial).reshape_as(x).to(x.dtype)

def apply(x,arm,weights,scan=False):
    if arm=='blind_pair':
        p=x.double().reshape(-1,1024,2).transpose(0,1)
        return (p@weights[arm].double().mT).transpose(0,1).reshape_as(x).to(x.dtype)
    if arm=='ema_ctrl':
        a,b=weights[arm].double().unbind(-1)
        s=torch.zeros_like(x[:,0],dtype=torch.double)
        seq=[]
        for obs in x.double().unbind(1):
            s=a*s+b*obs
            seq.append(s)
        return torch.stack(seq,1).to(x.dtype)
    if arm in ('u7_observer','braid_obs_m2','reversed_null'):
        return observer(x,weights['u7_observer'],arm=='reversed_null',scan)
    return x
