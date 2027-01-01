"""Monotone class-conditional response calibration on training leave-one-out scores."""
import numpy as np
import torch


def pava(yes,no):
    # Pool adjacent probability estimates whenever their increasing order fails.
    p=[]
    n=[]
    endpoint=[]
    for j,(a,b) in enumerate(zip(yes,no)):
        p.append(float(a))
        n.append(float(b))
        endpoint.append(j+1)
        while len(p)>1 and p[-2]*n[-1]>p[-1]*n[-2]:
            last_p,last_n=p.pop(),n.pop()
            p[-1]+=last_p
            n[-1]+=last_n
            endpoint.pop(-2)
    out=np.empty(len(yes),'f4')
    start=0
    for a,b,end in zip(p,n,endpoint):
        out[start:end]=np.log(max(a,1.e-10)/max(b,1.e-10))
        start=end
    return out


def fit_table(s,y,mean,sd,bins=160):
    device=s.device
    total=torch.zeros((1000,bins),device=device)
    pos=torch.zeros_like(total)
    for lo in range(0,len(s),8192):
        v=((s[lo:lo+8192].float()-mean)/(2*sd)).asinh()
        idx=((v+2.4)*(bins/6.2)).floor().clamp(0,bins-1).long()
        total.scatter_add_(1,idx.T,torch.ones_like(idx.T,dtype=torch.float32))
        lab=y[lo:lo+len(v)]
        loc=idx[torch.arange(len(v),device=device),lab]
        pos.view(-1).scatter_add_(0,lab*bins+loc,torch.ones_like(loc,dtype=torch.float32))
    neg=total-pos
    def counts(v):
        x=v.float().cpu().numpy().astype('f8')
        widths=np.arange(-5,6)
        ker=np.exp(-.5*(widths/1.65)**2)
        ker/=ker.sum()
        return np.stack([np.convolve(row,ker,mode='same') for row in x])
    yes,no=counts(pos),counts(neg)
    gp=(yes.sum(0)+.05)/(yes.sum()+.05*bins)
    gn=(no.sum(0)+.05)/(no.sum()+.05*bins)
    yes+=100*gp+.015
    no+=2500*gn+1.0
    # Equal class priors are appropriate for balanced per-class evaluation.
    yes/=yes.sum(1,keepdims=True)
    no/=no.sum(1,keepdims=True)
    table=np.stack([pava(a,b) for a,b in zip(yes,no)]).clip(-8.,13.)
    return torch.from_numpy(table.astype('f2')).to(device)
