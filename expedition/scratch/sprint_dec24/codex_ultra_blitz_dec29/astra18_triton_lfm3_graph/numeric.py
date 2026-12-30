import random, torch
from protocol import C,T,D,need
from triton_dilated_solve import dilated_solve

def study(board,plan):
    rows=[]
    for t in T:
        for d in D:
            rng=random.Random(180001+100*t+d)
            def make(lo,hi):
                return torch.tensor([[rng.uniform(lo,hi) for _ in range(t)] for _ in range(4)],dtype=torch.float32)
            inputs=[make(-1,1),make(.6,1.4),make(-.8,.8),make(-1,1)]
            y,a,b,g=[v.double().requires_grad_() for v in inputs]
            m=torch.diag_embed(1+C*a)-torch.diag_embed(C*b[:,d:],offset=-d)
            x=torch.linalg.solve_triangular(m,y[...,None],upper=False).squeeze(-1)
            ref=[x,*torch.autograd.grad(x,(y,a,b),g)]
            y,a,b,g=[v.cuda().requires_grad_() for v in inputs]
            stats=[]
            x=dilated_solve(y,a,b,C,d,stats)
            got=[x,*torch.autograd.grad(x,(y,a,b),g)]
            err=[((v.detach().cpu().double()-r.detach()).abs().amax(1)/r.detach().abs().amax(1)).tolist() for v,r in zip(got,ref)]
            rows.append(dict(t=t,d=d,err=err,got=[v.detach().tolist() for v in got],ref=[r.detach().tolist() for r in ref],stats=stats))
            print(t,d,max(map(max,err)),stats)
    return rows
