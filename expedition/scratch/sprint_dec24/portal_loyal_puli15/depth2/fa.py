import torch
import torch.nn.functional as F
class Flash(torch.autograd.Function):
 @staticmethod
 def forward(ctx,q,k,v,window):
  m,n=q.shape[1],k.shape[1]
  kwargs=dict(window_size_left=window,window_size_right=0)
  o,lse,state,u,_=torch.ops.aten._flash_attention_forward(q,k,v,None,None,m,n,0.,True,False,**kwargs)
  ctx.save_for_backward(q,k,v,o,lse,state,u)
  ctx.kwargs=kwargs
  return o
 @staticmethod
 def backward(ctx,grad):
  q,k,v,o,lse,state,u=ctx.saved_tensors
  g=torch.ops.aten._flash_attention_backward(grad.contiguous(),q,k,v,o,lse,None,None,q.shape[1],k.shape[1],0.,True,state,u,**ctx.kwargs)
  return *g,None
if __name__=='__main__':
 torch.manual_seed(17)
 for m,n,win in [(256,512,127),(512,512,-1),(256,512,-1),(512,2048,2047)]:
  qs=[torch.randn(1,t,h,128,device='cuda',dtype=torch.bfloat16,requires_grad=True) for t,h in [(m,32),(n,2),(n,2)]]
  q,k,v=qs
  y=Flash.apply(*qs,win)
  t=torch.arange(m,device='cuda')[:,None]+n-m-torch.arange(n,device='cuda')[None,:]
  mask=(t>=0)&((win<0)|(t<=win))
  ref=F.scaled_dot_product_attention(*[x.transpose(1,2).float() for x in qs],attn_mask=mask,enable_gqa=True).transpose(1,2)
  delta=torch.randn_like(y)
  g=torch.autograd.grad(y,qs,delta)
  r=torch.autograd.grad(ref,qs,delta.float())
  err=[float((a.float()-b.float()).norm()/b.float().norm()) for a,b in zip([y,*g],[ref,*r])]
  print(m,n,win,err)
  assert max(err)<.025
