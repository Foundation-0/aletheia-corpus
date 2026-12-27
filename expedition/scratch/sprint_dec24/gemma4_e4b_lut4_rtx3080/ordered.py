"""Independent dense PyTorch matmul with the Triton 3.9 FP32 reduction tree."""
from common import *
from parity import reference
import gemma4_lut4 as v3

def half_sum(x):
    while x.shape[-1]>1:
        a,b=x.chunk(2,dim=-1)
        x=a+b
    return x.squeeze(-1)

def ordered_mm(x,w,d):
    m,k=x.shape
    n=len(w)
    if d is None:
        acc=x.new_zeros((m,n,256))
        for a,b in zip(x.split(256,1),w.split(256,1)):
            acc.addcmul_(a[:,None,:],b[None,:,:])
        z=acc.reshape(m,n,4,32,2)
        return half_sum(half_sum(z[...,0]+z[...,1]))
    # Independently transform a dense activation, leaving the unpacked
    # weights in the rotated basis. Powers of two are exact scalings.
    a=x*d
    for bit in [1,2,4,8,16,32]:
        u,v=a.view(m,-1,2,bit).unbind(2)
        a=torch.stack((u+v,u-v),dim=2)
    a=a.reshape(m,k)/8
    acc=x.new_zeros((m,n,128))
    for l,r in zip(a.split(256,1),w.split(256,1)):
        for off in (0,1):
            acc.addcmul_(l[:,None,off::2],r[None,:,off::2])
    z=acc.reshape(m,n,16,8)
    for _ in range(3):
        z=z[...,0::2]+z[...,1::2]
    return half_sum(z.squeeze(-1))

def run(s,arm):
    config=read(TMP/arm/'config.json')['lut4_config']
    ck=safe_open(TMP/arm/'model.safetensors',framework='pt')
    lut=ck.get_tensor('lut4.levels').cuda()
    rows=[]
    for name in read('validation.json')['active']:
        pin=name in config['w8']
        q=ck.get_tensor(name+('.qweight_i8' if pin else '.qindices_u4')).cuda()
        sc=ck.get_tensor(name+'.scales_f16').cuda()
        n,k=len(sc),sc.size(1)*64
        d=None if pin else v3.diagonal(k,config['diagonal_seeds'][name],'cuda')
        mod=v3.PackedLinear(q,sc,d,lut,torch.bfloat16,True)
        dense=reference(q,sc,d,lut)
        values=q if pin else lut[torch.stack((q%16,q//16),-1).long()]
        weight=(values.reshape(-1,64).float()*sc.flatten()[:,None].float()).half().float().view(n,k)
        row=dict(name=name)
        for dt in (torch.float16,torch.bfloat16):
            for m in (1,3):
                x=torch.randn(m,k,device='cuda',dtype=dt)
                torch_mm=F.linear(x.float(),dense)
                ordered=ordered_mm(x.float(),weight,d)
                y=mod(x)
                fp=mod(x.float())
                err=(y.float()-ordered.to(dt).float()).abs().max().item()
                row[f'{dt}_m{m}']=err
                row[f'fp32_{dt}_m{m}']=(fp-torch_mm).abs().max().item()
                if err: print('mismatch',name,dt,m,err,(fp-ordered).abs().max().item())
        rows.append(row)
        del mod,weight,dense,values
    maxima={key:max(r[key] for r in rows) for key in rows[0] if key!='name'}
    print(arm,len(rows),maxima)
    save('ordered-'+arm+'.json',dict(maxima=maxima,rows=rows))
    check(max(maxima.values())<1.e-2,'ordered dense parity')
