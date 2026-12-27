from common import *
import gemma4_lut4 as v3

def reference(q,s,d,lut):
    if q.dtype==torch.int8:
        return (q.reshape(-1,64).float()*s.reshape(-1,1)).half().float().reshape(q.shape)
    ix=torch.stack((q%16,q//16),-1).long()
    groups=(lut[ix].float().reshape(-1,64)*s.reshape(-1,1)).half().float()
    h=torch.ones(1,1,device='cuda')
    for _ in range(6):
        h=torch.cat((torch.cat((h,h),1),torch.cat((h,-h),1)))
    return (groups@(h/8)).reshape(len(q),-1)*d.float()

def run(s,arm):
    cfg=read(TMP/arm/'config.json')['lut4_config']
    ck=safe_open(TMP/arm/'model.safetensors',framework='pt')
    lut=ck.get_tensor('lut4.levels').cuda()
    rows=[]
    shapes=set()
    for name in read('validation.json')['active']:
        pin=name in cfg['w8']
        q=ck.get_tensor(name+('.qweight_i8' if pin else '.qindices_u4')).cuda()
        sc=ck.get_tensor(name+'.scales_f16').cuda()
        n,k=len(sc),sc.size(1)*64
        d=None if pin else v3.diagonal(k,cfg['diagonal_seeds'][name],'cuda')
        mod=v3.PackedLinear(q,sc,d,lut,torch.bfloat16,True)
        dense=reference(q,sc,d,lut)
        expand_error=(mod.rows(0,n,torch.float32)-dense).abs().max().item()
        check(expand_error<1e-5,name)
        if (n,k,pin) not in shapes:
            shapes.add((n,k,pin))
            cpu=v3.PackedLinear(q[:64].cpu(),sc[:64].cpu(),None if pin else d.cpu(),lut.cpu(),torch.bfloat16,False)
            check(torch.equal(cpu.rows(0,64,torch.float32),mod.rows(0,64,torch.float32).cpu()),'cpu')
            x=torch.randn(3,k,dtype=torch.bfloat16)
            check(torch.equal(cpu(x),F.linear(x,mod.rows(0,64,torch.bfloat16).cpu())),'cpu forward')
        row=dict(shape=[n,k],name=name,kind='w8' if pin else 'lut4',inverse_max_abs=expand_error)
        for dt in (torch.float16,torch.bfloat16):
            # Independent dense FP32 matmul on the same rounded input, then one output cast.
            for m in (1,3):
                x=torch.randn(m,k,device='cuda',dtype=dt)
                expect=F.linear(x.float(),dense)
                got=mod(x)
                err=(got.float()-expect.to(dt).float()).abs().max().item()
                row[f'{dt}_m{m}']=err
                if err>=0.01: print('cast difference',name,dt,m,err)
        # Check an actual validation token in FP32 before any output rounding.
        sample=get_tensor(TMP/'cal'/name).reshape(-1,k)[-1:].float()
        actual=mod(sample)
        expected=F.linear(sample,dense)
        row['activation_fp32_max_abs']=(actual-expected).abs().max().item()
        row['activation_relative_norm']=((actual-expected).norm()/expected.norm().clamp_min(1e-12)).item()
        rows.append(row)
        del mod,dense,q,sc
    metrics={key:max(r[key] for r in rows) for key in rows[0] if key not in ('shape','kind','name')}
    print(arm,len(rows),len(shapes),metrics)
    save(f'parity-{arm}.json',dict(seed=20261226,shapes=len(shapes),maxima=metrics,rows=rows))
