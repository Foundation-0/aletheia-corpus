from common import *
from decode import encode
from dory_lut4 import load_packed

def run(s,arm):
    folder=root if arm=='sealed' else tmp/arm
    tok=tokenizer()
    ids=torch.tensor([[1]+tok.encode("The sum of 17 and 25 is",add_special_tokens=False).ids])
    result={}
    scores=[]
    for device in ['cuda','cpu']:
        start=time.monotonic()
        m=load_packed(folder,device,accelerated=(device=='cuda'))
        z=m(input_ids=ids.to(device),use_cache=True,logits_to_keep=1).logits.float().cpu().flatten()
        check(torch.isfinite(z).all().item(),device)
        scores.append(z)
        result[device]=dict(argmax=z.argmax().item(),seconds=time.monotonic()-start)
        print(device,result[device])
        del m,z
        gc.collect()
        torch.cuda.empty_cache()
    p,q=(z.log_softmax(-1) for z in scores)
    result.update(kl_cuda_cpu=float((p.exp()*(p-q)).sum()),logit_rmse=float((scores[0]-scores[1]).square().mean().sqrt()))
    save('fallback-'+arm+'.json',result)
