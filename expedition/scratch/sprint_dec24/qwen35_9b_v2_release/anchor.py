from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import statistics
A=HOME/'hf-releases/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw'
CARD=BASE.parents[2]/'models--ahrazzle--Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs/snapshots/28296ba84c73135709067fafadf66be9ce70fc55/README.md'
def main():
    manifest=read(A/'siliquant_e8y_manifest.json')
    idx=read(A/'model.safetensors.index.json')['weight_map']
    for line in (A/'SHA256SUMS').read_text().splitlines():
        value,name=line.split()
        if name in manifest['shards']+['siliquant_e8y_runtime.py','siliquant_e8y_manifest.json','model.safetensors.index.json']:
            check(sha(A/name)==value,name)
    sys.path.insert(0,str(A))
    from siliquant_e8y_runtime import unpack_sq4_e8y
    def get(k):
        with safe_open(A/idx[k],framework='pt') as f: return f.get_tensor(k)
    scores={}
    for k,v in sorted(read('inventory.json').items()):
        if v['codec']!='ih4': continue
        key=k.replace('model.language_model.','model.')
        w=load(k)
        p=get(key+'_e8y')
        inv=get(key.removesuffix('weight')+'col_inv_scale')
        signal=error=0
        for r in range(0,len(p),256):
            x=w[r:r+256].double()
            y,viol=unpack_sq4_e8y(p[r:r+256],inv,torch.float32)
            check(viol==0,key)
            signal+=x.square().sum().item()
            error+=(x-y).square().sum().item()
        scores[k]=10*math.log10(signal/error)
        print(len(scores),key,scores[k],flush=True)
    check(len(scores)==200 and '7,973,535,744' in CARD.read_text(),'anchor')
    save('anchor.json',dict(repo='ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs',card_revision=CARD.parent.name,
        card_sha256=sha(CARD),published=dict(payload_bytes=7973535744,linear_bpw=4.502503,wt2_ppl=8.6010,c4_ppl=13.4363,
        bf16_wt2=8.5426,bf16_c4=13.2793,H200_fused_tok_s=11.19,H200_peak_gib=8.112,H200_allocated_gib=7.522),
        local_comparator=A.name,identity='Matching published manifest metrics. No evidence of byte identity to the card-only snapshot. Separate loader and over memory budget.',
        local_shard_bytes=sum((A/n).stat().st_size for n in manifest['shards']),local_manifest=manifest,
        local_projection_sqnr_db=scores,mean_db=statistics.mean(scores.values()),down_mean_db=statistics.mean(scores[down(i)] for i in range(32))))
if __name__=='__main__': main()
