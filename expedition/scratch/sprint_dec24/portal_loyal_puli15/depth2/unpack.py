"""Restore Glimmer text weights on CPU or GPU. Requires PyTorch, safetensors and 56 GB of free storage."""
import sys
sys.dont_write_bytecode=True
import json,hashlib,argparse,os,shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import torch
from safetensors.torch import load_file,save_file
from codec import unpack,decode
here=Path(__file__).resolve().parent
def check():
 def verify(line):
  digest,name=line.split('  ')
  p=here/name
  if not p.is_file() or p.parent!=here:raise ValueError(name)
  with p.open('rb') as f:
   if hashlib.file_digest(f,'sha256').hexdigest()!=digest:raise ValueError('Checksum failed for '+name)
 with ThreadPoolExecutor(4) as pool:list(pool.map(verify,(here/'SHA256SUMS').read_text().splitlines()))
def layer(i,scales,dev):
 d=load_file(here/f'layer-{i:02}.st',device=dev)
 d.update({k.split('.',1)[1]:v.to(dev) for k,v in scales.items() if k.startswith(f'{i}.')})
 return d
def table(d,k,dev):
 pieces=[]
 for i in range(0,d[k+'.q'].shape[0],2048):
  sub={s:(v[i:i+2048] if v.ndim>1 else v).to(dev) for s,v in d.items() if s.startswith(k+'.')}
  pieces.append(unpack(sub,k).cpu())
 return torch.cat(pieces)
@torch.inference_mode()
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('output',type=Path)
 ap.add_argument('--device',default='cpu')
 ap.add_argument('--threads',type=int,default=8)
 a=ap.parse_args()
 torch.set_num_threads(a.threads)
 torch.set_float32_matmul_precision('highest')
 check();print('Verified packed files',flush=True)
 out=a.output
 out.mkdir(parents=True,exist_ok=False)
 if shutil.disk_usage(out).free<56_000_000_000:raise RuntimeError('Need 56 GB free for expanded weights')
 scales=load_file(here/'scales.st')
 index={};size=0
 def write(n,d):
  nonlocal size
  p=n+'.safetensors'
  d={k:v.cpu().contiguous() for k,v in d.items()}
  if any(v.dtype!=torch.bfloat16 or not torch.isfinite(v).all() for v in d.values()):raise ValueError('Bad weights in '+p)
  size+=sum(v.numel()*v.element_size() for v in d.values())
  save_file(d,out/p,metadata={'format':'pt'})
  index.update({k:p for k in d})
  print(p,len(index),size,flush=True)
 key='model.language_model.embed_tokens.weight'
 write('embedding',{key:table(load_file(here/'embedding.st'),key,a.device)})
 for i in range(52):
  d=layer(i,scales,a.device)
  write('l'+str(i),{'model.language_model.layers.'+str(i)+'.'+k:v for k,v in decode(d).items()})
 h=load_file(here/'head.st')
 key='model.language_model.norm.weight'
 write('head',{'lm_head.weight':table(h,'lm_head.weight',a.device),key:h[key]})
 assert len(index)==627 and size==55709561856,(len(index),size)
 for n in ['tokenizer.json','tokenizer_config.json','generation_config.json','chat_template.jinja']:
  shutil.copy(here/n,out/n)
 cfg=json.load(open(here/'config.json'))['text_config']
 cfg.update(architectures=['MuseGlimmerForCausalLM'],dtype='bfloat16')
 (out/'config.json').write_text(json.dumps(cfg,indent=2))
 (out/'model.safetensors.index.json').write_text(json.dumps(dict(metadata=dict(total_size=size),weight_map=index),indent=2))
 (out/'COMPLETE').touch()
if __name__=='__main__':main()
