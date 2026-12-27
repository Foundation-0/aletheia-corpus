"""Run the packed text model in PyTorch on one CUDA GPU."""
import sys
sys.dont_write_bytecode=True
from unpack import *
from codec import rot
from torch import nn
import torch.nn.functional as F
from transformers import AutoTokenizer,DynamicCache
from transformers.models.muse_glimmer.modeling_muse_glimmer import MuseGlimmerTextModel,MuseGlimmerTextRotaryEmbedding
from transformers.models.muse_glimmer.configuration_muse_glimmer import MuseGlimmerTextConfig
class Matrix(nn.Module):
 def __init__(self,d,k):
  super().__init__()
  self.q,self.s,self.d=d[k+'.q'],d[k+'.s'],d[k+'.d']
  self.g=d.get(k+'.g'); self.r=d.get(k+'.r')
 def forward(self,x):
  from packed_ops import linear
  z=rot(x.float()*self.d.float())
  return linear(z.to(x.dtype),self.q,self.s,self.g,self.r)
class Embedding(nn.Module):
 def __init__(self,d,c):
  super().__init__();self.d=d;self.eps=c.rms_norm_eps
 def forward(self,ids):
  k='model.language_model.embed_tokens.weight'
  a=unpack({s:(v[ids.flatten()] if v.ndim>1 else v) for s,v in self.d.items()},k).float()
  return (a*torch.pow(a.square().mean(-1,True)+self.eps,-.5)).bfloat16().view(*ids.shape,-1)
def load():
 c=MuseGlimmerTextConfig(**json.load(open(here/'config.json'))['text_config'])
 c._attn_implementation='sdpa'
 with torch.device('meta'):m=MuseGlimmerTextModel(c)
 dev='cuda'
 m.rotary_emb=MuseGlimmerTextRotaryEmbedding(c).to(dev)
 m.embed_tokens=Embedding(load_file(here/'embedding.st',device=dev),c)
 h=load_file(here/'head.st',device=dev)
 m.norm.weight=nn.Parameter(h['model.language_model.norm.weight'],requires_grad=False)
 head=Matrix(h,'lm_head.weight')
 scales=load_file(here/'scales.st')
 for i,b in enumerate(m.layers):
  d=layer(i,scales,dev)
  for k,l in list(b.named_modules()):
   if isinstance(l,nn.Linear):b.set_submodule(k,Matrix(d,k+'.weight'))
   elif 'layernorm' in k:l.weight=nn.Parameter(d[k+'.weight'],requires_grad=False)
 assert not any(p.is_meta for p in m.parameters())
 return m.eval(),head
@torch.inference_mode()
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('prompt',nargs='?')
 ap.add_argument('--file',type=Path)
 ap.add_argument('--prefill',type=int,default=1024)
 ap.add_argument('--max-tokens',type=int,default=None)
 ap.add_argument('--strength',choices=['low','medium','high','xhigh'],default='low')
 ap.add_argument('--raw',action='store_true')
 a=ap.parse_args()
 if (a.prompt is None)==(a.file is None):ap.error('Supply a prompt or --file')
 if a.file:a.prompt=a.file.read_text()
 check();t=AutoTokenizer.from_pretrained(here,local_files_only=True)
 m,head=load()
 ids=t.apply_chat_template([dict(role='user',content=a.prompt)],tokenize=True,return_dict=False,reasoning_effort=a.strength,add_generation_prompt=True)
 ids=torch.tensor([ids],device='cuda')
 from streaming import Stream
 free=m.config.max_position_embeddings-ids.shape[1]
 if free<=0:ap.error('The prompt plus the template fills the context window')
 count=min(a.max_tokens,free) if a.max_tokens is not None else free
 stream=Stream(m,head,ids.shape[1]+count)
 tokens=list(stream.generate(ids,count,a.prefill))
 print('Input tokens',ids.shape[1],'Finished by',('budget' if len(tokens)==count else 'stop'),file=sys.stderr)
 raw=t.decode(tokens,skip_special_tokens=False)
 if a.raw:print(raw)
 else:
  sep=' to=user<|message|>'
  print(raw.split(sep,1)[1] if sep in raw else '[No final answer within the token limit]')
 print('Tokens',len(tokens),'Peak PyTorch GPU allocation in GB',round(torch.cuda.max_memory_allocated()/1e9,3),file=sys.stderr)
if __name__=='__main__':main()
