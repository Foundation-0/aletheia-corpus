from pathlib import Path
from tokenizers import Tokenizer
import hashlib, json, math,sys
import pyarrow.parquet as pq
import numpy as np
hub=Path.home()/'.cache/huggingface/hub'
for name in sys.argv[1:]:
 r=json.load(open(f'deliverable/results/quality-{name}.json'))
 token_path=next(hub.glob('models--*/snapshots/'+r['revision']+'/tokenizer.json'))
 tok=Tokenizer.from_file(str(token_path))
 s=r['splits'][-1]
 p=next(hub.glob('datasets--*--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/test-*.parquet'))
 text='\n\n'.join(pq.read_table(p,columns=['text'])['text'].to_pylist())
 ids=np.asarray(tok.encode(text,add_special_tokens=False).ids[s['start']:s['start']+s['count']],dtype=np.int64)
 if hashlib.sha256(ids.tobytes()).hexdigest()!=s['ids']:raise ValueError(name)
 t=r['arms']['bf16']
 data=np.memmap('temporary/'+name+'/test.raw',mode='r',dtype='<u2',shape=(s['count'],131072))
 for temperature,key in [(1,'ppl'),(t['temperature'],'cal')]:
  loss=0.
  for st in range(0,len(ids),16):
   z=(data[st:st+16].astype(np.uint32)<<16).view(np.float32).astype(np.float64)/temperature
   loss+=np.sum(np.log(np.exp(z).sum(1))-z[np.arange(16),ids[st:st+16]])
  ppl=math.exp(loss/len(ids))
  print(name,key,ppl,t[key],flush=True)
  if abs(ppl-t[key])>.00005:raise ValueError(name)
