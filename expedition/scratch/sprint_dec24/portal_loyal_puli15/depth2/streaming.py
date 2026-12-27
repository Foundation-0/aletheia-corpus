"""Single-batch cached inference for Glimmer. Each local layer saves only its most recent keys and values."""
import torch
import torch.nn.functional as F
from transformers.models.muse_glimmer.modeling_muse_glimmer import apply_rotary_pos_emb
from fa import Flash
class RepetitionError(RuntimeError):
 """Recovery attempts failed before an answer was committed."""

class Stream:
 def __init__(self,model,head,limit):
  self.model=model
  self.head=head
  self.c=model.config
  if not 1<=limit<=self.c.max_position_embeddings:raise ValueError('Sequence exceeds the supported context length')
  self.end=limit
  self.cache=[None]*len(model.layers)
  self.at=0
 def advance(self,ids):
  """Prefill with a fixed attention layout independent of incoming chunk boundaries."""
  if ids.ndim!=2 or ids.shape[0]!=1 or not ids.shape[1] or self.at+ids.shape[1]>self.end:
   raise ValueError('Invalid prefill length')
  block=self.c.sliding_window
  # Commit only complete blocks. Replay the unfinished block from its starting
  # cache when more input arrives. Global KV storage is preallocated, so
  # overwriting its tail never touches the committed prefix. Local KV is immutable.
  first=self.cache[0]
  if first is not None and len(first)==3:
   tail,prior=first[2]
   self.at-=tail.shape[1]
   ids=torch.cat((tail,ids),1)
   self.cache=list(prior)
  for part in ids.split(block,dim=1):
   partial=part.size(1)<block
   if partial:prior=tuple(self.cache)
   h=self._step(part)
   if partial:self.cache[0]=(*self.cache[0],(part.clone(),prior))
  return h
 def _step(self,ids):
  m=self.model; size=ids.size(1)
  assert ids.size(0)==1 and self.at+size<=self.end
  x=m.embed_tokens(ids)
  position=torch.arange(self.at,self.at+size,device=x.device)[None]
  cos,sin=m.rotary_emb(x,position)
  for i,b in enumerate(m.layers):
   a=b.self_attn
   h=b.input_layernorm(x)
   q=a.q_proj(h).view(1,size,32,128).transpose(1,2)
   k=a.k_proj(h).view(1,size,2,128).transpose(1,2)
   v=a.v_proj(h).view(1,size,2,128)
   q=a.qk_norm(q)*a.qk_scale_factor
   k=a.qk_norm(k)
   if self.c.layer_rope_theta[i]:q,k=apply_rotary_pos_emb(q,k,cos,sin)
   k=k.transpose(1,2).contiguous()
   q=q.transpose(1,2).contiguous()
   past=self.cache[i]
   if self.c.layer_types[i]=='sliding_attention':
    win=self.c.sliding_window-1
    if past is not None:
     k=torch.cat((past[0],k),1);v=torch.cat((past[1],v),1)
    self.cache[i]=(k[:,-win:].clone(),v[:,-win:].clone())
   else:
    win=-1
    if past is None:
     past=[x.new_empty((1,self.end,2,128)) for _ in range(2)]
     self.cache[i]=past
    past[0][:,self.at:self.at+size].copy_(k)
    past[1][:,self.at:self.at+size].copy_(v)
    k,v=[a0[:,:self.at+size] for a0 in past]
   if not self.at and size<=self.c.sliding_window:
    # Both attention types are causal over the whole first block. Match
    # the stock SDPA dispatch there. Later blocks need offset causal masks.
    y=F.scaled_dot_product_attention(q.transpose(1,2),k.transpose(1,2),v.transpose(1,2),
       is_causal=size>1,enable_gqa=True,scale=a.scaling).transpose(1,2)
   else:y=Flash.apply(q,k,v,win)
   y=y.reshape(1,size,-1)
   x=x+b.post_attention_layernorm(a.o_proj(y*torch.sigmoid(a.gate_proj(h))))
   x=x+b.post_feedforward_layernorm(b.mlp(b.pre_feedforward_layernorm(x)))
  self.at+=size
  return m.norm(x[:,-1:])

 @torch.inference_mode()
 def generate(self,ids,count,chunk=1024,*,recover=True,literal=None):
  """Buffer the answer until the repetition check finishes. Use recover=False for the original immediate stream."""
  if count<=0 or ids.shape[1]+count>self.end or chunk<=0:raise ValueError('Invalid token budget')
  if not ids.numel():raise ValueError('Missing generation prompt')
  self.recoveries=[];self.restarted=False
  spec=None
  self.literal_complete=False
  if literal is None:
   literal=False
   if recover:
    from pathlib import Path
    from tokenizers import Tokenizer
    tok=Tokenizer.from_file(str(Path(__file__).with_name('tokenizer.json')))
    prompt=tok.decode(ids[0].tolist(),skip_special_tokens=False)
    user=prompt.rsplit('<|start|>user<|message|>',1)[-1].split('<|eot|>',1)[0]
    spec=copies(user)
    literal=literal_request(user) or bool(spec)
  for x in ids.split(chunk,dim=1):h=self.advance(x)
  if literal or not recover:
   seen=[]
   for j in range(count):
    token=int(self.head(h)[0,0].argmax())
    if token in (200001,200008):return
    if spec:
     seen.append(token)
     self.literal_complete=literal_completed(seen,tok,spec)
    yield token
    if self.literal_complete:return
    if j+1<count:h=self._step(ids.new_tensor([[token]]))
   return
  # Local cache tensors are replaced on every step. Global keys and values
  # for the prompt stay intact because writes only touch the new suffix.
  anchor=self.at
  saved=tuple(self.cache)
  self._restart_state=(anchor,saved,h)
  try:
   yield from self._respond(ids,count,False)
  except RepetitionError:
   # A greedy restart would take the same path. Change only the sampling
   # of this one retry, using a private generator for reproducibility.
   self.restarted=True
   self.at=anchor
   self.cache=list(saved)
   yield from self._respond(ids,count,True)
  finally:
   del self._restart_state
 def _respond(self,ids,count,resample):
  anchor,saved,h=self._restart_state
  ctrl=Recovery()
  if resample:
   rng=torch.Generator(device=ids.device).manual_seed(72431)
  y=[];ban=[];transition=False
  while len(y)<count:
   scores=self.head(h)[0,0]
   if ban:scores[ban]=-float('inf')
   if transition:token=200007
   elif resample:
    vals,indices=scores.topk(min(32,scores.numel()))
    probs=(vals.float()/.8).softmax(-1)
    token=int(indices[torch.multinomial(probs,1,generator=rng)[0]])
   else:token=int(scores.argmax())
   if token in (200001,200008):break
   y.append(token)
   ban=[];transition=False
   event=ctrl.feed(token)
   if event is not None:
    self.recoveries.append(ctrl.events[-1])
    n,ban,transition=event
    del y[n:]
    self.at=anchor;self.cache=list(saved)
    # Rebuild only the retained answer, including the sliding-window cache.
    for part in ids.new_tensor([y]).split(self.c.sliding_window,dim=1):
     h=self._step(part)
   elif len(y)<count:
    h=self._step(ids.new_tensor([[token]]))
  # The standard CLI consumes an entire answer. Keep provisional tokens
  # private so callers never see retracted text or provisional tool calls.
  yield from y

"""Find exact periodic suffixes online. Never shorten a request's output allowance."""
import re
from collections import defaultdict,deque
class Cycles:
 def __init__(self,min_tokens=128,max_period=256):
  self.minimum=min_tokens
  self.maximum=max_period
  self.reset([])
 def reset(self,seq):
  self.occ=defaultdict(deque)
  self.seq=list(seq)
  self.recent=deque()
  for n in range(max(4,len(self.seq)-self.maximum),len(self.seq)+1):self._add(n)
 def _add(self,n):
  key=tuple(self.seq[n-4:n])
  while self.recent and self.recent[0][0]<n-self.maximum:
   _,old=self.recent.popleft()
   self.occ[old].popleft()
   if not self.occ[old]:del self.occ[old]
  self.occ[key].append(n)
  self.recent.append((n,key))
  return self.occ[key]
 def feed(self,t):
  y=self.seq;y.append(t);n=len(y)
  if n<4:return
  prev=self._add(n)
  if n<self.minimum:return
  for q in reversed(prev):
   p=n-q
   if p==0:continue
   if 4*p>n:break
   count=max(4,(self.minimum+p-1)//p)
   if count*p>n:continue
   if y[n-p*count:]!=y[-p:]*count:continue
   start=n-count*p
   while start and y[start-1]==y[start-1+p]:start-=1
   return start,p
def literal_request(text):
 return bool(re.search(r'(?i)\b(?:repeat(?:ing|ed)?|repetition|duplicate|tile|loop)\b.{0,70}\b(?:times|copies|verbatim|exactly|consecutively|in a row|pattern)\b|\b(?:repeat|print|write|output|echo|say)\b.{0,90}\b\d+\s*(?:x|times|copies|repetitions)\b',text,re.S))

class Recovery:
 """Rewind an unfinished response on a sustained exact cycle and resample its first bad edge."""
 def __init__(self,literal=False):
  self.detector=Cycles()
  self.literal=literal
  self.events=[]
  self.blocked={}
  self.first=None
 def feed(self,t):
  hit=self.detector.feed(t)
  if not hit:return None
  y=self.detector.seq
  if self.first is None:self.first=(len(y),*hit)
  if self.literal:return None
  if len(self.events)>=5:
   raise RepetitionError('Persistent repetition after five repairs. Output withheld.')
  start,p=hit
  # Preserve the channel header. A tool call cannot be dispatched while a candidate is provisional.
  boundary=next((i+1 for i in range(len(y)-1,-1,-1) if y[i]==200023),0)
  if boundary==0 or start<boundary:
   raise RepetitionError('Repetition crossed a message boundary. Output withheld.')
  hidden=tuple(y[max(0,boundary-3):boundary])==(328,19669,200023)
  previous=[e for e in self.events if e['boundary']==boundary]
  # Keep one copy on the first attempt. If the cycle recurs, revisit the
  # start of that span and then back up to earlier decisions in the same message.
  n=len(previous)
  cut=max(boundary,start+ (p if n==0 else -min(192,32*(n-1))))
  flag=(cut,tuple(y[max(0,cut-12):cut]))
  ban=self.blocked.setdefault(flag,set())
  ban.add(y[cut])
  # A repeated reasoning loop can switch to the next message. It is still
  # the model that must generate the recipient, answer and normal stop token.
  transition=hidden and n>=1 and cut>boundary
  self.events.append(dict(at=len(y),start=start,period=p,cut=cut,boundary=boundary,hidden=hidden,transition=transition))
  self.detector.reset(y[:cut])
  return cut,sorted(ban),transition

"""Only an unambiguous request for literal copies specifies its own stop condition."""
import re
def copies(text):
 text=text.rsplit('<|start|>user<|message|>',1)[-1].split('<|eot|>',1)[0].strip()
 m=re.fullmatch(r'''(?ix)
 (?:please\s+)?(?:repeat|print|output|write|echo|say)\s+
 (?:(?:the\s+)?(?:word|letter|character|number|phrase|pattern|string|line|symbol|text)\s+)?
 (?:"([^"\n]{1,120})"|'([^'\n]{1,120})'|`([^`\n]{1,120})`|(\S{1,60}))
 \s+(?:exactly\s+)?([1-9]\d{0,7})\s*(?:times|x)
 (?:\s*,?\s*(?:in\s+a\s+row|consecutively|(?:one\s+)?(?:per|on\s+each)\s+line|
 (?:separated|delimited)\s+by\s+(?:spaces?|commas?|newlines?|tabs?|semicolons?)|
 with\s+(?:a\s+)?(?:space|comma|newline|tab|semicolon)\s+between\s+(?:them|each\s+pair)|
 (?:with\s+)?(?:no|without)\s+(?:spaces?|separators?)))?
 [.!]?''',text)
 if m is None:return None
 unit=next(t for t in m.groups()[:4] if t is not None)
 return unit,int(m[5])
def fulfilled(text,spec):
 if not spec:return False
 unit,n=spec
 body=text.strip()
 if not unit or len(body)<len(unit)*n:return False
 if n==1:return body==unit
 if not body.startswith(unit):return False
 gap,extra=divmod(len(body)-len(unit)*n,n-1)
 if extra or gap>4:return False
 sep=body[len(unit):len(unit)+gap]
 if sep not in ('',' ', ', ', ',', '; ', ';','\n','\n\n','\t','\r\n'):return False
 return body==(unit+sep)*(n-1)+unit
def literal_completed(y,tok,spec):
 # Only inspect the answer channel. Preserve the sampled tokens exactly.
 if not spec:return False
 marker=(328,76976,200023)
 for i in range(len(y)-1,1,-1):
  if y[i]==200023:
   if tuple(y[i-2:i+1])!=marker:return False
   return fulfilled(tok.decode(y[i+1:],skip_special_tokens=False),spec)
 return False
