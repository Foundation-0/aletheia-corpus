from pathlib import Path
from transformers import AutoProcessor
from PIL import Image
import sys,io
sys.path.insert(0,"scripts")
import vision_smoke as v
root=next((Path.home()/'.cache/huggingface/hub/models--meta-models--Muse-Glimmer-1.5-30B/snapshots').glob('4bc2*'))
p=AutoProcessor.from_pretrained(root,local_files_only=True)
t=p.tokenizer
msg=[dict(role='user',content=[dict(type='text',text=v.PROMPT),dict(type='image',image=Image.open(io.BytesIO(v.image(0))).convert("RGB"))])]
for opts in ({'reasoning_effort':'low'}, {'reasoning_effort':'low','enable_thinking':False},{}):
 batch=p.apply_chat_template(msg,add_generation_prompt=True,tokenize=True,return_dict=True,return_tensors='pt',**opts)
 text=t.decode(batch.input_ids[0],skip_special_tokens=False,clean_up_tokenization_spaces=False)
 print(opts,repr(text[:260]),repr(text[-50:]),batch.keys().__class__)
for s in [' to=user<|message|>MG15-7429<|eot|>', ' to=self<|message|>check<|eom|><|start|>assistant to=user<|message|>000841<|eot|>', '<|start|>assistant to=user<|message|>','<|end_of_text|>']:
 ids=t.encode(s,add_special_tokens=False)
 print(ids,repr(t.decode(ids,skip_special_tokens=False,clean_up_tokenization_spaces=False)))
print(t.backend_tokenizer.decoder)
print(type(p.chat_template))
batch=p.apply_chat_template(msg,chat_template=p.chat_template.rstrip()+"{{ ' to=user<|message|>' }}",reasoning_effort='low',add_generation_prompt=True,tokenize=True,return_dict=True,return_tensors='pt')
print(batch.input_ids[0,-8:],repr(t.decode(batch.input_ids[0,-8:])))
