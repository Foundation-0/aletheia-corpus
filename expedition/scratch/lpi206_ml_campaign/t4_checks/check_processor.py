import sys
from pathlib import Path
sys.path[:0]=['../t4_checks/pil','scripts']
from PIL import Image
from transformers import AutoProcessor
import vision_smoke as v
from io import BytesIO
p=AutoProcessor.from_pretrained('../t4_checks/current-worktree/models/bf16',local_files_only=True)
for i in range(12):
 pic=Image.open(BytesIO(v.image(i))).convert('RGB')
 msg=[dict(role='user',content=[dict(type='text',text=v.PROMPT),dict(type='image',image=pic)])]
 batch=p.apply_chat_template(msg,reasoning_effort='low',add_generation_prompt=True,tokenize=True,return_dict=True,return_tensors='pt')
 print(i,batch.input_ids.size(),batch.pixel_values.size(),p.tokenizer.decode(batch.input_ids[0,-6:]))
