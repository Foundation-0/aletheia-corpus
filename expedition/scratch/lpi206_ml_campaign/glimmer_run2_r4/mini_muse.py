import json,sys,tempfile,torch
from pathlib import Path
sys.path.insert(0,'scripts')
import evaluate_cathedral as j, stage_cathedral as stage, cathedral as c
from transformers import MuseGlimmerForConditionalGeneration as Muse, MuseGlimmerConfig
from PIL import Image

torch.manual_seed(20261220)
with tempfile.TemporaryDirectory(dir=Path.home()/'.cache') as tmp, torch.inference_mode():
 root=Path(tmp)/'export'
 stage.prepare(root)
 cfg=json.loads((root/'config.json').read_text())
 cfg['text_config'].update(hidden_size=64,num_hidden_layers=1,head_dim=32,num_attention_heads=2,
    num_key_value_heads=1,intermediate_size=128,layer_types=['full_attention'],layer_rope_theta=[0])
 cfg['vision_config'].update(hidden_size=64,num_hidden_layers=1,num_attention_heads=4,
    intermediate_size=128,layer_types=['full_attention'])
 cfg.update(out_hidden_size=256,projector_hidden_size=64)
 (root/'config.json').write_text(json.dumps(cfg))
 model=Muse(MuseGlimmerConfig.from_pretrained(root)).bfloat16().eval()
 writer=j.Writer(root, limit=2**20)
 for name,w in model.named_parameters():
    bits,dyadic=c.policy(name)
    if dyadic:
        q=c.Packed.encode(torch.randint(-7,8,(w.size(1)//64,len(w),64),dtype=torch.int8),
                 torch.full((w.size(1)//64,len(w),1),.003,dtype=torch.bfloat16),
                 torch.randint(-2,3,(w.size(1)//64,1,64),dtype=torch.int8),bits)
        w.copy_(q.decode().transpose(0,1).flatten(1))
    elif bits<16:
        q=c.static_pack(w,bits)
        w.copy_(q.decode().flatten(1))
    else:
        q=w
    writer.add(name,q)
 writer.finish()
 m,p=j.load(root,'cpu')
 print('identical',j.fingerprint(model)==j.fingerprint(m),writer.total,writer.number,flush=True)
 print('panels',[tuple(x.shape) for x in j.data(p.tokenizer)])
 prompt = [dict(role='user',content=[dict(type='text',text='What is a prism?')])]
 batch=p.apply_chat_template(prompt,add_generation_prompt=True,tokenize=True,return_dict=True,return_tensors='pt')
 out=m.generate(**batch,do_sample=False,max_new_tokens=2)
 print(out.shape,flush=True)
 for i in range(12):
    pic=Image.open(j.BytesIO(j.vision.image(i))).convert('RGB')
    msg=[dict(role='user',content=[dict(type='text',text=j.vision.PROMPT),dict(type='image',image=pic)])]
    batch=p.apply_chat_template(msg,reasoning_effort='low',add_generation_prompt=True,tokenize=True,return_dict=True,return_tensors='pt')
    if i==0:
        print('vision',m.generate(**batch,do_sample=False,max_new_tokens=2).shape)
 print('12 prompts OK')
 from unittest.mock import patch
 prompts=[]
 def synth(input_ids, **kwargs):
    i=len(prompts)%12
    if i==0:
        print("tiny actual generate",orig(input_ids=input_ids,**dict(kwargs,max_new_tokens=2)).shape)
    prompts.append(input_ids.tolist())
    ids=p.tokenizer.encode(j.vision.CASES[i]+'<|eot|>',add_special_tokens=False)
    return torch.cat((input_ids,torch.tensor([ids])),dim=1)
 orig=m.generate
 with patch.object(m,'generate',side_effect=synth):
    for phase in ('bf16','reload'):
        print('processor + synthetic completions',phase,j.ocr(m,p,Image,phase))
 c.require(prompts[:12]==prompts[12:],'prompt mismatch')
 print('PASS both prompt sets identical')
