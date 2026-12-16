from pathlib import Path
import hashlib,json
from model.engine import _build_vllm_llm,_format_qwen4_chat_prompt_ids

class Model:
    def __init__(self,data_dir,**kwargs):
        self.root=Path(data_dir)/'b4'

    def load(self):
        manifest=json.loads((self.root.parent/'b4.json').read_bytes())
        if manifest['arm']!='B4' or manifest['adapters']!=[
            'a7dca87559e4ee3980898b75d50698f8c1b777f2a905c19192cea82449d12353',
            '5557bed161a52b7dd12bfef29f560de3e33fa7e1a4c1157be168de638ac376c3']:
            raise ValueError('wrong braid')
        files={str(p.relative_to(self.root)) for p in self.root.rglob('*') if p.is_file()}
        if files!=set(manifest['files']) or not any(p.endswith('.safetensors') for p in files):
            raise ValueError('incomplete export')
        for name in files:
            with (self.root/name).open('rb') as f:
                if hashlib.file_digest(f,'sha256').hexdigest()!=manifest['files'][name]:
                    raise ValueError('weight or tokenizer digest')
        self.llm,offload=_build_vllm_llm(str(self.root))
        if not offload: raise RuntimeError('Qwen4 Engram CPU offload required')

    def predict(self,model_input:dict)->dict:
        from vllm import SamplingParams
        m=model_input['max_tokens']
        batch=model_input['batch']
        if m not in (1024,2048) or not 1<=len(batch)<=64: raise ValueError('limits')
        tok=self.llm.get_tokenizer()
        prompts=[dict(prompt_token_ids=_format_qwen4_chat_prompt_ids(tok,p['prompt'],max_input_tokens=6144)) for p in batch]
        args=[SamplingParams(seed=p['seed'],temperature=.8,top_p=.95,top_k=-1,max_tokens=m) for p in batch]
        out=self.llm.generate(prompts,args,use_tqdm=False)
        rows=[]
        for p,o in zip(batch,out,strict=True):
            c=o.outputs[0]
            rows.append(dict(record_id=p['record_id'],seed=p['seed'],max_tokens=m,
                tokens=len(c.token_ids),text=c.text,finish=c.finish_reason))
        return {'rows':rows}
