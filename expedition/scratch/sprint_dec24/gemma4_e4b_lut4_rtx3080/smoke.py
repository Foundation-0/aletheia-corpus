"""Run in a fresh GPU worker. All model resources come from the release folder."""
from pathlib import Path
import sys,hashlib,math,importlib.util,time
import torch
import torch.nn.functional as F
from transformers import AutoTokenizer,AutoConfig
from utils import read,save,check,sha
from telemetry import energy,Sample

def run(s,mode):
    stage=Path.home()/'hf-releases/gemma-4-e4b-it-spheremap-v3-lut4'
    record=read(stage/'eval_nvml_receipt.json')
    arm=record['decision']['winner']
    manifest=read(stage/'quant_manifest.json')
    files={k:sha(stage/k) for k in ['model.safetensors','gemma4_lut4.py','config.json']}
    check(files['model.safetensors']==manifest['model_sha256']==record['weights'][arm]['sha256'],'model hash')
    check(files['gemma4_lut4.py']==manifest['loader_sha256'],'loader hash')
    check(files['config.json']==manifest['config_sha256']==record['weights'][arm]['config_sha256'],'config hash')
    check('gemma4_lut4' not in sys.modules and 'gemma4_spheremap' not in sys.modules,'import independence')
    spec=importlib.util.spec_from_file_location('gemma4_lut4',stage/'gemma4_lut4.py')
    mod=importlib.util.module_from_spec(spec)
    sys.modules['gemma4_lut4']=mod
    spec.loader.exec_module(mod)
    cfg=AutoConfig.from_pretrained(stage,local_files_only=True)
    check(cfg.model_type=='gemma4_text' and cfg.lut4_config==manifest['recipe'],'HF config')
    tok=AutoTokenizer.from_pretrained(stage,local_files_only=True)
    p=record['prompt_protocol']
    def encode(text):
        return tok.apply_chat_template([dict(role='user',content=text)],tokenize=True,add_generation_prompt=True,
                                       enable_thinking=False,return_dict=False)
    check(list(map(encode,p['prompts']))==p['prompt_ids'] and encode(p['benchmark'])==p['benchmark_ids'],'template')
    m=mod.load_packed(stage,'cuda')
    ple=m.model.embed_tokens_per_layer
    check(m.lm_head.data is m.model.embed_tokens.data and m.lm_head.data.is_cuda
          and m.lm_head.scales.is_cuda and ple.data.is_pinned() and ple.scales.is_pinned(),'W8 layout')
    projections=set(cfg.lut4_config['diagonal_seeds']) | set(cfg.lut4_config['w8'])
    check(len(projections)==343 and all(m.get_submodule(k).data.is_cuda
          and m.get_submodule(k).scales.is_cuda for k in projections),'resident projections')
    ids=tok.apply_chat_template(p['dialogue'],tokenize=True,add_generation_prompt=False,return_dict=False)
    check(ids==p['chat_ids'],'dialogue')
    x=torch.tensor([ids],device='cuda')
    h=m.model(input_ids=x[:,:-1],use_cache=False).last_hidden_state[0]
    z=torch.cat([(torch.tanh(m.lm_head(c)/30)*30).cpu() for c in h.split(16)])
    digest=hashlib.sha256(z.view(torch.uint8).numpy()).hexdigest()
    loss=F.cross_entropy(z.double(),x[0,1:].cpu(),reduction='sum').item()
    d=record['dialogue'][arm]
    check(abs(loss-d['nll_sum'])<1e-8 and digest==d['logits_sha256'],'loss replay')
    del z,x,h
    # Exercise the public Transformers generation API with a dynamic cache.
    prompt=torch.tensor([encode(p['prompts'][0])],device='cuda')
    result=m.generate(input_ids=prompt,attention_mask=torch.ones_like(prompt),do_sample=False,
                      use_cache=True,max_new_tokens=64,pad_token_id=0,eos_token_id=p['stop'])
    reply=result[0,prompt.shape[1]:].tolist()
    check(reply==record['chats'][arm]['original']['P1']['ids'],'generation')
    ids=encode(p['benchmark'])
    decoder=mod.ShortDecoder(m,len(ids)+128,capture=True)
    t=int(decoder.prefill(ids).argmax())
    first=t
    seq=[]
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    start=time.monotonic()
    for _ in range(128):
        z=decoder.step(t)
        check(torch.isfinite(z).all().item(),'finite')
        t=int(z.argmax())
        seq.append(t)
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    samples=list(s.samples)
    trace=samples[max(i for i,a in enumerate(samples) if a.t<=start):next(i for i,a in enumerate(samples) if a.t>=end)+1]
    telemetry=energy(trace,start,end,128,s.source)
    telemetry.update(window='128 cached greedy steps after prefill and first output, separate reload check',
        start=start,end=end,trace=trace,trace_columns=Sample._fields,seconds=end-start,
        peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,peak_nvml_mib=max(a.memory_mib for a in trace),tok_s=128/(end-start))
    for row in record['decode']['runs'][arm]['repeats']:
        check(row['first_token']==first and row['token_ids']==seq,'128 token replay')
    print('PASS',arm,files,loss,math.exp(loss/255),reply,telemetry['tok_s'])
    save('smoke.json',dict(files=files,architecture=cfg.model_type,dialogue_nll_sum=loss,dialogue_ppl=math.exp(loss/255),
         cuda_projections=len(projections),cuda_tied_head=True,pinned_per_layer_table=True,
         logits_sha256=digest,reply=reply,first_token=first,decode_ids=seq,decode=telemetry,passed=True))
