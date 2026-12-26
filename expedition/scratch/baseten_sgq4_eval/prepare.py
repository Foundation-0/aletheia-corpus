from pathlib import Path
import json, sys, hashlib, inspect
ROOT=Path(__file__).resolve().parent
S=ROOT.parents[1]/'studies/siligoedel-qwen4'
sys.path.insert(0,str(S))
from sgq4_dataset import materialize_record
from modal_sgq4_stage01 import build_tji_orthogonal_seed_prompts, _format_qwen4_chat_prompt_ids
from modal_sgq4_v2_base_rlvr import _build_vllm_llm

def sha(b): return hashlib.sha256(b).hexdigest()
def records():
    raw=(S/'data/test_pure_init.jsonl').read_bytes()
    if sha(raw)!='6b4c68e9276b2c328a8ad5962a31a951577851621becf78e0d366545762b3aa8': raise ValueError('split')
    items={r['record_id']:r for r in map(json.loads,raw.splitlines())}
    modules=json.loads((S/'data/module_sources.json').read_bytes())
    if len(items)!=788: raise ValueError('IDs')
    return [materialize_record(items[i],modules) for i in sorted(items,key=lambda i:sha(i.encode()))[:200]]

def plan():
    for i,r in enumerate(records()):
        prompt=build_tji_orthogonal_seed_prompts(r['statement_signature'],r['context_prefix'])['prompts'][0]['prompt']
        for j in range(8):
            yield dict(record_id=r['record_id'],seed=690000+8*i+j,prompt=prompt)

if __name__=='__main__':
    with (ROOT/'test_pure_init_200.jsonl').open('w') as f:
        for r in records():
            r.pop('proof_body')
            print(json.dumps(r,ensure_ascii=False),file=f)
    (ROOT/'truss/model/engine.py').write_text('from typing import Any\n'+inspect.getsource(_build_vllm_llm)+'\n'+inspect.getsource(_format_qwen4_chat_prompt_ids))
    print('plan sha256',sha(json.dumps(list(plan()),sort_keys=True).encode()))
    with (ROOT/'prompts.jsonl').open('w') as f:
        for p in plan(): print(json.dumps(p,ensure_ascii=False),file=f)
