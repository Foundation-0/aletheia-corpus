"""Read only configuration and run the evaluation path with synthetic examples."""
from __future__ import annotations
import json, os, re, tempfile, textwrap
from pathlib import Path
from types import SimpleNamespace as S
src = Path('audit/Superintelligence-1/src')
hf = Path('audit/hf')
def part(path, lo, hi):
    return textwrap.dedent('\n'.join(path.read_text().splitlines()[lo-1:hi]))
exec((src/'config.py').read_text())
cfg = Config()
config = S(**json.loads((hf/'config.json').read_text()))
attn_res_blocks = config.attn_res_blocks
self = S()
wrapper = hf/'modeling_reasoning_lm.py'
exec(part(wrapper,522,522))
inner = S(**eval('dict('+part(wrapper,550,550)+')'))
exec(part(wrapper,241,241),dict(cfg=inner,self=self))
exp = src/'export.py'
exec(part(exp,154,163))
merged = dict(attn_res_blocks=5)
state = {}
exec(part(exp,198,199))
values = (cfg.attn_res_blocks,config.attn_res_blocks,inner.attn_res_blocks,self.use_attn_res,merged['attn_res_blocks'])
print('default, config, wrapper, enabled, export without final keys:',values)
if values != (5,0,0,False,0) or '5 depth blocks' not in part(src/'README.md',80,80): raise ValueError()
g = src/'grpo.py'
r = src/'grpo_r2.py'
exec(part(g,26,96))
MATH_CONFIGS = ()
calls = []
def load_dataset(dataset, name, split, cache_dir):
    if dataset != 'openai/gsm8k': return []
    calls.append((dataset,name,split))
    return [{'question':'skip','answer':''}] + [{'question':str(i),'answer':'#### A'} for i in range(80)]
exec(part(g,570,643))
record = json.loads((src/'benchmarks/v1.1.0_results.json').read_text())['reasoning']['gsm8k']
with tempfile.TemporaryDirectory() as cfg.data_dir:
    r2_cfg = S(data_dir=cfg.data_dir)
    exec(part(r,78,78))
    exec(part(r,88,88))
    for c, count in [(cfg,32),(r2_cfg,64)]:
        rows = _eval_split_examples(c)['gsm8k']
        print(calls[-1],len(rows),rows[-1][0].splitlines()[0])
        if [q.splitlines()[0] for q,a in rows] != list(map(str,range(count))): raise ValueError()
        if calls[-1] != tuple(record[k] for k in ('dataset','config','split')): raise ValueError()
exec('def aggregate(scores):\n'+textwrap.indent(part(g,688,691),'    '))
saves = []
metrics = {}
step = steps = eval_interval = 1
model = ref_model = optimizer = S(state_dict=lambda: {})
best_path = 'best'
best_metric = device = tok = drive_dir = None
build_payload = lambda *a,**kw: kw['metrics']['val_acc']
save_payload = lambda p,m: saves.append((p,m))
_sync_drive = lambda *a: None
for correct in (0,1,0):
    evaluate_grpo = lambda *a: aggregate(dict(gsm8k_acc=correct,math_acc=0,arc_acc=0))
    exec(part(r,251,267))
print(saves)
if saves != [('best',0),('best',1/3)]: raise ValueError()
