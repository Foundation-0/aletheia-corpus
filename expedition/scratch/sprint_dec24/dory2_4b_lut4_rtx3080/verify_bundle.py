"""Check the public bundle and reconstruct reported metrics from its own evidence."""
import csv
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
import statistics
import sys

import yaml

root=Path(sys.argv[1])
def read(name):
    return json.loads((root/name).read_text())
def sha(name):
    with (root/name).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def check(ok,why):
    if not ok:
        raise ValueError(why)
def near(x,y):
    check(math.isclose(x,y,rel_tol=1.e-9,abs_tol=1.e-10),(x,y))
files=set('''FINDINGS.md LICENSE LICENSE-APACHE-2.0.txt NOTICE_UPSTREAM_LICENSE.txt README.md
chat_template.jinja config.json configuration_dory2.py dory_lut4.py eval_nvml_receipt.json
eval_protocol.json eval_windows.json generation_config.json model.safetensors modeling_dory2.py
nvml_decode.csv.gz quant_manifest.json special_tokens_map.json tokenizer.json tokenizer_config.json'''.split())
check({p.name for p in root.iterdir()}-{'SHA256SUMS'}==files,'unexpected inventory')
leak=re.compile(r'S63|\bR4\b|\btrack[ _-]s\d+|\b(?:EXP|KG|SOP|CS|LPI|AUDIT|Wave|Round)-|'
                r'(?<![\w/])#[345]\d{3}\b|Pass #\d+|Portal \d+|CLAIMS-RULING|'
                r'/(?:home|Users|root|tmp|mnt|var|opt|usr|srv)/|\$HOME/|~/|\.work/|'
                r'\b(?:localhost|shahid|expedition)\b|—|&(?:mdash|#8212|#x2014);|\\u2014',re.I)
for name in files:
    p=root/name
    check(p.is_file() and not p.is_symlink() and p.stat().st_size>0 and p.stat().st_nlink==1,name)
    if name in ('model.safetensors','nvml_decode.csv.gz'):
        continue
    text=p.read_text()
    if name.endswith('.json'):
        obj=json.loads(text)
        if name=='tokenizer.json':
            # Literal vocabulary items include "localhost" and "~/". Pin the
            # entire upstream file and scan the non-vocabulary configuration.
            check(sha(name)=='623c34567aebb18582765289fbe23d901c62704d6518d71866e0e58db892b5b7',name)
            obj['model'].pop('vocab')
            obj['model'].pop('merges')
        text=json.dumps(obj,ensure_ascii=False)
    hit=leak.search(text)
    check(not hit,(name,hit))
card=(root/'README.md').read_text()
fm=yaml.safe_load(card.split('---',2)[1])
r=read('eval_nvml_receipt.json')
m=read('quant_manifest.json')
c=read('config.json')
check(fm['base_model']==m['source']=='nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16','base')
check(fm['license']=='other' and fm['license_name']=='openmdw-1.1' and
      fm['license_link']=='https://openmdw.ai/license/1-1/' and fm['tags'] and
      fm['library_name']=='custom-cuda' and fm['pipeline_tag']=='text-generation','metadata')
check('OpenMDW License Agreement, version 1.1' in (root/'LICENSE').read_text() and
      'OpenMDW License Agreement, version 1.1' in (root/'NOTICE_UPSTREAM_LICENSE.txt').read_text(),'license')
check(c['model_type']=='dory2' and c['architectures']==['Dory2ForCausalLM'],'root config')
winner=r['decision']['winner']
check(m['format']==r['weights'][winner] and m['model_sha256']==m['format']['sha256']==r['staged_check']['model_sha256'],'weight hash')
check((root/'model.safetensors').stat().st_size==m['model_bytes']==m['format']['file_bytes']<=2.75*2**30,'size')
check(sha('dory_lut4.py')==m['loader_sha256']==r['staged_check']['loader_sha256'],'loader')
check(read('eval_protocol.json')==r['protocol'],'protocol')
for name,expected in r['included_data'].items():
    check(sha(name)==expected,name)
fields=['nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run']
for name in ('README.md','FINDINGS.md'):
    text=(root/name).read_text()
    check(all(key in text for key in fields+[m['model_sha256'],r['disclaimer'],r['scope'].split('. ')[0]]),name)
check(all(w['cleanup_bytes']==0 and w['exit_mib']<50 for w in r['workers'].values()),'worker cleanup')
print('PASS public inventory, metadata, receipt, disclaimers, text and JSON hygiene')
e=read('eval_windows.json')
for key,source,nwin in [('quality','models',590),('controls_first_16384','controls_first_16384',32)]:
    for model,v in r[key].items():
        batches=e['models'][model] if model in e['models'] else e[source][model]
        windows=[row for b in batches for row in b['windows']][:nwin]
        count,loss,kl,hits=map(math.fsum,zip(*windows))
        check(len(windows)==nwin and count==v['tokens'],'targets')
        near(math.exp(loss/count),v['ppl'])
        near(v['ppl']-r[key]['bf16']['ppl'],v['delta_ppl'])
        near(kl/count,v['kl'])
        near(100*hits/count,v['top1_pct'])
print('PASS recomputed 4 full-test and 8 prefix results from window sums')
with gzip.open(root/'nvml_decode.csv.gz','rt') as f:
    traces={}
    for row in csv.DictReader(f):
        key=row['series'],row['model'],int(row['repeat'])
        traces.setdefault(key,[]).append(tuple(float(row[k]) for k in ('monotonic_s','board_w','used_mib','temp_c')))
check(len(traces)==31,'trace count')
for series in ('decode','interleaved','smoke'):
    for model in ([winner] if series=='smoke' else r[series]):
        reps=[r['staged_check']['decode']] if series=='smoke' else r[series][model]['repeats']
        for i,rep in enumerate(reps,1):
            values=traces.pop((series,model,i))
            t0,t1=rep['start'],rep['end']
            check(values[0][0]<t0<=values[1][0]<values[-2][0]<=t1<values[-1][0],'timing')
            check(len(values)-2==rep['sample_count'] and rep['tokens']==r['decode'][model]['repeats'][0]['tokens'],'repeat')
            integrals=[]
            for (x,p,*_), (y,q,*_) in zip(values,values[1:]):
                a,b=max(t0,x),min(t1,y)
                integrals.append((b-a)*(p+(q-p)*((a-x)+(b-x))/(2*(y-x))))
            joules=math.fsum(integrals)
            near(rep['tok_s'],128/(t1-t0))
            for k,val in zip(fields,[joules/(t1-t0),joules/128,128/joules,joules/3600]):
                near(rep[k],val)
            near(rep['used_mib'],max(row[2] for row in values[1:-1]))
            near(rep['gpu_temp_c'],max(row[3] for row in values[1:-1]))
        if series!='smoke':
            for k,val in r[series][model]['summary'].items():
                reduce=max if k in ('peak_allocated_mib','used_mib','gpu_temp_c') else statistics.median
                near(reduce(t[k] for t in reps),val)
check(not traces,'unused telemetry')
print('PASS integrated 30 benchmark repeats and 1 staged smoke decode from NVML samples')
