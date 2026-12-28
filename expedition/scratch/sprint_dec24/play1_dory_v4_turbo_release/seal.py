import re,json,hashlib,sys,statistics,os
from pathlib import Path
from itertools import pairwise
h,k,g=map(Path,sys.argv[1:])
e=Path("evidence")
def read(p): return json.loads(p.read_text())
def sha(p):
 with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def write(p,t):
 tmp=p.with_name('.'+p.name+'.tmp')
 tmp.write_text(t)
 os.replace(tmp,p)
def save(p,d): write(p,json.dumps(d,indent=2,allow_nan=False)+'\n')
def manifest(p):
 return {str(f.relative_to(p)):sha(f) for f in sorted(p.rglob('*')) if f.is_file() and f.name not in ['SHA256SUMS','verification_receipt.json']}
def seal(p,d):
 write(p/'SHA256SUMS',''.join(f'{v}  {n}\n' for n,v in sorted(d.items())))
 print(p.name,len(d),sha(p/'SHA256SUMS'))
assert (e/'prose.log').read_text().count("0 failure(s), 0 warning(s)")==4
for p in [h,k]:
 assert not any(f.is_symlink() or f.name.startswith('.') or f.name=='__pycache__' for f in p.rglob('*'))
for f in (h/'v4_turbo').glob('*.cu'):
 assert sha(f)==sha(g/'src'/f.name)
for f in k.rglob('*'):
 if f.is_file() and f.name not in ["README.md","SHA256SUMS"]: assert sha(f)==sha(h/f.relative_to(k))
s=read(e/'smoke.json')
post=int(re.search(r'post-exit (\d+) MiB',(e/'smoke.log').read_text())[1])
assert post<50 and s['nvml_peak_mib']<=5.8*1024
s.update(offline=True,post_exit_mib=post,compile={'nvcc':'13.4.92','target':'sm_86','errors':0,'compile_only':['sm_80','sm_89','sm_90']},prompts='verify_gpu.py',max_new_tokens=128)
a=read(e/'samples.json')
samples=a['samples']
assert max(v[5] for v in samples)==s['nvml_peak_mib']
for label,c in s['tests'].items():
 x,y=c['runs'].values()
 assert x['ids']==y['ids'] and x['cache_sha256']==y['cache_sha256'] and c['matched_tokens']==128
 assert c['max_abs_logit_diff']==0 and c['identical_logit_bytes'] and c['cleanup_bytes']==0
 for row in (x,y):
  l,r=row['start'],row['end']
  terms=[]
  for u,v in pairwise(samples):
   if u[0]>=r or v[0]<=l: continue
   t=max(l,u[0]); z=min(r,v[0])
   def power(at): return u[1]+(v[1]-u[1])*(at-u[0])/(v[0]-u[0])
   terms.append((power(t)+power(z))*(z-t)/2)
  j=sum(terms)
  assert abs(j/3600-row['energy_wh_run'])<1e-10 and abs(j/(r-l)-row['nvml_avg_power_w'])<1e-9
  assert abs(j/128-row['energy_j_per_tok'])<1e-9 and abs(128/j-row['energy_tok_per_j'])<1e-9
  assert row['unknown_bits']==0 and row['max_sample_gap_s']<.2 and 99<row['measured_hz']<101
assert y['accepted']==104 and y['rejected_blocks']==1
s.update(max_abs_logit_diff=0.0,parity_tokens=256,parity_percent=100,greedy_flips=0,cleanup_bytes=0)
status=x['energy_power_status']
a.update(target_hz=100,energy_power_status=status,disclaimer=x['disclaimer'],measured_hz=(len(samples)-1)/(samples[-1][0]-samples[0][0]),max_sample_gap_s=max(v[0]-u[0] for u,v in pairwise(samples)),time_basis="Monotonic seconds as in the verification receipt",power_unit="W",temperature_unit="C",memory_unit="MiB")
write(h/'NVML_TELEMETRY.json',json.dumps(a,allow_nan=False)+'\n')
study=read(g/'results/summary.json')
assert (g/'results/summary.json').read_bytes()==(e/'replay.log').read_bytes()
q=study['quality']
table={'bf16':dict(kl=0.0,top1_pct=100.0,raw_ppl=None,fitted_ppl=None,tok_s=None,energy_tok_per_j=None,role='Teacher logits only. Separate full-test measurements below.')}
for name,data in study['decode']['table'].items():
 table[name]=dict(zip(('kl','top1_pct','raw_ppl','fitted_ppl','tok_s','energy_tok_per_j'),q[name.removesuffix('_cached')]+data['rates'],strict=True))
prev=read(h/'eval_nvml_receipt.json')
lk=study['lookup']
assert sum(sum(v['match']) for v in lk['suites'].values())==2304
bench=dict(commit='a6cb587a3d4599da22df871d8bdae943c0aec73d',repository='Moissanite-Labs/kernels',summary_sha256=sha(g/'results/summary.json'),bitsandbytes_version='0.51.0',corpus="WikiText-2 raw",splits=read(g/'results/quality-final.json')['splits'],rounds=6,steps_per_round=64,rate_statistic='Median of paired round rates. Energy is provisional board telemetry.',table=table,decode=study['decode'],suffix_pld=dict(draft_model_vram_bytes=0,matched_tokens=2304,total_tokens=2304,greedy_flips=0,suite_names={'A':'Code, CSV and quotation','B':'Original prose'},**lk))
files=manifest(h)
assert files['model.safetensors']==read(g/'results/inputs.json')['release_shards'][0]
receipt=dict(repo_id='ahrazzle/'+h.name,model='Dory 2.0 4B SphereMap v4-Turbo',parent_revision=(e/'lineage.log').read_text().split()[0],base_revision=read(g/'results/inputs.json')['revision'],model_sha256=files['model.safetensors'],energy_power_status=status,disclaimer=x['disclaimer'],benchmark=bench,previous_v4_evaluation={'protocol':'590 windows including 32 selection windows. Separate 3 x 128 step decode with outer-layer streaming for BF16. See eval_nvml_receipt.json.', 'quality':{n:prev['quality'][n] for n in ('bf16','v3','v4')},'decode':{n:v['summary'] for n,v in prev['decode']['runs'].items()}},staging_smoke=s,file_sha256=files)
save(h/'verification_receipt.json',receipt)
seal(h,{**files,'verification_receipt.json':sha(h/'verification_receipt.json')})
seal(k,manifest(k))
print(a['measured_hz'],a['max_sample_gap_s'])
