"""Recompute the local evidence and check coverage of the sealed public folder."""
from pathlib import Path
import sys, math, statistics, hashlib, re, json, yaml
sys.path.insert(0,str(Path(__file__).resolve().parent))
from utils import check,read,sha
root=Path.home()/'hf-releases/gemma-4-e4b-it-spheremap-v3-lut4'
v2=root.parent/'gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4'
expected=set('''FINDINGS.md README.md LICENSE NOTICE NOTICE_UPSTREAM_LICENSE.txt SHA256SUMS model.safetensors
config.json gemma4_lut4.py tokenizer.json tokenizer_config.json chat_template.jinja generation_config.json
eval_nvml_receipt.json quant_manifest.json'''.split())

def near(x,y):
    check(math.isclose(x,y,rel_tol=1e-10,abs_tol=1e-11),(x,y))
def audit_trace(d):
    s=d['trace']
    a,b=d['start'],d['end']
    check(s[0][0]<=a<s[1][0]<s[-2][0]<b<=s[-1][0],'unbracketed')
    t=[x[0] for x in s if a<=x[0]<=b]
    check(len(t)==d['sample_count'] and d['target_hz']==100 and d['unknown_bits']==0,'samples')
    near(d['measured_hz'],(len(t)-1)/(t[-1]-t[0]))
    joules=0
    for left,right in zip(s,s[1:]):
        dt=right[0]-left[0]
        check(0<dt<=0.2,'gap')
        x,y=max(a,left[0]),min(b,right[0])
        def val(time): return left[1]+(right[1]-left[1])*(time-left[0])/dt
        joules+=(y-x)*(val(x)+val(y))/2
    for key,value in dict(tok_s=128/(b-a),nvml_avg_power_w=joules/(b-a),energy_j_per_tok=joules/128,
        energy_tok_per_j=128/joules,energy_wh_run=joules/3600,peak_nvml_mib=max(row[5] for row in s)).items():
        near(d[key],value)
def audit_data(r):
    for a,windows in r['windows'].items():
        for field,last in [('first_512',1),('first_16384',32),('full',571)]:
            if a=='raw' and field=='full': continue
            d=r[field][a]
            n,l,k,h=[math.fsum(v) for v in zip(*windows[:last])]
            check(n==d['tokens']==min(512*last,292282) and h==d['top1_matches'],'token count')
            near(l,d['nll_sum'])
            near(math.exp(l/n),d['ppl'])
            near(k/n,d['kl'])
            near(100*h/n,d['top1_pct'])
            if field!='first_512': near(math.exp(l/n)-r[field]['bf16']['ppl'],d['delta_ppl'])
    for a,entry in r['decode']['runs'].items():
        rows=entry['repeats']
        check(len(rows)==3,'repeat count')
        for row in rows:
            check(row['graph_exact_logits_steps']==128==len(row['token_ids']),'decode')
            check(row['token_ids']==rows[0]['token_ids'],'repeat replay')
            audit_trace(row)
        for k,v in entry['summary'].items():
            agg=max if k.startswith('peak_') or k in ['gpu_temp_c','setup_peak_mib'] else statistics.median
            near(v,agg([row[k] for row in rows]))
    for a in ('A','B'):
        check(max(r['numerical_checks'][a]['ordered'].values())<.01,'ordered parity')
    for w in r['workers'].values():
        check(w['cleanup_bytes']==0 and max(w['pre_mib'],w['exit_mib'])<50 and w['min_available_gib']>=8,'resource')
    check(r['ih4_batch_replay']['different']==0 and r['ih4_batch_replay']['identical_hidden_states'],'IH-4')
    for a in ('A','raw'): check(r['packing'][a]['nearest_violations']==0,'packing')
    print('PASS window recomputation, nine instrumented decodes, kernel checks and resource records')
def check_bundle():
    check({p.name for p in root.iterdir()}==expected,'root contents')
    hashes={line[66:]:line[:64] for line in (root/'SHA256SUMS').read_text().splitlines()}
    check(set(hashes)==expected-{'SHA256SUMS'} and len(hashes)==len(expected)-1,'checksum coverage')
    leak=re.compile(r'\bR4\b|S63|\btrack[ _-]s\d+|\b(?:EXP|KG|SOP|CS|LPI|AUDIT)-|'
                    r'\b(?:Strike|Wave|Round)\b|(?:audit|after_score|guarded)\.sh|'
                    r'(?<![\w/])#[345]\d{3}\b|Pass #\d+|Portal \d+|CLAIMS-RULING|'
                    r'/(?:home|Users|root|tmp|mnt|var|opt|usr|srv)/|\$HOME/|~/|\.work/|'
                    r'\b(?:localhost|shahid|expedition)\b|\u2014|&(?:mdash|#8212|#x2014);',re.I)
    for name in expected:
        p=root/name
        check(p.is_file() and not p.is_symlink() and p.stat().st_nlink==1 and p.stat().st_size>0,name)
        if name=='model.safetensors': continue
        text=p.read_text()
        check(chr(8212) not in text and '/home/' not in text,name)
        if name.endswith('.json'):
            obj=json.loads(text)
            if name=='tokenizer.json':
                check(obj==read(v2/name),'vocabulary')
                obj['model'].pop('vocab',None)
                obj['model'].pop('merges',None)
            text=json.dumps(obj,ensure_ascii=False)
        hit=leak.search(text)
        check(hit is None,(name,hit))
    for name in ['LICENSE','NOTICE_UPSTREAM_LICENSE.txt','generation_config.json','tokenizer_config.json']:
        check(sha(root/name)==sha(v2/name),name)
    for name in ['FINDINGS.md','gemma4_lut4.py','eval_nvml_receipt.json','quant_manifest.json']:
        check(sha(root/name)==sha(name),name)
    card=(root/'README.md').read_text()
    fm=yaml.safe_load(card.split('---',2)[1])
    check(fm['base_model']=='google/gemma-4-E4B-it' and fm['license']=='apache-2.0','YAML')
    r=read(root/'eval_nvml_receipt.json')
    for notice in ('NOTICE','NOTICE_UPSTREAM_LICENSE.txt'):
        check('google/gemma-4-E4B-it' in (root/notice).read_text(),notice)
    from evidence import disclaimer, status
    check(r['energy_power_status']==status and disclaimer in r['energy_scope'],'telemetry scope')
    for doc in ('README.md','FINDINGS.md'):
        check((root/doc).read_text().count(disclaimer)==1,doc)
    audit_data(r)
    win=r['decision']['winner']
    check(win in ('A','B') and r['decision']['arms'][win]['passed'],'winner')
    q=r['full']
    p=r['decode']['runs']
    check(q[win]['kl']<q['ih4']['kl'] and q[win]['ppl']<q['ih4']['ppl'],'quality')
    w,h=p[win]['summary'],p['ih4']['summary']
    check(w['tok_s']>=.97*h['tok_s'] and w['energy_j_per_tok']<=1.03*h['energy_j_per_tok']
          and w['peak_nvml_mib']<=5.8*1024,'performance')
    sm=r['smoke']
    check(sm['cuda_projections']==343 and sm['cuda_tied_head'] and sm['pinned_per_layer_table'],'residency')
    audit_trace(sm['decode'])
    check(sm['passed'] and sm['decode_ids']==p[win]['repeats'][0]['token_ids'],'smoke')
    check(sm['logits_sha256']==r['dialogue'][win]['logits_sha256'],'dialogue')
    m=read(root/'quant_manifest.json')
    check(hashes['model.safetensors']==r['weights'][win]['sha256']==m['model_sha256']==sm['files']['model.safetensors'],'model')
    check(hashes['gemma4_lut4.py']==m['loader_sha256']==sm['files']['gemma4_lut4.py']==r['loader_sha256'],'runtime')
    check(hashes['config.json']==m['config_sha256']==sm['files']['config.json']==r['weights'][win]['config_sha256'],'config hash')
    check(read(root/'config.json')['lut4_config']==m['recipe']==r['weights'][win]['recipe'],'config')
    check(len(Path('FINDINGS.md').read_text().splitlines())<=35,'length')
    check(m['model_sha256'] in card and m['model_sha256'] in Path('FINDINGS.md').read_text(),'digests')
    print('PASS sealed bundle, hygiene, smoke, matched winner and gate')
if __name__=='__main__': check_bundle()
