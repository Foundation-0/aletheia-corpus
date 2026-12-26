"""Validate the four independent guarded runs and produce the local receipt."""
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SPRINT = HERE.parents[1]
PROJECT = SPRINT.parents[1]
REPORT = HERE/'STAGE2_VERDICT.json'
STAGING = Path.home()/'hf-releases/dory2-4b-crystalspec-v7'
PHASES = ['wy','strict','quality','frontier']


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def check(condition,message):
    if not condition:
        raise RuntimeError(message)


def verdict(ok):
    return 'PASS' if ok else 'KILL'


def scan():
    patterns = ['*.safetensors','*.pt','*.gguf','*.pth','*.ckpt','pytorch_model*.bin']
    args = ['find','.','-type','f','(']
    for pat in patterns:
        if args[-1]!='(':
            args.append('-o')
        args.extend(['-iname',pat])
    current = sorted(subprocess.check_output([*args,')'],cwd=PROJECT,text=True).splitlines())
    (HERE/'final_weights.log').write_text(''.join(x+'\n' for x in current))
    old = set((HERE/'initial_weights.log').read_text().splitlines())
    return dict(patterns=patterns, preexisting=len(old),current=len(current),
                added=sorted(set(current)-old),dory=[x for x in current if 'dory' in x.lower()])


def finalize():
    report = json.loads(REPORT.read_text())
    check(not STAGING.exists() or not list(STAGING.iterdir()),'unexpected staging content')
    report['run'] = 'LPI-353 Dory-2.0-4B-CrystalSpec-v7'
    report['weights_scan'] = scan()
    report['cpu'] = cpu = json.loads((HERE/'cpu.log').read_text())
    cpu['mode_sha256'] = [digest(HERE/p) for p in ('cpu.log','cpu_opt.log','cpu_warn.log')]
    check(len(set(cpu['mode_sha256']))==1,'verifier modes differ')
    report['input_sha256'] = {str(Path(path)):sha for sha,path in
                             (line.split(maxsplit=1) for line in (HERE/'input_hashes.log').read_text().splitlines())}
    source = SPRINT/'dory2_e2e_crystalspec'
    paths = [*HERE.glob('*.py'),*HERE.glob('*.sh'),*HERE.glob('*.log'),
             source/'dory2_mixed_sm86.cu',source/'libdory2_mixed_sm86.so',
             source/'dory2_crystalspec_engine.py',source/'dory2_mixed_backend.py',
             SPRINT/'dory2_stage1b_run/bench_stage1b_e2e.py',
             PROJECT/'scripts/host_resource_guard.py']
    paths.extend(SPRINT/'dory2_stage1a'/name for name in
                 ['modeling_dory2.py','configuration_dory2.py','dory2_quant_and_bench.py','cal_eval_corpora.json'])
    report['sha256'] = {str(p.relative_to(PROJECT)):digest(p) for p in paths}
    for name in PHASES:
        row = report[name]
        row['post_exit_smi_mib'] = int((HERE/(name+'.smi.log')).read_text())
        check(row['post_exit_smi_mib']<50 and row['end_allocated_bytes']==0 and 'error' not in row,name)
    w,s,q,f = [report[name] for name in PHASES]
    for key,row in s['control']['prompts'].items():
        other = s['strict']['prompts'][key]
        check(len(row['tokens'])==len(other['tokens'])==48,'length')
        check(sum(x!=y for x,y in zip(row['tokens'],other['tokens']))==s['mismatches'][key],'trace')
    s['mismatch_count'] = sum(s['mismatches'].values())
    v = s['strict']
    s['energy_scope'] = 'NVML counter deltas. Nested windows include prefill and 188 decode steps. Outer Wh includes load, warmup, repeats and verification through result collection.'
    q['scope'] = 'First WT2 tokens at 256/512, offset 2048 at 1024. Raw strict prompt NLL scored on all next-token pairs. Unserialized payload.'
    q['embedding_and_head_fp32_bytes'] = 2*131072*3072*4
    q['ppl_pass'] = q['candidate']['wt2_256']<=6.7952
    q['size_pass'] = q['payload_gib']<=3
    q['a3_pass'] = not any(q['prefix_logit_bit_mismatches'].values()) and not any(cpu['a3_changes'].values())
    fixed = f['points'][0]
    check(f['points'][1]['mismatch_vs_fixed']==0 and abs(f['points'][1]['ppl']-fixed['ppl'])<1e-6,'rollback')
    f['decision_rule'] = 'Inferred promotion rule: at least one nonzero exit policy faster than matched fixed k4 at no greater PPL.'
    w['promotion_10pct'] = all(w['replay'][f'delta_{n}']['speedup']>=1/.9 for n in (1,32))
    report['gates'] = dict(
        upgrade1_exactness=verdict(w['layers']==23 and max(cpu['fp64'],w['fp64_real_state_max'])<=1e-11 and
                                  max(cpu['fp32'],w['fp32_state_max'],w['fp32_query_max'])<=1e-5),
        upgrade2_strict=verdict(s['checked']==192 and not s['mismatch_count'] and
                                not any(s['repeat_mismatches'].values()) and s['nvml_peak_gib']<=4.5
                                and v['energy_wh_run']>0 and v['accepted_draft_tok_cycle']>0),
        upgrade3_quant=verdict(q['size_pass'] and q['ppl_pass'] and q['a3_pass']),
        upgrade4_promotion=verdict(any(r['early'] and r['tok_s']>fixed['tok_s'] and
                                       r['ppl']<=fixed['ppl'] for r in f['points'])))
    report['staging'] = 'Withheld. FP32 embedding and head alone exhaust 3 GiB.'
    report['energy_wh_sum_reported_phases'] = sum(report[k]['energy_wh_run'] for k in PHASES)
    report['h4'] = dict(downloads=0,uploads=0,git_push=0,paid_compute_usd=0,weights_written=0)
    tmp = REPORT.with_suffix('.tmp')
    tmp.write_text(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n')
    tmp.replace(REPORT)
    print(report['gates'],report['weights_scan'],digest(REPORT))


if __name__=='__main__':
    finalize()
