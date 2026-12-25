"""Audit full traces and measurements before making any promotion decision."""
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from policy import accept, pointer

SPRINT = HERE.parents[1]
PROJECT = SPRINT.parents[1]
STAGE = Path.home()/'hf-releases/dory2-4b-crystalspec-v7'
REPORT = HERE/'STAGE2B_VERDICT.json'
ARMS = ['Q1','Q2_50','Q2_75','Q3_50','Q3_75','recurrent']
TARGET = {'wt2_256':6.7952,'wt2_512':6.2828,'wt2_1024':8.2949}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def decision(ok):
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


def verify_trace(row, ids, k, arm):
    got = row['tokens'][:1]
    hits = native = 0
    for draft,pred in row['trace']:
        check(len(draft)==k and len(pred)==k+1, 'target width')
        if k:
            proposal,hit = pointer(ids+got,k)
            if arm=='A2' and not hit:
                native += 1
                proposal = draft[:1]+pointer(ids+got+draft[:1],k-1)[0]
            check(proposal==draft,'pointer')
        out,n = accept(draft,pred,48-len(got))
        got.extend(out)
        hits += n
    check(len(got)==48 and got==row['tokens'],'emitted tokens')
    check(native==row['native'] and hits==row['accepted'] and len(row['trace'])==row['cycles'],'accounting')


def strike_a(p):
    old = json.loads((HERE.parent/'dory2_v7/STAGE2_VERDICT.json').read_text())['strict']['control']['prompts']
    ref = p['control']['prompts']
    check(set(ref)==set(old)|{'wt2','repeat'},'suite')
    p['stage2_control_id_differences'] = sum(x!=y for key in old for x,y in
        zip(old[key]['tokens'],ref[key]['tokens'],strict=True))
    prefix = p['prefix_byte_differences']
    check(set(prefix)=={'3','4','5'} and all(len(rows)==int(k) for k,rows in prefix.items()), 'prefix tests')
    p['prefix_exact'] = all(not any(diff.values()) for rows in prefix.values() for diff in rows)
    p['policy'] = ('Stage-1B per_loop, k=4. A1 longest previous suffix with shifted token pairs. '
                   'A2 uses one native k=2 probe on a pair miss. One M=K+1 target graph even at the tail. '
                   'Commit pending token plus accepted prefix, truncate KV logically. Lowest ID wins ties.')
    p['energy_scope'] = 'Top-level arm values include prefill for all six prompts and use 282 decode tokens. Nested fixed and regime values include their own prefills with 188 and 141 tokens respectively. Phase includes compilation and controls.'
    p['auxiliary_bf16'] = 'Each K=3072 BF16 auxiliary matrix product uses independent row launches inside the graph for cuBLAS parity. W4/W8 projections are batched.'
    p['fixed_control_tok_s'] = control = 376/(p['control']['fixed']['seconds']+p['repeat_control']['fixed']['seconds'])
    p['pooled_controls'] = {group: 2*p['control'][group]['decode_tokens']/(
        p['control'][group]['seconds']+p['repeat_control'][group]['seconds'])
        for group in ('fixed','repeat_code','diverse','all')}
    p['comparison'] = 'Four fixed prompts vs pooled before/after controls. Additional probes also require parity. Regime speeds are reported separately.'
    passed = []
    for key in ['control','repeat_control']+[f'A{i}_K{k}' for i in (1,2) for k in (2,3,4)]:
        arm = p[key]
        for name,row in arm['prompts'].items():
            verify_trace(row,p['input_ids'][name],arm['K'],arm['arm'])
            check(sum(x!=y for x,y in zip(row['tokens'],ref[name]['tokens'],strict=True))==arm['mismatch'][name],'mismatch')
        check(math.isclose(arm['fixed']['decode_tok_s'],188/sum(arm['prompts'][x]['seconds'] for x in old)),'throughput')
        arm['fixed_mismatch'] = sum(arm['mismatch'][x] for x in old)
        arm['break_even_emitted_per_cycle'] = control*arm['fixed']['seconds']/arm['fixed']['cycles']
        arm['speedup'] = arm['fixed']['decode_tok_s']/control
        arm['beats_57_58'] = arm['fixed']['decode_tok_s']>57.58
        arm['parity'] = decision(not any(arm['mismatch'].values()) and not p['stage2_control_id_differences'])
        if arm['K']:
            ok = (arm['parity']=='PASS' and p['repeat_control']['parity']=='PASS' and p['prefix_exact']
                  and arm['speedup']>1 and p['nvml_peak_gib']<=4.5 and arm['energy_j_per_tok']>0)
            arm['gate'] = decision(ok)
            if ok:
                passed.append(key)
        else:
            arm['gate'] = arm['parity']
    return passed


def strike_b(report):
    baseline = report['reference']
    base = baseline['ppl']
    check(all(round(base[k],4)==v for k,v in TARGET.items()),'reference PPL')
    baseline['gate'] = 'PASS'
    tasks = set(base)-set(TARGET)
    check(len(tasks)==4,'task coverage')
    passed = []
    ids = set()
    for key in ARMS:
        row = report[key]
        if key!='Q1':
            cal = row['calibration']
            check(cal['sequences']==64 and not cal['shared_16grams'] and cal['recurrent_rows']==32768,'calibration')
            ids.add(cal['ids_sha256'])
        check(row['serialized_bytes']==sum(row['tensor_bytes'].values())+row['header_bytes'],'payload')
        check(row['pin_bytes']<10*2**20,'pin budget')
        row['under_2_85'] = row['payload_gib']<=2.85
        row['full_head_projected_gib'] = (row['serialized_bytes']+402653184-262144)/2**30
        check(row['full_head_projected_gib']>2.85,'W8 head justification')
        leaks = row['prefix_logit_bit_mismatches']
        check(set(leaks)=={'16','256','1024'},'A3 coverage')
        for mode in ('ppl','a3_ppl'):
            met = row[mode]
            check(set(met)==set(base) and all(math.isfinite(x) and x>0 for x in met.values()),'quality')
            tests = dict(size=row['payload_gib']<=2.95, causal=not any(leaks.values()))
            tests.update({k:met[k]<v for k,v in TARGET.items()})
            tests.update({k:met[k]<=base[k] for k in tasks})
            row[mode+'_tests'] = tests
            tag = 'gate' if mode=='ppl' else 'a3_gate'
            row[tag] = decision(all(tests.values()))
            if row[tag]=='PASS':
                passed.append([key,mode])
    check(len(ids)==1,'different C4 slices')
    return passed


def main():
    report = json.loads(REPORT.read_text())
    phases = ['reference',*ARMS,'parallel']
    report.pop('test',None)
    if 'bf16_diagnostic' in report:
        diag = report['bf16_diagnostic']
        check(diag['end_allocated_bytes']==0 and diag['post_exit_smi_mib']<50, 'BF16 diagnosis')
        diag['gate'] = 'KILL'
        if 'error' in diag:
            diag['stopped_before_timing'] = diag.pop('error').strip().splitlines()[-1]
        diag['reason'] = 'Unmodified cuBLAS auxiliary BF16 batch arithmetic failed prefix byte parity. Stopped before timing. See bf16_diagnostic.log.'
        diag['energy_included_in_measured_phases'] = False
    for phase in phases:
        row = report[phase]
        row['post_exit_smi_mib'] = int((HERE/(phase+'.smi.log')).read_text())
        check(row['post_exit_smi_mib']<50 and row['end_allocated_bytes']==0 and 'error' not in row,phase)
        check(row['peak_temp_c']>0 and row['power_samples']>0 and row['energy_wh_run']>0,'telemetry')
    check(not STAGE.exists() or not list(STAGE.iterdir()), 'unexpected staged files')
    report['run'] = 'LPI-353 Dory-2.0-4B-CrystalSpec-v7 Stage 2B'
    report['cpu'] = cpu = json.loads((HERE/'cpu.log').read_text())
    cpu['mode_sha256'] = [digest(HERE/p) for p in ('cpu.log','cpu_opt.log','cpu_warn.log')]
    check(cpu['status']=='PASS' and len(set(cpu['mode_sha256']))==1,'verifier modes differ')
    report['input_sha256'] = {path:sha for sha,path in
                             (line.split(maxsplit=1) for line in (HERE/'input_hashes.log').read_text().splitlines())}
    report['method'] = dict(
        reference='Stage-1B adapted mixed checkpoint, W8 embedding and head. Measured main file only, unused MTP sidecar listed separately.',
        windows='WT2 first 256, first 512, [2048:3072]. Next-token cross entropy at four loops. Each raw fixed prompt scored separately.',
        targets=TARGET,
        codec='Fresh cached BF16, BF16 embedding, per-output-channel symmetric W8 head. Full head projection adds 402653184 bytes less 262144 scale bytes before small header adjustment.',
        Q1='Unadapted W4 symmetric g128 control, independent of the Stage-1B parity run.',
        Q2='Asymmetric W4 g64 attention/GDP, g128 MLP and conditioning machinery. FP32 RMS**alpha scales, neutral for unseen channels, x/s BF16. No rotation.',
        Q3='Asymmetric AWQ g128 mixers and signed W8 g128 on 164691968 conditioning, seam and update matrix parameters.',
        recurrent='Q3 with W8 g128 also on 1431699456 mixer parameters in layers 14 through 37. AWQ g128 outer mixers.',
        a3='Optional signed int8 at every mixer linear input after inverse scaling. Each token uses its own max abs / 127. Prefix bits compared over 131072 logits at each position in the first half. Suffix shifted by 73 modulo 131072.',
        sizes='Exact in-memory safetensors stream with padded header hashed in key order. Quality runtime dequantizes one layer at a time, so its peak differs from decode.',
        energy='NVML total energy counter deltas. B whole phase includes calibration, packing, hashing, both eval modes and leakage. Per-token energy reported for A generation only.')
    a,b = strike_a(report['parallel']),strike_b(report)
    report['gates'] = dict(A=decision(a),B=decision(b),eligible_A=a,eligible_B=b,promotion=decision(a and b))
    report['energy_wh_measured_phases'] = sum(report[k]['energy_wh_run'] for k in phases)
    report['energy_wh_including_diagnostic'] = report['energy_wh_measured_phases'] + report.get('bf16_diagnostic',{}).get('energy_wh_run',0)
    report['weights_scan'] = scan()
    check(not report['weights_scan']['dory'] and not report['weights_scan']['added'],'weight inventory changed')
    report['h4'] = dict(downloads=0, uploads=0, git_push=0, paid_compute_usd=0, weights_written=0)
    report['staging'] = 'Withheld. Promotion requires both gates.' if not (a and b) else 'Eligible for joint checkpoint validation'
    engine = SPRINT/'dory2_e2e_crystalspec'
    prior = HERE.parent/'dory2_v7'
    paths = [HERE/'README.md', *HERE.glob('*.py'),*HERE.glob('*.sh'),*HERE.glob('*.log'),
             engine/'dory2_mixed_sm86.cu', engine/'dory2_crystalspec_engine.py',engine/'dory2_mixed_backend.py',
             SPRINT/'dory2_stage1b_run/bench_stage1b_e2e.py',PROJECT/'scripts/host_resource_guard.py',
             prior/'adaptive.py',prior/'crystalspec_v7_gate.py',prior/'quantize_dory2_v7_sq4_a3.py',prior/'STAGE2_VERDICT.json']
    paths.extend(SPRINT/'dory2_stage1a'/p for p in ['modeling_dory2.py','configuration_dory2.py','dory2_quant_and_bench.py','cal_eval_corpora.json'])
    report['sha256'] = {str(p.relative_to(PROJECT)):digest(p) for p in paths}
    temp = REPORT.with_suffix('.tmp')
    temp.write_text(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n')
    temp.replace(REPORT)
    print(report['gates'],report['weights_scan'],digest(REPORT))


if __name__=='__main__':
    main()
