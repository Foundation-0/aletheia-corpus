"""Generate the W18-A5C report only from complete, byte-verified runs."""
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def load_model(model):
    paths = [ROOT / f'w18a5c_{model}_r{n}.json' for n in (1, 2, 3)]
    raw = [p.read_bytes() for p in paths]
    require(raw[0] == raw[1] == raw[2], f'{model} runs differ')
    data = json.loads(raw[0])
    require(data['status'] == 'COMPLETE' and model in data['models'], f'{model} incomplete')
    times = [float((ROOT / f'w18a5c_{model}_r{n}.time').read_text().split('=')[1]) for n in (1, 2, 3)]
    return data, hashlib.sha256(raw[0]).hexdigest(), times

def fmt(v):
    return f'{v:.6f}'

def row(name, d):
    a = d['arithmetic']; pa = a['panel_accuracy']
    return '| ' + ' | '.join([name, fmt(d['test_kl_nats']), fmt(d['test_nll']), fmt(d['test_ppl']), fmt(d['mean_logit_norm']), fmt(d['mean_entropy']), fmt(d['mean_top1_probability']), str(a['correct'])+'/142', *(fmt(pa[k]) for k in ('D_ADD','D_SUB','W_ADD','W_SUB')), fmt(a['mean_margin'])]) + ' |'

models = {m:load_model(m) for m in ('B','I')}
merged = {'status':'COMPLETE', 'models':{m:models[m][0]['models'][m] for m in models}, 'runs':{m:{'sha256':models[m][1], 'wall_seconds':models[m][2]} for m in models}, 'runtime_target_seconds':150, 'runtime_target_met':all(t <= 150 for m in models for t in models[m][2])}
(ROOT/'w18a5c_results_complete.json').write_text(json.dumps(merged,sort_keys=True,separators=(',', ':'),allow_nan=False)+'\n')
header = '| Condition | KL | NLL | PPL | Logit norm | Entropy | Max p | Correct | D_ADD | D_SUB | W_ADD | W_SUB | Margin |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|'
previous = json.loads((ROOT/'w18a5_results.json').read_text())['models']['B']
current = models['B'][0]['models']['B']
differences = []
def compare_shared(a, b):
    if isinstance(a, dict) and isinstance(b, dict):
        for k in a.keys() & b.keys(): compare_shared(a[k], b[k])
    elif isinstance(a, list) and isinstance(b, list):
        for x, y in zip(a, b): compare_shared(x, y)
    elif isinstance(a, (int, float)) and not isinstance(a, bool) and isinstance(b, (int, float)) and not isinstance(b, bool):
        differences.append(abs(a-b))
for group in ('FP32', 'isolated', 'E2', 'E3'): compare_shared(previous[group], current[group])
lines = ['# W18-A5C complete measured matrix', '', 'CPU only; each set comprises three independent runs under -I -B, -I -O -B, and -I -B -W error. The runtime target is reported separately from completion of the matrix.', '']
lines += [f'Base W18-A5 shared numeric fields: {len(differences)}; maximum absolute difference: {max(differences)}. W18-A5 was incomplete, so the comparison covers only fields it contains.', '']
for m in ('B','I'):
    data,h,times=models[m]; d=data['models'][m]; lines += [f'## {m}', '', f'SHA-256 for all three runs: `{h}`. Wall seconds: {times}. Target ≤150 seconds: {all(t <= 150 for t in times)}.', '', f"Quantized E3 shortcut maximum hidden differences: prose {d['verification']['prose_quantized_down_shortcut_hidden_max_abs_diff']}, arithmetic {d['verification']['arithmetic_quantized_down_shortcut_hidden_max_abs_diff']}.", '', header,row('FP32',d['FP32'])]
    for group in ('isolated','E2'):
        for k,v in d[group].items(): lines.append(row(k,v))
    for grid,bits in (('legacy','3'),('legacy','2'),('extended','2')):
        item=d['grids'][grid][bits]
        for k,v in item['conditions'].items(): lines.append(row(f'E3 {grid} {bits}b {k}',v))
        lines += ['', f"E3 {grid} {bits}b grid: {item['grid']}; mean alpha: {item['mean_alpha']}; pairwise differing blocks: {item['difference_count']}.", '']
    e = d['grids']['extended']['2']
    for objective in ('FROB_MSE','GAIN_EGAMMA_GRAM','ACT_EGAMMA_CAL'):
        choices=e['alpha'][objective]
        lines += [f"Extended 2-bit {objective}: {sum(a == .35 for a in choices)}/70 blocks at lower grid boundary; {sum(a < .65 for a in choices)}/70 below the legacy floor."]
    act=e['conditions']['ACT_EGAMMA_CAL']; base=d['FP32']
    lines += [f"ACT extended 2-bit versus FP32: norm {fmt(act['mean_logit_norm'])} vs {fmt(base['mean_logit_norm'])}; entropy {fmt(act['mean_entropy'])} vs {fmt(base['mean_entropy'])}; NLL {fmt(act['test_nll'])} vs {fmt(base['test_nll'])}; KL {fmt(act['test_kl_nats'])}. These observations do not establish causation.", '']
    s=d['E2']['L24_27_SURG_G4_24_26_V4_25_27']; i=d['E2']['L24_27_INV_V4_24_26_G4_25_27']
    lines += [f"INV versus SURG: KL {fmt(i['test_kl_nats'])} vs {fmt(s['test_kl_nats'])}; arithmetic {i['arithmetic']['correct']} vs {s['arithmetic']['correct']} correct.", '']
lines += ['## Interpretation and T1–T4 sieve', '', 'The extended 0.35–1.00 grid tests a wider discrete range; it does not prove a continuous or unconstrained optimum. Block selections and downstream KL are distinct objectives.', '', 'For an idealized fixed-range quantizer, squared error scales approximately as 2^(-2b), giving a fourfold change for one bit. With equal error coefficients, the surrogate sum for 4/2 is 2.125 times that for 3/3, and 5/3 is 2.125 times that for 4/4; compare the measured KL for these allocations in the tables. The surrogate does not account for differing gate and value sensitivities, and these comparisons do not establish any universal causal threshold.', '', 'T1: Candidate propositions are that allocation, clipping objectives, and activation weighting affect held-out behavior. T2: Vary allocation and bit depth, legacy versus extended clipping, and model family. T3: Compare held-out prose KL, arithmetic panels, alpha vectors, logit norms, and entropy against FP32. T4: Treat observed differences as restricted to these models and samples; the comparison does not isolate a layer-level mechanism or establish that logit damping causes any NLL change. A controlled temperature intervention and independent samples would be needed for causal claims.', '', 'ACT diagnostics in the table show the observed norm and entropy changes directly; correlation with NLL or KL alone cannot establish a damping mechanism.', '']
(ROOT/'SOP27_WHY_PEEL_W18A5C_COMPLETE.md').write_text('\n'.join(lines))
receipt=['# W18-A5C receipt', f"- Runtime target ≤150 seconds: {'PASS' if merged['runtime_target_met'] else 'FAIL'}."]
for m in ('B','I'):
    _,h,times=models[m]; d=merged['models'][m]; ext=d['grids']['extended']['2'];
    receipt += [f'- {m} 3× SHA-256 `{h}`; wall seconds {times}.', f"- {m} FP32 KL/NLL/PPL {fmt(d['FP32']['test_kl_nats'])}/{fmt(d['FP32']['test_nll'])}/{fmt(d['FP32']['test_ppl'])}; arithmetic {d['FP32']['arithmetic']['correct']}/142.", f"- {m} isolated KL: "+', '.join(f"{k}={fmt(v['test_kl_nats'])}" for k,v in d['isolated'].items()), f"- {m} E2 KL: "+', '.join(f"{k}={fmt(v['test_kl_nats'])}" for k,v in d['E2'].items()), f"- {m} E3 legacy 3b KL: "+', '.join(f"{k}={fmt(v['test_kl_nats'])}" for k,v in d['grids']['legacy']['3']['conditions'].items()), f"- {m} E3 extended 2b KL: "+', '.join(f"{k}={fmt(v['test_kl_nats'])}" for k,v in ext['conditions'].items())+f"; FROB vs GAIN differing blocks {ext['difference_count']['FROB_MSE_vs_GAIN_EGAMMA_GRAM']}.", f"- {m} ACT extended norm/entropy {fmt(ext['conditions']['ACT_EGAMMA_CAL']['mean_logit_norm'])}/{fmt(ext['conditions']['ACT_EGAMMA_CAL']['mean_entropy'])}; FP32 {fmt(d['FP32']['mean_logit_norm'])}/{fmt(d['FP32']['mean_entropy'])}."]
receipt += ['- T4: sample- and model-specific evidence; no demonstrated causal damping or universal threshold.']
require(len(receipt)<=18,'receipt length')
(ROOT/'RECEIPT_W18A5C_COMPLETE.md').write_text('\n'.join(receipt)+'\n')
