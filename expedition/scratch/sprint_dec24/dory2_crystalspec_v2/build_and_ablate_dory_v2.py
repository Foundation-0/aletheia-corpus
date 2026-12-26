"""Offline Dory v2 experiment. Invoke through run_v2.sh for all CUDA work."""
from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
from pathlib import Path
import shutil
import sys
from types import SimpleNamespace

import torch as t
import torch.nn.functional as F
from safetensors.torch import load_file, save_file
from safetensors import safe_open
from transformers import AutoTokenizer

HERE = Path(__file__).resolve().parent
RELEASE = Path.home() / 'hf-releases'
A = RELEASE / 'dory2-4b-crystalspec-stage1b'
RAW = A.with_name(A.name + '-raw')
SCAFFOLD = RELEASE / 'dory2-4b-crystalspec-v2'
V = RELEASE / 'Dory-2.0-4B-CrystalSpec-v2'
BASE = Path.home() / '.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be'
ARCHIVE = HERE / 'V2_ABLATION_RESULTS.json'
RESULT = HERE / 'V2_SURGICAL_RESULTS.json'
EXPORT_REPORT = HERE / 'V2_SELECTED_EXPORT.json'
S = HERE.parent / 'dory2_stage1a'
sys.path[:0] = [str(SCAFFOLD), str(HERE.parent / 'ml7_door1b_dory'), str(S)]
import modeling_dory2 as runtime
import door1b_dory_close as door
from dory2_stream_diag import build_token_batches

BF = t.bfloat16
OUTER = [3, 6, 8, 10, 43, 51]
FORMS = ('wt2', 'c4', 'math', 'wt2_1024')
ANC = 'ANCESTOR_STAGE1B'
REF = 'BASE_BF16'
EQ = 'V2_EQ_RMS_GAUGE'
P8 = 'V2_PARETO_W8_GAUGE'
PINNED = {3, 6, 8}
LAM, FOLD, RELU = .60, .25, .15
CFG = json.loads((A/'config.json').read_text())
Q = CFG['crystalspec_quant_config']
PAYLOAD = 3049760000
GiB = 1 << 30


def check(value, why):
    if not value:
        raise RuntimeError(why)


def write(path, obj):
    tmp = path.with_suffix('.json.tmp')
    tmp.write_text(json.dumps(obj, indent=2, allow_nan=False) + '\n')
    tmp.replace(path)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def clear():
    gc.collect()
    t.cuda.synchronize()
    t.cuda.empty_cache()
    check(t.cuda.memory_allocated() == 0, f'GPU leak {t.cuda.memory_allocated()} B')


def projection(i, name):
    return f'model.layers.{i}.mixer.{name}_proj'


def plan(arm, dropped):
    w4, w8 = map(set, (Q['w4_modules'], Q['w8_modules']))
    allq = w4 | w8
    o = {k for k in allq if k.endswith(('.o_proj', '.out_proj'))}
    loop = {k for k in o if 14 <= int(k.split('.')[2]) <= 37}
    check(len(o) == 29 and len(loop) == 14 and len(loop & w4) == 9, 'O pins')
    w8.add(projection(39, 'v'))
    if arm == P8:
        check(not dropped, 'no demotions allowed')
        w8 |= o
        w8.update(projection(i, 'down') for i in (15, 17, 20, 22, 24))
        check(len(w8) == 101 and sum(k.endswith('.down_proj') for k in w8) == 16,
              'full W8 pins')
    else:
        check(arm == EQ and len(dropped) == 3 and set(dropped) == set(OUTER) - PINNED, 'outer pins')
        w8 -= {projection(i, 'down') for i in dropped}
        w8 |= loop
    check(w8 <= allq and all(projection(i, 'down') in w8 for i in PINNED), 'allocation')
    return allq - w8, w8


def damp(h):
    return h + LAM * h.mean()


def factors(h, alpha, relu=False):
    d = damp(h).double()
    return (d / d.median()).pow(-alpha/4 if relu else alpha/2).clamp(
        *(.65, 1.5) if relu else (.5, 2.))


def transform(layer, h, fold, relu):
    """Layer-local weights, diagonal moments in new coordinates, no in-place edits."""
    w, moments = dict(layer), dict(h)

    def scale(key, gain):
        w[key] = w[key].to(gain.dtype) * gain

    def input_fold(keys, norm, conditioned):
        s = factors(h[keys[0]], fold)
        scale(norm, 1/s)
        if conditioned:
            prefix = 'loop_conditioning.'
            for name in ('beta_head.weight', 'up_proj.weight'):
                scale(prefix + name, 1/s[:, None])
            scale(prefix + 'beta_head.bias', 1/s)
            scale(prefix + 'down_proj.weight', s)
        for key in keys:
            scale(key + '.weight', s)
            moments[key] = h[key] / s.square()

    if fold:
        inputs = [k for k in h if not k.endswith(('.o_proj', '.out_proj', '.down_proj'))]
        input_fold(inputs, 'norm.weight', 'loop_conditioning.beta_head.bias' in layer)
        if 'mixer.out_proj' in h:
            input_fold(['mixer.out_proj'], 'mixer.norm.weight', False)
    if relu and 'mixer.down_proj' in h:
        s = factors(h['mixer.down_proj'], relu, True)
        scale('mixer.up_proj.weight', s[:, None])
        scale('mixer.down_proj.weight', s.pow(-2))
        moments['mixer.down_proj'] = h['mixer.down_proj'] * s.pow(4)
    return w, moments


def l24_test(layer, h, x, cond, fold, relu):
    """Compare actual stored BF16 operands separately from the real-valued identity."""
    def evaluate(w, dtype):
        def linear(y, key):
            bias = w.get(key + '.bias')
            return F.linear(y, w[key + '.weight'].to(dtype),
                            None if bias is None else bias.to(dtype))
        def head(name):
            return linear(cond.to(dtype), 'loop_conditioning.' + name + '_head')
        z = x.to(dtype) * w['norm.weight'].to(dtype)
        z = z * (1 + head('gamma')) + head('beta')
        a = linear(cond.to(dtype), 'loop_conditioning.adapter_gate')
        z = z + linear(a * linear(z, 'loop_conditioning.down_proj'), 'loop_conditioning.up_proj')
        out = linear(F.relu(linear(z, 'mixer.up_proj')).square(), 'mixer.down_proj')
        return out * (1 + head('gate'))
    changed, _ = transform(layer, h, fold, relu)
    errors = {}
    for ty in (t.float64, BF):
        ref = evaluate(layer, ty)
        e = (ref - evaluate(changed, ty)).abs().max().item()
        errors[str(ty)] = e
        if ty is BF:
            errors['torch.bfloat16_rel'] = e / max(1.0, ref.abs().max().item())
    check(errors['torch.float64'] < 1e-12, f'broken similarity {errors}')
    errors['eligible'] = errors['torch.bfloat16_rel'] < 2e-2
    return errors


def quant(w, h, bits, floor):
    """One scale per row and 128 columns. Evaluate the stored half scales."""
    levels = (1 << (bits-1))-1
    x = w.float().reshape(w.size(0), -1, 128)
    peak = x.abs().amax(-1, keepdim=True) / levels
    hd = h.float().reshape(1, -1, 128)
    objective = damp(hd)
    best = t.full_like(peak, float('inf'))
    scale = t.zeros_like(peak)
    for f in range(100, floor-1, -2):
        s = (peak * (f/100)).half().float().clamp_min_(2**-24)
        diff = (x/s).round_().clamp_(-levels, levels).mul_(s).sub_(x)
        err = (diff.square_()*objective).sum(-1, keepdim=True)
        scale = t.where(err < best, s, scale)
        best = t.minimum(best, err)
    codes = (x/scale).round_().clamp_(-levels, levels)
    loss = ((codes * scale - x).square_()*hd).sum().item()
    check(math.isfinite(loss) and scale.min().item() > 0, 'invalid scale/loss')
    return codes.to(t.int8).view_as(w), scale.squeeze(-1).half(), loss


def data():
    tok, prompts = door.prompts()
    receipt = door.summary_data(SimpleNamespace(tok=tok, prompts=prompts))
    original = json.loads((HERE.parent/'ml7_door1b_dory/results_door1b_dory.json').read_text())['dataset']
    for key in ('cal_sha256','eval_sha256','gen_sha256','chat_sha256'):
        check(receipt[key] == original[key], 'changed input '+key)
    cal, blocks = door.split(tok)
    batch = build_token_batches(AutoTokenizer.from_pretrained(str(A), local_files_only=True,
                                 trust_remote_code=True), S/'cal_eval_corpora.json')
    ids = batch['eval_256']
    corpora = dict(zip(FORMS, (ids[:6], ids[6:12], ids[12:], batch['eval_long']), strict=True))
    check(sum(len(x)-1 for x in blocks) == 2679, 'EVAL_12 drift')
    # Preserve the native 128/256 sequence boundaries and weight each token equally.
    cal = (t.tensor(cal), batch['cal_256'])
    check([list(x.shape) for x in cal] == [[16,128],[12,256]], 'CAL_5120')
    def windows(rows):
        return {tuple(row[j:j+128]) for row in rows for j in range(len(row)-127)}
    held = windows([*blocks, *(x.tolist() for group in corpora.values() for x in group)])
    seen = set()
    for group in cal:
        chunks = windows(group.tolist())
        check(chunks.isdisjoint(held) and chunks.isdisjoint(seen), "calibration overlap")
        seen.update(chunks)
    return cal, corpora, [t.tensor(x).unsqueeze(0) for x in blocks]


def selftest():
    cal, corpora, blocks = data()
    check(sum(x.numel() for x in cal) == 5120 and len(blocks) == 12, 'token counts')
    for arm in (EQ, P8):
        w4, w8 = plan(arm, sorted(set(OUTER)-PINNED) if arm == EQ else [])
        check((len(w4),len(w8)+2) == ((151,81) if arm == EQ else (129,103)), 'module counts')
        check(sum(k.endswith('.down_proj') for k in w4) == (15 if arm == EQ else 7), 'W4 down count')
        check(all(cutoff(key,8,'eb') == 100 for key in w8), 'W8 clip')
        check(all(cutoff(key,4,'eb') == 90 for key in w4 if key.endswith('.down_proj')), 'W4 down')
        print(arm, len(w4), len(w8)+2)
    t.manual_seed(42)
    w = t.randn(128, 256)
    h = t.rand(256)
    check(t.equal(damp(h), h + .6*h.mean()), 'EB ridge')
    q8,s8,_ = quant(w,h,8,100)
    peak8 = (w.view(128,2,128).abs().amax(2)/127).half()
    check(t.equal(s8,peak8) and t.equal(q8,(w/peak8.float().repeat_interleave(128,1))
          .round().clamp(-127,127).to(t.int8)), 'W8 RTN')
    q, s, _ = quant(w, h, 4, 84)
    check(t.equal(runtime.unpack_w4_striped(runtime.pack_w4_striped(q,s)[0],128), q), 'pack')
    check(t.equal(quant(w,h,4,100)[0], (w / (w.view(128,2,128).abs().amax(2)/7).half()
            .float().repeat_interleave(128,1)).round().clamp(-7,7).to(t.int8)), 'RTN')
    prefix = 'model.layers.24.'
    layer = {}
    for path in [*BASE.glob('*.safetensors'), RAW/'adapter.safetensors']:
        with safe_open(path, framework='pt', device='cpu') as f:
            layer.update({k[len(prefix):]: f.get_tensor(k) for k in f.keys() if k.startswith(prefix)})
    h = {'mixer.up_proj':t.rand(3072), 'mixer.down_proj':t.rand(12288)}
    x, c = t.randn(4,3072).bfloat16(), t.randn(256).bfloat16()
    for a,b in [(0,0),(FOLD,RELU)]:
        errors = l24_test(layer,h,x,c,a,b)
        print('L24 synthetic moments', a,b,errors)
        if not (a or b):
            check(errors['eligible'], 'identity')
    print('CPU PASS', {k:list(v.shape) for k,v in corpora.items()}, sum(x.numel()-1 for x in blocks))


def source():
    weights = {}
    for file in sorted(BASE.glob('model-*.safetensors')):
        weights.update(load_file(file))
    adapter = load_file(RAW/'adapter.safetensors')
    check(len(adapter) == 405 and all(v.dtype == BF and v.shape == weights[k].shape
          for k,v in adapter.items()), 'adapter schema')
    check(sum(w.nbytes for w in weights.values()) == 8232405632, 'base size')
    return weights, weights | adapter


def model_for(cfg, weights, stream=False):
    with t.device('meta'):
        model = runtime.Dory2ForCausalLM(runtime.Dory2Config(**cfg))
    model.load_state_dict(weights, strict=True, assign=True)
    if not stream:
        return model.cuda().eval()

    # Keep only the repeated block on device. Restore other modules by
    # reassignment to the CPU file mappings after each use.
    def streamed(module):
        original = module.state_dict()
        module.register_forward_pre_hook(lambda m, args: (m.cuda(), None)[1])
        def restore(m, args, out):
            m.load_state_dict(original, assign=True, strict=True)
        module.register_forward_hook(restore)
    for name, child in model.model.named_children():
        if name == 'layers':
            for i, unit in enumerate(child):
                if 14 <= i < 38:
                    unit.cuda()
                else:
                    streamed(unit)
        elif name == 'embed_tokens':
            streamed(child)
        else:
            child.cuda()
    streamed(model.lm_head)
    return model.eval()


def calibrate(merged, cal):
    model = model_for(CFG | {'crystalspec_quant_config':None}, merged, True)
    sums, count, trace = {}, {}, {}
    def record(key):
        def hook(module, args):
            x = args[0].flatten(0,-2)
            sums[key] = sums.get(key, 0) + x.float().square().sum(0)
            count[key] = count.get(key, 0) + len(x)
        return hook
    for key,m in model.named_modules():
        if '.mixer.' in key and isinstance(m,t.nn.Linear):
            m.register_forward_pre_hook(record(key))
    def capture(module, args):
        x = args[0][0,:4].float()
        trace['x'] = (x * t.rsqrt(x.square().mean(-1,True)+module.eps)).bfloat16().cpu()
    model.model.layers[24].norm.register_forward_pre_hook(capture)
    for group in cal:
        for ids in group.split(4):
            model.model(ids.cuda(), num_loops=4)
    trace['cond'] = model.model.loop_conditions(4)[3].cpu()
    check(len(sums)==231 and all(n == (20480 if 14<=int(k.split('.')[2])<38 else 5120)
                               for k,n in count.items()), 'H coverage')
    return {k:(v/count[k]).cpu() for k,v in sums.items()}, trace


def evaluate(model, corpora, blocks, refs):
    ppl, preds, metrics = {}, {}, []
    reference = not refs
    for k in range(1,5):
        row, predictions = {}, []
        for name, ids in corpora.items():
            total, n = 0., 0
            for batch in ids.split(4):
                x = batch.cuda()
                hidden = model.model(x, num_loops=k)[0][:,:-1].reshape(-1,3072)
                labels = x[:,1:].reshape(-1)
                for y, target in zip(hidden.split(256), labels.split(256), strict=True):
                    logits = model.lm_head(y).float()
                    total += F.cross_entropy(logits,target,reduction='sum').item()
                    n += len(target)
                    if name != 'wt2_1024':
                        predictions.append(logits.argmax(-1).cpu())
                    del logits
            row[name] = math.exp(total/n)
        ppl[f'k{k}'] = row
        preds[k] = t.cat(predictions)
        print('k', k, row, flush=True)
    lengths = [ids.numel()-1 for ids in blocks]
    for i, ids in enumerate(blocks):
        x = ids.cuda()
        hidden = model.model(x[:,:-1],num_loops=4)[0][0]
        pieces = []
        for j,y in enumerate(hidden.split(128)):
            log = model.lm_head(y)
            base = None if reference else refs[i][j].cuda()
            metrics.append(door.metric(log,x[0,j*128+1:j*128+1+len(y)],base).cpu())
            if reference:
                pieces.append(log.cpu())
        if reference:
            refs.append(pieces)
    scores = door.summarize(t.cat(metrics),lengths)
    return dict(ppl=ppl, eval12=scores, k4_geomean=math.prod(ppl['k4'][x] for x in FORMS[:3])**(1/3),
                agreement_k1_k4=(preds[1]==preds[4]).float().mean().item(), agreement_tokens=len(preds[4]))


def local(w,h,i):
    prefix = f'model.layers.{i}.'
    def extract(d):
        return {k[len(prefix):]:v for k,v in d.items() if k.startswith(prefix)}
    return prefix, extract(w), extract(h)


def rank_outer(merged, h, down):
    # H_j = E[x_j^2] on the original down-projection input, so mean(H) = RMS(x)^2.
    scores = {}
    for i in OUTER:
        name = projection(i,'down')
        w = merged[name+'.weight'].cuda()
        hd = h[name].cuda()
        rms2 = hd.double().mean().item()
        check(math.isfinite(rms2) and rms2 > 0, 'invalid input moment')
        def loss(bits):
            return quant(w,hd,bits,cutoff(name,bits,down))[2]
        saved = loss(4)-loss(8)
        scores[i] = dict(saved=saved, rms_squared=rms2, normalized=saved/rms2)
    return scores


def cutoff(name,bits,down):
    check(down == 'eb' and bits in (4,8), 'unsupported quantizer')
    if bits == 8 or name.endswith(('.z_proj','.a_proj','.b_proj')):
        return 100
    return 90 if name.endswith('.down_proj') else 84


def build(weights, h, dropped, arm, down, fold, relu):
    w4,w8 = plan(arm,dropped)
    cfg = CFG | {'recurrent_kv_cache_mode':'last_loop',
                 'crystalspec_quant_config':dict(method='crystalspec_v2',group_size=128,
                  embed_w8=True,lm_head_w8=True,w4_modules=sorted(w4),w8_modules=sorted(w8))}
    sd = {}
    for k,w in weights.items():
        if k.startswith('model.layers.'):
            continue
        if k in ('lm_head.weight','model.embed_tokens.weight'):
            key = k[:-7]
            # Identical untouched g128 vocabulary tables for all arms.
            with safe_open(A/'model.safetensors',framework='pt') as f:
                for suffix in ('.q_weight','.scales'):
                    sd[key+suffix] = f.get_tensor(key+suffix)
        else:
            sd[k] = w.bfloat16()
    for i in range(52):
        prefix, layer, diag = local(weights,h,i)
        if fold or relu:
            layer, diag = transform(layer,diag,fold,relu)
        for key,w in layer.items():
            full = prefix+key
            mod = full.removesuffix('.weight')
            if mod not in w4|w8:
                sd[full] = w.float() if key in ('mixer.A_log','mixer.dt_bias') else w.bfloat16()
                continue
            bits = 4 if mod in w4 else 8
            hd = diag[key[:-7]].cuda()
            q,s,_ = quant(w.cuda(),hd,bits,cutoff(mod,bits,down))
            if bits==4:
                q,s = runtime.pack_w4_striped(q,s)
            sd[mod+('.w_striped' if bits==4 else '.q_weight')] = q.cpu()
            sd[mod+'.scales'] = s.cpu()
    size = sum(v.nbytes for v in sd.values())
    check(size == (PAYLOAD if arm == EQ else 3266815232), f'payload mismatch {size}')
    return sd, cfg, dict(payload_bytes=size, w4=len(w4), w8=len(w8)+2,
                         outer_demoted=dropped, down=down, fold=fold, relu=relu,
                         damping=LAM, w8_floor=100, w4_down_floor=90)


def references(report):
    prior = json.loads(ARCHIVE.read_text())
    files = [ARCHIVE]
    for name in (REF, ANC):
        path = HERE / (name+'.json')
        files.append(path)
        run = json.loads(path.read_text())
        row = prior['arms'][name]
        check(run['arm']==name and run['gpu']==prior['gpu']==report['gpu']
              and run['torch']==prior['torch']==report['torch']
              and run['payload_bytes']==row['payload_bytes'] and run['end_allocated_bytes']==0
              and row['eval12']['pooled']['tokens']==2679, 'reference mismatch')
        check(run.get('revision')==BASE.name if name==REF else run['sha256']==sha(A/'model.safetensors'),
              'reference revision')
        report['arms'][name] = row | dict(gen12=run['gen12'],long=run['long'],
            greedy_tps=run['telemetry']['phases']['greedy_k4']['tokens_per_second'])
    check(report['adapter_sha256']==prior['adapter_sha256'] and prior['snapshot']==BASE.name,
          'source drift')
    report['reference_sha256'] = {p.name:sha(p) for p in files}


def bf16_logits(base, blocks):
    # Archived scalar scores do not contain the distributions needed by door.metric.
    model = model_for(CFG | {'crystalspec_quant_config':None},base,True)
    refs = []
    for ids in blocks:
        x = model.model(ids[:,:-1].cuda(),num_loops=4)[0][0]
        refs.append([model.lm_head(y).cpu() for y in x.split(128)])
    return refs


def values(row):
    e = row['eval12']
    return dict(**row['ppl']['k4'], k4_geomean=row['k4_geomean'],
                **{p+'_nll':e[p]['nll'] for p in ('pooled','prose','stem')},
                pooled_kl=e['pooled']['kl'], top1=e['pooled']['top1'],
                gen12=row['gen12']['correct'], passkey=sum(x['hit'] for x in row['long'].values()),
                greedy_tps=row['greedy_tps'])


def compare(row,base,ancestor):
    actual = values(row)
    check(len(actual)==13 and all(math.isfinite(v) for v in actual.values()),'metrics')
    higher = {'top1','gen12','passkey','greedy_tps'}
    comparisons = {}
    for name,ref in [(REF,base),(ANC,ancestor)]:
        comparisons[name] = {k: 'tie' if actual[k]==v else
            'win' if (actual[k]>v)==(k in higher) else 'loss' for k,v in values(ref).items()}
    row['comparisons'] = comparisons
    return all(result=='win' for table in comparisons.values() for result in table.values())


@t.inference_mode()
def experiment(report):
    cal, corpora, blocks = data()
    base, merged = source()
    arms = report['arms']
    check(sha(A/'model.safetensors') == '439fdbb2e8a9ca90b71852d5be223aeb5bb6a39bd8c627ab75506f30ca64885a',
          'ancestor hash')
    check(sha(RAW/'mtp-w8.safetensors') == sha(A/'mtp4_sidecar_w8.safetensors'), 'sidecar')
    report.update(gpu=t.cuda.get_device_name(), torch=t.__version__,
                  calibration_tokens=sum(x.numel() for x in cal),
                  calibration_sha256=hashlib.sha256(b''.join(x.numpy().tobytes() for x in cal)).hexdigest(),eval_tokens=sum(x.numel()-1 for x in blocks),
                  adapter_sha256=sha(RAW/'adapter.safetensors'), snapshot=BASE.name,
                  eq_delta_bytes={'demoted':-56623104,'looped_out':42467328,'v39':14155776})
    # Check that both imported W8 tables really are the unadapted vocabulary.
    with safe_open(A/'model.safetensors',framework='pt',device='cpu') as f:
        for name in ('lm_head','model.embed_tokens'):
            q = f.get_tensor(name+'.q_weight')
            sc = f.get_tensor(name+'.scales')
            for offset,w in enumerate(merged[name+'.weight'].split(4096)):
                part = slice(offset*4096,(offset+1)*4096)
                q0,s0,_ = quant(w.cuda(),t.ones(w.size(1),device='cuda'),8,100)
                check(t.equal(q[part],q0.cpu()) and t.equal(sc[part],s0.cpu()), 'vocabulary drift')
                del q0,s0
            del q,sc
    print('Calibrating',flush=True)
    h, trace = calibrate(merged,cal)
    clear()
    report['calibration_peak_bytes'] = t.cuda.max_memory_allocated()
    check(report['calibration_peak_bytes']<=6*GiB,'calibration peak')
    _, sample, diag = local(merged,h,24)
    report['invariance'] = l24_test(sample,diag,trace['x'],trace['cond'],FOLD,RELU)
    check(report['invariance']['eligible'], 'BF16 invariance')
    scores = report['outer_saved_loss'] = rank_outer(merged,h,'eb')
    order = sorted(scores, key=lambda i:scores[i]['normalized'])
    report['normalized_order_low_first'] = order
    dropped = order[:3]
    check(set(order[3:]) == PINNED, 'normalized rank would demote a protected projection')
    print('normalized', scores, 'demote after pins', dropped, flush=True)
    references(report)
    write(RESULT,report)
    refs = bf16_logits(base,blocks)
    clear()
    # Reuse the exact verifier probes and the existing fast runtime for both arms.
    import verify_v2 as v
    tok = AutoTokenizer.from_pretrained(str(A), local_files_only=True, trust_remote_code=True)
    code, probe, _ = v.retrieval_inputs(tok)
    winner = None
    for name in (EQ,P8):
        t.cuda.reset_peak_memory_stats()
        sd,cfg,meta = build(merged,h,dropped if name==EQ else [],name,'eb',FOLD,RELU)
        meta.update(packing_peak_bytes=t.cuda.max_memory_allocated(),adapter_count=405)
        clear()
        print('Evaluating',name,meta,flush=True)
        t.cuda.reset_peak_memory_stats()
        model = model_for(cfg,sd)
        nv = v.Telemetry()
        try:
            with nv.phase('heldout'):
                row = arms[name] = evaluate(model,corpora,blocks,refs) | meta
            print(name,row['eval12']['pooled'],row['eval12']['stem'],flush=True)
            write(RESULT,report)
            cache = runtime.Dory2Cache
            ids = corpora['wt2'][:1,:64].cuda()
            row['greedy'] = v.timed_greedy(model,cache,ids,nv,64)[0,64:].tolist()
            row['greedy_tps'] = nv.phases['greedy_k4']['tokens_per_second']
            with nv.phase('passkey'):
                row['long'] = {m:v.passkey(model,tok,cache,m,code,probe)
                               for m in ('per_loop','last_loop')}
            write(RESULT,report)
            with nv.phase('gen12') as stats:
                row['gen12'] = v.gen12(model,tok,cache)
                stats['tokens'] = sum(x['tokens'] for x in row['gen12']['tasks'])
        finally:
            trace = nv.finish()
            write(HERE/(name+'_NVML.json'),trace)
        del ids,model
        clear()
        row['peak_bytes'] = t.cuda.max_memory_allocated()
        check(row['peak_bytes'] <= 4.2*GiB,'peak exceeded')
        row['dominates'] = compare(row,arms[REF],arms[ANC])
        print(name,row['comparisons'],flush=True)
        if winner is None and row['dominates']:
            winner = name
            chosen = sd,cfg,meta
        write(RESULT,report)
        del sd
    report.update(winner=winner,status='STILL_MIXED')
    if winner is None:
        return
    sd,cfg,meta = chosen
    check(V.resolve()==V and RELEASE.resolve()==RELEASE,'unsafe directory')
    V.mkdir()
    for file in SCAFFOLD.iterdir():
        check(file.is_file() and not file.is_symlink() and file.suffix!='.safetensors','unsafe scaffold')
        shutil.copyfile(file,V/file.name)
    path = V/'model.safetensors'
    save_file(sd,path)
    write(V/'config.json',cfg)
    shutil.copyfile(RAW/'mtp-w8.safetensors',V/'mtp4_sidecar_w8.safetensors')
    manifest = meta | dict(arm=winner,adapter_sha256=report['adapter_sha256'],
                 model_sha256=sha(path),file_bytes=path.stat().st_size,eq_bytes=arms[EQ]['payload_bytes'],
                 sidecar_sha256=sha(RAW/'mtp-w8.safetensors'),group_size=128)
    write(V/'quant_manifest.json',manifest)
    report.update(manifest=manifest,status='AWAITING_VERIFICATION')


def init_gpu():
    t.cuda.set_device(0)
    check('RTX 3080' in t.cuda.get_device_name(), 'wrong GPU')
    t.cuda.set_per_process_memory_fraction(6*GiB/t.cuda.get_device_properties(0).total_memory)
    t.manual_seed(319)


@t.inference_mode()
def export_selected():
    """Rebuild the approved Pareto arm and stage it for independent loading."""
    check(not V.exists() and V.resolve() == V, 'release directory already exists or is unsafe')
    prior = json.loads(RESULT.read_text())
    selected = prior['arms'][P8]
    check(all(selected[k] == v for k, v in dict(payload_bytes=3266815232,
          adapter_count=405, fold=FOLD, relu=RELU, damping=LAM,
          w8_floor=100, w4_down_floor=90).items()), 'selected recipe drift')
    report = {'status':'INCOMPLETE', 'winner':P8, 'arms':{P8:selected},
              'gpu':t.cuda.get_device_name(), 'torch':t.__version__,
              'adapter_sha256':sha(RAW/'adapter.safetensors'), 'snapshot':BASE.name}
    references(report)
    cal, _, _ = data()
    check(hashlib.sha256(b''.join(x.numpy().tobytes() for x in cal)).hexdigest()
          == prior['calibration_sha256'], 'calibration drift')
    _, merged = source()
    print('Calibrating the selected release', flush=True)
    moments, trace = calibrate(merged, cal)
    clear()
    _, sample, diag = local(merged, moments, 24)
    check(l24_test(sample, diag, trace['x'], trace['cond'], FOLD, RELU)['eligible'],
          'BF16 invariance')
    print('Packing', P8, flush=True)
    sd, cfg, meta = build(merged, moments, [], P8, 'eb', FOLD, RELU)
    del merged
    clear()
    scaffold = sorted(SCAFFOLD.iterdir())
    check(all(file.is_file() and not file.is_symlink()
              and file.suffix not in {'.safetensors', '.pyc'} for file in scaffold),
          'unsafe scaffold')
    sidecar = RAW/'mtp-w8.safetensors'
    sidecar_sha = sha(sidecar)
    check(sidecar_sha == sha(A/'mtp4_sidecar_w8.safetensors'), 'sidecar drift')
    V.mkdir()
    for file in scaffold:
        shutil.copyfile(file, V/file.name)
    path = V/'model.safetensors'
    temp = V/'model.safetensors.tmp'
    try:
        save_file(sd, temp)
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)
    del sd
    write(V/'config.json', cfg)
    shutil.copyfile(sidecar, V/'mtp4_sidecar_w8.safetensors')
    manifest = meta | dict(arm=P8, adapter_count=405, adapter_sha256=report['adapter_sha256'],
                           model_sha256=sha(path), file_bytes=path.stat().st_size,
                           sidecar_sha256=sidecar_sha, group_size=128)
    write(V/'quant_manifest.json', manifest)
    report.update(manifest=manifest, status='AWAITING_VERIFICATION',
                  end_allocated_bytes=t.cuda.memory_allocated())
    write(EXPORT_REPORT, report)
    print('EXPORTED', manifest, 'allocated_bytes', report['end_allocated_bytes'], flush=True)


if __name__ == '__main__':
    sys.modules['build_and_ablate_dory_v2'] = sys.modules[__name__]
    sys.path.insert(0,str(HERE))
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--cpu-selftest', action='store_true')
    mode.add_argument('--export-selected', choices=(P8,))
    args = parser.parse_args()
    if args.cpu_selftest:
        selftest()
    elif args.export_selected:
        init_gpu()
        export_selected()
    else:
        init_gpu()
        report = {'status':'INCOMPLETE','arms':{}}
        experiment(report)
        clear()
        report['end_allocated_bytes'] = t.cuda.memory_allocated()
        write(RESULT,report)
        print(report['status'],report.get('winner'),report['end_allocated_bytes'])
