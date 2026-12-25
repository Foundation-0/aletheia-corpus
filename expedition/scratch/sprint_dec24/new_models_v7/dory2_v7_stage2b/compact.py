"""In-memory Stage 2B codecs and strictly held-out, four-loop quality evaluation."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import random
import struct

import torch
from torch import nn
from codec import Packed
from safetensors import safe_open
from configuration_dory2 import Dory2Config
from modeling_dory2 import Dory2ForCausalLM
from quantize_dory2_v7_sq4_a3 import ppl, leakage


def measure(model, windows, dev):
    scores = {}
    for name, ids in windows.items():
        scores[name] = ppl(model, ids, dev)
        print(name, scores[name], flush=True)
    return scores


def quality(arm, base, bf, dev, tasks, wt, tok):
    windows = dict(wt2_256=wt[:256], wt2_512=wt[:512], wt2_1024=wt[2048:3072], **tasks)
    if arm == 'reference':
        from dory2_quant_and_bench import load_quantized_model_native_gpu
        model = load_quantized_model_native_gpu(base, dev)
        size = (base/'model.safetensors').stat().st_size
        return dict(ppl=measure(model, windows, dev), serialized_bytes=size,
                    payload_gib=size/2**30, sidecar_bytes=(base/'mtp4_sidecar_w8.safetensors').stat().st_size)
    return candidate(arm, bf, dev, windows, wt, tok)


def c4(tok, windows):
    path = next((Path.home()/'.cache/huggingface/hub/datasets--allenai--c4/snapshots').glob('*/en/c4-validation.00000-of-00008.json.gz'))
    def spans(ids):
        return {tuple(ids[i:i+16]) for i in range(len(ids)-15)}
    held = set().union(*(spans(x) for x in windows.values()))
    rng = random.Random(353)
    seen, seqs = set(), []
    with gzip.open(path, 'rt') as stream:
        for line in stream:
            ids = tok(json.loads(line)['text'], add_special_tokens=False)['input_ids']
            if len(ids) < 128:
                continue
            start = rng.randrange(len(ids)-127)
            row = ids[start:start+128]
            if spans(row) & held or tuple(row) in seen:
                continue
            seqs.append(row)
            seen.add(tuple(row))
            if len(seqs) == 64:
                break
    if len(seqs) != 64:
        raise ValueError('insufficient disjoint C4 data')
    return seqs, dict(source=str(path), sequences=64, length=128, seed=353, shared_16grams=0,
                      ids_sha256=hashlib.sha256(json.dumps(seqs).encode()).hexdigest())


def shell(bf):
    config = Dory2Config.from_pretrained(str(bf), local_files_only=True)
    with torch.device('meta'):
        model = Dory2ForCausalLM(config)
    return model.eval()


def tensors(bf):
    for path in sorted(bf.glob('*.safetensors')):
        with safe_open(str(path), framework='pt', device='cpu') as f:
            for name in f.keys():
                yield name, f.get_tensor(name)


def calibrate(bf, dev, tok, windows):
    rows, info = c4(tok, windows)
    model = shell(bf)
    for key, w in tensors(bf):
        if key == 'lm_head.weight':
            continue
        prefix, attr = key.rsplit('.', 1)
        if prefix != 'model.embed_tokens':
            w = w.to(dev)
        setattr(model.get_submodule(prefix), attr, nn.Parameter(w, requires_grad=False))
    sums, counts, zeros = {}, Counter(), []
    def collect(name):
        def hook(mod, args):
            x = args[0].flatten(0,-2) if args[0].ndim > 1 else args[0][None]
            sq = x.float().square().sum(0)
            if name in sums:
                sums[name].add_(sq)
            else:
                sums[name] = sq
            counts[name] += x.shape[0]
            if name.endswith('.mixer.down_proj'):
                zeros.append((x == 0).float().mean())
        return hook
    for name, mod in model.named_modules():
        if isinstance(mod, nn.Linear) and name != 'lm_head':
            mod.register_forward_pre_hook(collect(name))
    for batch in torch.tensor(rows).split(4):
        x = model.model.embed_tokens(batch).to(dev)
        model.model(inputs_embeds=x, num_loops=4)
    rms = {key:(v/counts[key]).sqrt() for key,v in sums.items()}
    info.update(relusq_zero_fraction=torch.stack(zeros).mean().item(), modules=len(rms),
                outer_rows=counts['model.layers.0.mixer.q_proj'], recurrent_rows=counts['model.layers.14.mixer.q_proj'] if 'model.layers.14.mixer.q_proj' in counts else max(counts.values()))
    if not torch.cat(list(rms.values())).isfinite().all():
        raise ValueError('nonfinite RMS')
    print(info, flush=True)
    return rms, info


def serialize(model):
    """Hash an exact safetensors stream, including the padded header, without writing weights."""
    state = sorted(model.state_dict().items())
    types = {torch.float32:'F32',torch.bfloat16:'BF16',torch.float16:'F16',
             torch.uint8:'U8',torch.int8:'I8'}
    index, size, ledger = {}, 0, Counter()
    for key, t in state:
        index[key] = dict(dtype=types[t.dtype], shape=list(t.shape), data_offsets=[size,size+t.nbytes])
        size += t.nbytes
        ledger[types[t.dtype]] += t.nbytes
    header = json.dumps(index, separators=(',',':')).encode()
    header += b' '*(-len(header)%8)
    sha = hashlib.sha256(struct.pack('<Q', len(header))+header)
    for _, t in state:
        for part in t.contiguous().view(torch.uint8).flatten().split(32<<20):
            sha.update(part.cpu().numpy())
    n = size+8+len(header)
    return dict(serialized_bytes=n, payload_gib=n/2**30, serialized_sha256=sha.hexdigest(),
                tensor_bytes=ledger, header_bytes=n-size)


def build(bf, dev, arm, rms, alpha):
    model = shell(bf)
    expected = set(model.state_dict())
    cfg = model.config
    counts, pinned = Counter(), 0
    for key, cpu in tensors(bf):
        expected.remove(key)
        prefix, attr = key.rsplit('.',1)
        mod = model.get_submodule(prefix)
        w = cpu.to(dev)
        if isinstance(mod,nn.Linear) and attr == 'weight':
            parent, child = prefix.rsplit('.',1) if '.' in prefix else ('',prefix)
            mixer = '.mixer.' in prefix
            head = prefix == 'lm_head'
            rec = mixer and cfg.n_input_layers <= int(prefix.split('.')[2]) < cfg.n_input_layers+cfg.n_recurrent_layers
            protect = (arm.startswith('Q3') or arm == 'recurrent') and (not mixer or (arm == 'recurrent' and rec))
            bits = 8 if protect or head else 4
            group = w.shape[1] if head else 64 if arm.startswith('Q2') and mixer and child not in ('up_proj','down_proj') else 128
            s = None
            if bits == 4 and alpha:
                v = rms[prefix]
                s = torch.where(v>0, v.pow(alpha), 1.)
            new = Packed(w, s, bits, group, arm=='Q1', mixer)
            if mod.bias is not None and not mod.bias.is_meta:
                new.bias = mod.bias
            setattr(model.get_submodule(parent), child, new)
            kind = 'head' if head else ('recurrent' if rec else 'outer') if mixer else 'machinery'
            counts[f'{kind}_w{bits}_g{group}'] += cpu.numel()
        else:
            if 'A_log' in key or 'dt_bias' in key or 'norm' in key:
                w = w.float()
            if 'embed_tokens' not in key:
                pinned += w.nbytes
            setattr(mod, attr, nn.Parameter(w,requires_grad=False))
        del w
    if expected or any(t.is_meta for t in model.state_dict().values()):
        raise RuntimeError('incomplete weights')
    return model.eval(), dict(parameters=counts, pin_bytes=pinned)


def candidate(arm, bf, dev, windows, wt, tok):
    alpha = 0 if arm=='Q1' else .75 if arm.endswith('75') else .5
    rms, info = calibrate(bf, dev, tok, windows) if alpha else ({}, None)
    torch.cuda.empty_cache()
    model, meta = build(bf, dev, arm, rms, alpha)
    meta.update(serialize(model), calibration=info, alpha=alpha)
    print(meta, flush=True)
    meta['ppl'] = measure(model, windows, dev)
    for mod in model.modules():
        if isinstance(mod, Packed):
            mod.a3 = True
    meta['a3_ppl'] = measure(model, windows, dev)
    meta['a3_delta'] = {k:v-meta['ppl'][k] for k,v in meta['a3_ppl'].items()}
    meta['prefix_logit_bit_mismatches'] = leakage(model, wt, dev)
    return meta
