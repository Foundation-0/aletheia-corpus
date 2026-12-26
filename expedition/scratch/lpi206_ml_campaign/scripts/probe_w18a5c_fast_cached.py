"""W18-A5C cached deterministic CPU suite.

Results are checkpointed as incomplete until every specified condition and
verification has completed. Wall times are printed, never included in JSON.
"""
import ast
import argparse
import copy
import itertools
import math
import gc
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import time

os.environ.update(MKL_CBWR='COMPATIBLE', MKL_DYNAMIC='FALSE', OMP_DYNAMIC='FALSE',
                  OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='6', MKL_NUM_THREADS='6')
import torch
import torch.nn.functional as F

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent.parent
spec = importlib.util.spec_from_file_location('w18a3', SCRIPT.with_name('probe_w18a3_siliquant_e2_e3_full.py'))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
STATE = {}


def checkpoint():
    path = OUTPUT
    tmp = path.with_suffix('.json.tmp')
    tmp.write_text(json.dumps(STATE, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n')
    tmp.replace(path)


def condition_defs():
    iso = []
    for bits in (3, 2):
        for gate, value in ((bits, None), (None, bits)):
            g = str(gate) if gate else 'FP32'
            v = str(value) if value else 'FP32'
            iso.append((f'ISO_L24_27_G{g}_V{v}', {i: (gate, value, None) for i in range(24, 28)}))
    return iso


class Cache:
    def __init__(self, model, data, batch_size, arithmetic=False):
        self.model, self.data, self.arithmetic = model, data, arithmetic
        self.parts = []
        for offset in range(0, len(data['input_ids']), batch_size):
            part = {k: v[offset:offset+batch_size] for k, v in data.items()}
            saved = {}
            handles = []
            for layer_index in (24, 27):
                def hook(module, args, kwargs, index=layer_index):
                    saved[index] = (args[0].clone(), dict(kwargs))
                handles.append(model.model.layers[layer_index].register_forward_pre_hook(hook, with_kwargs=True))
            def residual_hook(module, args):
                saved['residual'] = args[0].clone()
            def activation_hook(module, args):
                saved['activation'] = args[0].clone()
            last = model.model.layers[27]
            handles.append(last.post_attention_layernorm.register_forward_pre_hook(residual_hook))
            handles.append(last.mlp.down_proj.register_forward_pre_hook(activation_hook))
            norm = model.model.norm
            try:
                if arithmetic:
                    model.model.norm = torch.nn.Identity()
                full = p.hidden(model, part)
            finally:
                model.model.norm = norm
                for handle in handles: handle.remove()
            if arithmetic:
                full = self.scored_norm(full, part)
            self.parts.append((part, saved, full))
        self.full = torch.cat([part[2] for part in self.parts])

    def scored_norm(self, x, part):
        if not self.arithmetic:
            return self.model.model.norm(x)
        idx = torch.arange(len(x))
        positions = part['attention_mask'].sum(1) - 1
        scored = self.model.model.norm(x[idx, positions])
        result = torch.zeros_like(x)
        result[idx, positions] = scored
        return result

    def down_only(self):
        outputs = []
        down = self.model.model.layers[27].mlp.down_proj
        for part, saved, _ in self.parts:
            outputs.append(self.scored_norm(saved['residual'] + down(saved['activation']), part))
        return torch.cat(outputs)

    def run(self, start):
        outputs = []
        for part, saved, full in self.parts:
            x, kwargs = saved[start]
            for layer in self.model.model.layers[start:]:
                x = layer(x, **kwargs)
            outputs.append(self.scored_norm(x, part))
        return torch.cat(outputs)


def max_logits_diff(a, b, weight):
    x = a.reshape(-1, a.shape[-1]); y = b.reshape(-1, b.shape[-1])
    maximum = 0.0
    for start in range(0, len(x), 32):
        za = F.linear(x[start:start+32], weight)
        zb = F.linear(y[start:start+32], weight)
        maximum = max(maximum, float((za-zb).abs().max()))
    return maximum


def run_model(name, w14):
    print('load', name, file=sys.stderr, flush=True)
    tok = p.AutoTokenizer.from_pretrained(p.PATHS[name], local_files_only=True)
    tok.padding_side = 'right'; tok.pad_token = tok.eos_token
    model = p.AutoModelForCausalLM.from_pretrained(p.PATHS[name], local_files_only=True, dtype=torch.float32, attn_implementation='eager').eval()
    p.require(len(model.model.layers) == 28, 'layer count')
    test = p.batch(tok, p.TEST); cal = p.batch(tok, p.CAL)
    texts = w14.prompts(); rows = texts['D'] + texts['W']
    p.require(len(rows) == 142, 'arithmetic panel')
    y = w14.p.Y; words = w14.p.WORDS
    digit_ids = [tok.encode(str(k), add_special_tokens=False)[0] for k in range(10)]
    word_ids = [tok.encode(' '+word, add_special_tokens=False)[0] for word in words]
    targets = torch.tensor([digit_ids[int(v)] for v in y] + [word_ids[int(v)] for v in y])
    for i, row in enumerate(rows):
        suffix = str(int(y[i % 71])) if i < 71 else ' '+words[int(y[i % 71])]
        p.require(tok.encode(row+suffix, add_special_tokens=False) == tok.encode(row, add_special_tokens=False)+[int(targets[i])], ('suffix', i))
    arith = p.batch(tok, rows)
    panels = {'D_ADD':slice(0,36), 'D_SUB':slice(36,71), 'W_ADD':slice(71,107), 'W_SUB':slice(107,142)}
    start = time.monotonic(); tc = Cache(model, test, 12); ac = Cache(model, arith, 32, arithmetic=True)
    print(name, 'FP32 full prose+arithmetic seconds', round(time.monotonic()-start, 3), file=sys.stderr, flush=True)
    original_hidden = p.hidden
    cache_map = {id(test): tc, id(arith): ac}
    selected = [None]
    def cached_hidden(m, data):
        cache = cache_map.get(id(data))
        if cache is None or selected[0] is None:
            return original_hidden(m, data)
        if selected[0] == -1:
            return cache.full
        if selected[0] == 28:
            return cache.down_only()
        return cache.run(selected[0])
    p.hidden = cached_hidden
    selected[0] = -1
    prose0, reference = score_with_diagnostics(model, test)
    arith0, margins = p.arithmetic(model, arith, targets, panels)
    prose0.update(test_kl_nats=0., test_top1_agree=1., delta_nll=0.)
    result = {'FP32':dict(**prose0, arithmetic=arith0), 'verification':{}, 'isolated':{}, 'E2':{}, 'E3':{}}
    STATE['models'][name] = result; checkpoint()
    for ix in (24, 27):
        parity = {}
        for tag, cache in (('prose', tc), ('arithmetic', ac)):
            cached = cache.run(ix)
            parity[tag+'_hidden_max_abs_diff'] = float((cached-cache.full).abs().max())
            # Last-token logits are the full arithmetic output. Prose includes all positions.
            if tag == 'arithmetic':
                positions = arith['attention_mask'].sum(1)-1; idx = torch.arange(len(positions))
                a, b = cached[idx, positions], cache.full[idx, positions]
            else:
                a, b = cached, cache.full
            parity[tag+'_logits_max_abs_diff'] = max_logits_diff(a, b, model.lm_head.weight)
        result['verification']['cache_from_'+str(ix-1)] = parity
        p.require(max(parity.values()) == 0.0, ('cache mismatch', parity))
        checkpoint()
    for tag, cache in (('prose', tc), ('arithmetic', ac)):
        fast = cache.down_only()
        full = cache.run(27)
        diff = float((fast-full).abs().max())
        result['verification'][tag+'_down_shortcut_hidden_max_abs_diff'] = diff
        p.require(diff < 1e-6, ('down shortcut mismatch', tag, diff))
    checkpoint()
    selected[0] = None
    xrms = p.capture(model, cal)
    gram = model.model.embed_tokens.weight.T @ model.model.embed_tokens.weight
    gamma = model.model.norm.weight; gg = gamma[:,None]*gram*gamma[None,:]
    originals = {(i,k):getattr(model.model.layers[i].mlp,k).weight.detach().clone() for i in range(24,28) for k in ('gate_proj','up_proj')}
    originals[(27,'down_proj')] = model.model.layers[27].mlp.down_proj.weight.detach().clone()
    def evaluate(start):
        selected[0] = start
        t,_ = score_with_diagnostics(model,test,reference); t['delta_nll'] = t['test_nll']-prose0['test_nll']
        a,_ = p.arithmetic(model,arith,targets,panels,margins); t['arithmetic'] = a
        return t
    for group, defs in (('isolated', condition_defs()), ('E2', p.definitions()[:8])):
        for label, allocation in defs:
            print(name, label, file=sys.stderr, flush=True)
            changed = []
            try:
                for i,(g,v,d) in allocation.items():
                    for key,bits in (('gate_proj',g),('up_proj',v),('down_proj',d)):
                        if bits is not None:
                            w = getattr(model.model.layers[i].mlp,key).weight
                            w.copy_(p.quant(originals[(i,key)],bits)); changed.append((i,key))
                first = min(allocation)
                result[group][label] = evaluate(24 if first==24 else 6 if first==6 else 0)
                checkpoint()
            finally:
                for i,key in changed: getattr(model.model.layers[i].mlp,key).weight.copy_(originals[(i,key)])
    w = model.model.layers[27].mlp.down_proj.weight
    grids = {'legacy': tuple(p.ALPHAS), 'extended': tuple(round(.35 + .05*i, 2) for i in range(14))}
    evaluated = {}
    checked_quantized_shortcut = False
    for grid_name, grid in grids.items():
        result.setdefault('grids', {})[grid_name] = {}
        for bits in ((2,) if grid_name == 'extended' else (3, 2)):
            matrices, choices = clipped_fast(originals[(27,'down_proj')], bits, gram, gg, xrms, grid)
            names = list(choices)
            counts = {a+'_vs_'+b: sum(x != y for x,y in zip(choices[a],choices[b])) for a,b in itertools.combinations(names, 2)}
            item = {'grid': list(grid), 'alpha': choices, 'difference_count': counts, 'mean_alpha': {k:sum(v)/len(v) for k,v in choices.items()}, 'conditions': {}}
            result['grids'][grid_name][str(bits)] = item
            try:
                for label, q in matrices.items():
                    identity = (bits, tuple(choices[label]))
                    if identity in evaluated:
                        other_grid, other_label, values = evaluated[identity]
                        values = copy.deepcopy(values)
                        values['identical_alpha_to'] = other_grid + ':' + other_label
                    else:
                        print(name, grid_name, bits, label, file=sys.stderr, flush=True)
                        w.copy_(q)
                        if not checked_quantized_shortcut:
                            for tag, cache in (('prose', tc), ('arithmetic', ac)):
                                fast = cache.down_only()
                                full = cache.run(27)
                                diff = float((fast-full).abs().max())
                                result['verification'][tag+'_quantized_down_shortcut_hidden_max_abs_diff'] = diff
                                p.require(diff < 1e-6, ('quantized down shortcut mismatch', tag, diff))
                            checked_quantized_shortcut = True
                        values = evaluate(28)
                        evaluated[identity] = (grid_name, label, copy.deepcopy(values))
                    item['conditions'][label] = values
                    checkpoint()
            finally:
                w.copy_(originals[(27,'down_proj')])
    result['E3'] = result['grids']['legacy']
    p.hidden = original_hidden
    del model,originals,gram,gg,reference,tc,ac
    gc.collect()


def score_with_diagnostics(model, data, ref=None):
    h = p.hidden(model, data)
    mask = data['attention_mask'][:,:-1].bool() & data['attention_mask'][:,1:].bool()
    h = h[:,:-1][mask]; labels = data['input_ids'][:,1:][mask]
    logps=[]; nll=0.; kl=0.; agree=0; n=len(labels)
    norm=0.; entropy=0.; top=0.
    for start in range(0,n,32):
        logits=F.linear(h[start:start+32],model.lm_head.weight).float()
        lp=F.log_softmax(logits,dim=-1); prob=lp.exp()
        norm += float(logits.norm(dim=-1).double().sum())
        entropy += float((-(prob*lp).sum(-1)).double().sum())
        top += float(prob.max(-1).values.double().sum())
        idx=labels[start:start+32]
        nll+=float(-lp.gather(1,idx[:,None]).double().sum())
        if ref is None: logps.append(lp)
        else:
            rp=ref[start:start+len(lp)]
            kl+=float((rp.exp()*(rp-lp)).double().sum())
            agree+=int((rp.argmax(-1)==lp.argmax(-1)).sum())
    nll/=n
    result=dict(test_nll=nll,test_ppl=math.exp(nll),positions=n,mean_logit_norm=norm/n,mean_entropy=entropy/n,mean_top1_probability=top/n)
    if ref is None: return result,torch.cat(logps)
    result.update(test_kl_nats=kl/n,test_top1_agree=agree/n)
    return result,None


def clipped_fast(down, bits, gram, gain, xrms, alphas):
    names=('RTN_MAX','FROB_MSE','RAW_E_GRAM','GAIN_EGAMMA_GRAM','ACT_EGAMMA_CAL')
    p.require(down.ndim == 2 and down.shape[1] == 8960 and down.shape[0] == gram.shape[0] == gain.shape[0], ('unexpected down shape', down.shape))
    chosen={k:[] for k in names}; matrices={k:torch.empty_like(down) for k in names}
    for b in range(70):
        original=down[:,b*128:(b+1)*128].contiguous()
        candidates=[p.quant(original,bits,a) for a in alphas]
        d=torch.stack([original-q for q in candidates])
        raw=torch.matmul(gram,d); weighted=torch.matmul(gain,d)
        losses=torch.stack((d.square().sum((1,2)),(d*raw).sum((1,2)),(d*weighted).sum((1,2)),((d*weighted)*xrms[b*128:(b+1)*128].square()).sum((1,2))),dim=1)
        for j,name in enumerate(names):
            k=alphas.index(1.0) if j==0 and 1.0 in alphas else (len(alphas)-1 if j==0 else int(losses[:,j-1].argmin()))
            chosen[name].append(alphas[k]); matrices[name][:,b*128:(b+1)*128].copy_(candidates[k])
    return matrices,chosen

def main():
    p.require(sys.flags.isolated and sys.dont_write_bytecode, 'requires -I -B')
    p.require(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'resource guard required')
    p.require(os.environ.get('CUDA_VISIBLE_DEVICES') == '' and os.environ.get('HF_HUB_OFFLINE') == '1', 'offline CPU required')
    p.require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))), 'bare assert')
    torch.set_num_threads(6); torch.use_deterministic_algorithms(True); torch.manual_seed(2101601)
    s = importlib.util.spec_from_file_location('w17', SCRIPT.with_name('probe_w17a_value27_brake_peel9.py'))
    w17 = importlib.util.module_from_spec(s); s.loader.exec_module(w17)
    p.require(torch.get_num_interop_threads() == 1, 'interop threads')
    global OUTPUT
    parser = argparse.ArgumentParser()
    parser.add_argument('--model', choices=('B','I'), required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    OUTPUT = args.out
    STATE.update(status='INCOMPLETE',script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),test_passages=p.TEST,calibration_passages=p.CAL,alphas=p.ALPHAS,models={})
    checkpoint()
    with torch.inference_mode():
        run_model(args.model,w17.w14)
    STATE['status'] = 'COMPLETE'; checkpoint()

if __name__ == '__main__': main()
