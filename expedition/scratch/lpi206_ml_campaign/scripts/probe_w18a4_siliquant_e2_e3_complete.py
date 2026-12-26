"""W18-A4 cached, deterministic CPU reproduction of W18-A3.

Results are checkpointed as incomplete until every specified condition and
verification has completed. Wall times are printed, never included in JSON.
"""
import ast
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
    path = ROOT / 'w18a4_results.json'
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
    def __init__(self, model, data):
        self.model, self.data, self.cache, self.original_hidden = model, data, {}, p.hidden
        handles = []
        for layer_index in (6, 24, 27):
            def hook(module, args, kwargs, index=layer_index):
                self.cache[index] = (args[0].clone(), dict(kwargs))
            handles.append(model.model.layers[layer_index].register_forward_pre_hook(hook, with_kwargs=True))
        try:
            self.full = p.hidden(model, data)
        finally:
            for h in handles:
                h.remove()

    def run(self, start):
        if start == 0:
            return self.original_hidden(self.model, self.data)
        x, kwargs = self.cache[start]
        for layer in self.model.model.layers[start:]:
            x = layer(x, **kwargs)
        return self.model.model.norm(x)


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
    start = time.monotonic(); tc = Cache(model, test); ac = Cache(model, arith)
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
        return cache.run(selected[0])
    p.hidden = cached_hidden
    selected[0] = -1
    prose0, reference = p.test_scores(model, test)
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
        p.require(max(parity.values()) < 1e-5, ('cache mismatch', parity))
        checkpoint()
    # Compare every right-padded row with the independently evaluated unpadded row.
    max_diff = 0.0
    batched_last = ac.full[torch.arange(len(rows)), arith['attention_mask'].sum(1)-1]
    for i in range(len(rows)):
        n = int(arith['attention_mask'][i].sum())
        data = {k: v[i:i+1, :n] for k,v in arith.items()}
        unpadded = original_hidden(model, data)[0,-1]
        max_diff = max(max_diff, float((F.linear(unpadded, model.lm_head.weight)-F.linear(batched_last[i], model.lm_head.weight)).abs().max()))
    result['verification']['arithmetic_unbatched_logit_max_abs_diff'] = max_diff
    checkpoint()
    p.require(max_diff < 1e-5, ('batched vs unbatched logits', max_diff))
    selected[0] = None
    xrms = p.capture(model, cal)
    gram = model.model.embed_tokens.weight.T @ model.model.embed_tokens.weight
    gamma = model.model.norm.weight; gg = gamma[:,None]*gram*gamma[None,:]
    originals = {(i,k):getattr(layer.mlp,k).weight.detach().clone() for i,layer in enumerate(model.model.layers) for k in ('gate_proj','up_proj','down_proj')}
    def evaluate(start):
        selected[0] = start
        t,_ = p.test_scores(model,test,reference); t['delta_nll'] = t['test_nll']-prose0['test_nll']
        a,_ = p.arithmetic(model,arith,targets,panels,margins); t['arithmetic'] = a
        return t
    for group, defs in (('isolated', condition_defs()), ('E2', p.definitions())):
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
    for bits in (3,2):
        matrices,choices,diffs = p.clipped(originals[(27,'down_proj')],bits,gram,gg,xrms)
        counts = {key: round(val*70) for key,val in diffs.items()}
        counts['GAIN_EGAMMA_GRAM_vs_RAW_E_GRAM'] = sum(a!=b for a,b in zip(choices['GAIN_EGAMMA_GRAM'],choices['RAW_E_GRAM']))
        result['E3'][str(bits)] = {'alpha':choices,'difference_fraction':diffs,'difference_count':counts,'conditions':{}}
        try:
            for label,q in matrices.items():
                print(name,bits,label,file=sys.stderr,flush=True)
                w.copy_(q); result['E3'][str(bits)]['conditions'][label] = evaluate(27); checkpoint()
        finally:
            w.copy_(originals[(27,'down_proj')])
    p.hidden = original_hidden
    del model,originals,gram,gg,reference,tc,ac
    gc.collect()


def main():
    p.require(sys.flags.isolated and sys.dont_write_bytecode, 'requires -I -B')
    p.require(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'resource guard required')
    p.require(os.environ.get('CUDA_VISIBLE_DEVICES') == '' and os.environ.get('HF_HUB_OFFLINE') == '1', 'offline CPU required')
    p.require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))), 'bare assert')
    torch.set_num_threads(6); torch.use_deterministic_algorithms(True); torch.manual_seed(2101601)
    s = importlib.util.spec_from_file_location('w17', SCRIPT.with_name('probe_w17a_value27_brake_peel9.py'))
    w17 = importlib.util.module_from_spec(s); s.loader.exec_module(w17)
    p.require(torch.get_num_interop_threads() == 1, 'interop threads')
    STATE.update(status='INCOMPLETE',script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),test_passages=p.TEST,calibration_passages=p.CAL,alphas=p.ALPHAS,models={})
    checkpoint()
    with torch.inference_mode():
        for name in ('B','I'): run_model(name,w17.w14)
    STATE['status'] = 'COMPLETE'; checkpoint()

if __name__ == '__main__': main()
