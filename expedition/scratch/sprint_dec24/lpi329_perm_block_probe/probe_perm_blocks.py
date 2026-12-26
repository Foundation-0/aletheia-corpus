"""LPI-329. Run with -I -B and HF_HUB_OFFLINE=1. See run.sh for guard and phases."""
import argparse
import ctypes as ct
import gc
import hashlib
import json
import os
from pathlib import Path
import random
import time

import numpy as np
import torch
import torch.nn.functional as F
from safetensors import safe_open
from safetensors.torch import save_file

ROOT = Path(__file__).resolve().parent
MAN = ROOT.parent / 'crystalline_context_s1/manifest_b.json'
CACHE = ROOT / '.harvest'
MODEL = Path.home()/'.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323/model.safetensors'
WEIGHT = 'a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796'
SOURCE = 'afad53febf8ec0b6d1fc817f1fc36052d1bf88e25444041368e2c7e0bc191fd4'
LAYERS = (1, 2, 6, 9, 13, 18, 24)
D, T, N, C, H = 32, 255, 8160, 8960, 1536
SEED = 329
SIZES = (256, 128, 64)
DEVICE = 'cuda'


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def dump(path, obj):
    temp = path.with_suffix('.tmp')
    temp.write_text(json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False)+'\n')
    temp.replace(path)


def inputs():
    check(digest(MAN) == SOURCE, 'manifest')
    m = json.loads(MAN.read_bytes())
    check(MODEL.resolve().name == m['model']['weight_blob'] and
          MODEL.parent.name == m['model']['revision'], 'model')
    docs = m['c4']['docs_b']
    ids = random.Random(SEED).sample(range(len(docs)), 2*D)
    tok = [docs[i]['tokens'][:256] for i in ids]
    check(len({tuple(x) for x in tok}) == len({docs[i]['host_sha256'] for i in ids})
          == 64 and all(len(x) == 256 for x in tok), 'split')
    return torch.tensor(tok), dict(seed=SEED, layers=LAYERS, fit=ids[:D], eval=ids[D:],
        t_first=1, t_last=255, tokens_per_split=N, model=m['model'],
        manifest_sha256=SOURCE, weights_sha256=WEIGHT, precision='float32', tf32=False)


class Thermal:
    """Synchronize small work units, sample NVML and cool before the next launch."""
    def __init__(self):
        self.lib = ct.CDLL('libnvidia-ml.so.1')
        self.dev = ct.c_void_p()
        check(self.lib.nvmlInit_v2() == 0 and
              self.lib.nvmlDeviceGetHandleByIndex_v2(0, ct.byref(self.dev)) == 0, 'NVML')
        self.temps = []
        self.begin = time.monotonic()
        self.deadline = self.begin + 215
        self.poll()

    def poll(self):
        x = ct.c_uint()
        check(self.lib.nvmlDeviceGetTemperature(self.dev, 0, ct.byref(x)) == 0, 'sensor')
        self.temps.append(x.value)
        check(0 < x.value < 70 and time.monotonic() < self.deadline, 'thermal/time limit')
        return x.value

    def pace(self):
        torch.cuda.synchronize()
        while self.poll() >= 64:
            time.sleep(.18)

    def finish(self):
        gc.collect()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        self.poll()
        allocated = torch.cuda.memory_allocated()
        check(allocated == 0, 'live allocations')
        return dict(samples=len(self.temps), peak_c=max(self.temps), allocated_bytes=allocated,
                    seconds=time.monotonic()-self.begin, peak_bytes=torch.cuda.max_memory_allocated())


def norm(x, w):
    return x * torch.rsqrt(x.square().mean(-1, keepdim=True)+1e-6)*w


def forward_layer(f, i, x, cos, sin, monitor):
    def get(name, suffix='weight'):
        return f.get_tensor(f'model.layers.{i}.{name}.{suffix}').to(DEVICE, torch.float32)

    def project(z, name):
        return F.linear(z, get(name))

    a = norm(x, get('input_layernorm'))
    def att(key):
        name = 'self_attn.'+key+'_proj'
        v = (project(a, name)+get(name, 'bias')).view(64, 256, -1, 128).transpose(1, 2)
        if key != 'v':
            v = v*cos + torch.cat((-v[...,64:], v[...,:64]), -1)*sin
        return v if key == 'q' else v.repeat_interleave(6, dim=1)

    v = F.scaled_dot_product_attention(att('q'), att('k'), att('v'), is_causal=True)
    x = x + project(v.transpose(1, 2).reshape_as(x), 'self_attn.o_proj')
    monitor.pace()
    a = norm(x, get('post_attention_layernorm'))
    h = F.silu(project(a, 'mlp.gate_proj')).mul_(project(a, 'mlp.up_proj'))
    monitor.pace()
    y = project(h, 'mlp.down_proj')
    monitor.pace()
    if i in LAYERS:
        # Preserve the causal prefix during inference. Both saved tensors drop t=0.
        saved = {k: z[:,1:].contiguous().view(2*N, -1).cpu() for k,z in [('h',h), ('y',y)]}
        save_file(saved, CACHE/f'{i}.safetensors')
    return x+y


def harvest(monitor, tokens):
    CACHE.mkdir(exist_ok=True)
    with safe_open(MODEL, framework='pt', device='cpu') as f:
        x = f.get_tensor('model.embed_tokens.weight')[tokens].to(DEVICE, torch.float32)
        inv = 1. / 1e6**(torch.arange(0, 128, 2, device=DEVICE).float()/128)
        ang = (torch.arange(256, device=DEVICE)[:,None]*inv).repeat(1,2)
        c, s = ang.cos(), ang.sin()
        monitor.pace()
        start = time.monotonic()
        monitor.deadline = start+59.9
        for i in range(max(LAYERS)+1):
            x = forward_layer(f, i, x, c, s, monitor)
            monitor.pace()
            if i in LAYERS:
                print('harvest', i, round(time.monotonic()-start, 2), max(monitor.temps), flush=True)
        return time.monotonic()-start


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('phase', choices=['harvest','evaluate','combine'])
    parser.add_argument('layers', nargs='*', type=int)
    args = parser.parse_args()
    check(os.environ.get('HF_HUB_OFFLINE') == '1', 'offline only')
    tokens, meta = inputs()
    if args.phase == 'combine':
        combine(meta)
        return
    check(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'guard required')
    if args.phase == 'harvest':
        check(digest(MODEL) == WEIGHT, 'weight hash')
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('highest')
    torch.manual_seed(SEED)
    monitor = Thermal()
    with torch.inference_mode():
        if args.phase == 'harvest':
            seconds = harvest(monitor, tokens)
            stats = monitor.finish()
            stats.update(forward_s=seconds)
            dump(ROOT/'harvest.json', dict(meta=meta, stats=stats))
        else:
            layers = args.layers or list(LAYERS)
            for i in layers:
                check(i in LAYERS, 'layer')
                row = evaluate(i, monitor)
                dump(CACHE/f'{i}.json', row)
                print('evaluated', i, round(time.monotonic()-monitor.begin,2), max(monitor.temps), flush=True)
            stats = monitor.finish()
            dump(ROOT/('eval_'+'_'.join(map(str,layers))+'.json'), dict(layers=layers,stats=stats))
    print(stats, flush=True)

WIDTHS = [3584, 4480, 6400]
RANDOM = (329, 330, 331)


def balanced(sim, b):
    """Take highest bids within each preferred cluster, then retry on vacancies."""
    capacity = np.full(C//b, b)
    label = np.full(C, -1, dtype=np.int32)
    while (label < 0).any():
        left = np.flatnonzero(label < 0)
        free = np.flatnonzero(capacity)
        fav = free[sim[np.ix_(left,free)].argmax(axis=1)]
        # Within preference, ties go to lower original channel indices.
        order = np.lexsort((-sim[left,fav], fav))
        group = fav[order]
        pos = np.arange(len(group))
        wins = pos - np.maximum.accumulate(np.where(np.r_[True,np.diff(group)!=0],pos,0)) < capacity[group]
        label[left[order[wins]]] = group[wins]
        capacity -= np.bincount(group[wins], minlength=len(capacity))
    check(np.all(capacity == 0), 'unbalanced')
    return np.argsort(label, kind='stable')


def cluster(profile, b, monitor):
    # Unit columns, full-dimensional spherical Lloyd updates, equal tile capacities.
    seed = np.random.default_rng(SEED+b).permutation(C)[:C//b]
    centers = profile[:,seed]
    best, history = None, []
    for _ in range(8):
        sim = (profile.T @ centers).cpu().numpy()
        order = balanced(sim, b)
        monitor.pace()
        grouped = profile.index_select(1,torch.as_tensor(order,device=DEVICE)).view(-1,C//b,b)
        means = grouped.mean(-1)
        del grouped
        obj = means.norm(dim=0).mean().item()
        if not history or obj > max(history):
            best = order
        history.append(obj)
        centers = F.normalize(means, dim=0)
    return best.tolist(), history


def fit_orders(hfit, norms, monitor):
    s = hfit.abs().mul_(norms)
    energy = s.square().view(D,T,C).sum(1)
    orders = {'identity':list(range(C)),
              'energy_sorted':energy.sum(0).argsort(descending=True,stable=True).tolist()}
    for seed in RANDOM:
        orders[f'random_{seed}'] = random.Random(seed).sample(range(C), C)
    history = {}
    for name, data in [('coact_kmeans',s), ('coact_spectral_or_doc',energy)]:
        check(data.norm(dim=0).min().item()>0, 'zero profile')
        profile = F.normalize(data, dim=0)
        for b in SIZES:
            key = f'{name}_{b}'
            orders[key], history[key] = cluster(profile,b,monitor)
    return orders, history


def ranks(score):
    idx = score.argsort(dim=-1, descending=True, stable=True)
    seq = torch.arange(idx.shape[-1],device=DEVICE,dtype=torch.int16)
    return torch.empty_like(score,dtype=torch.int16).scatter_(-1,idx,seq.expand_as(idx))


def routing(score, b, mode):
    # Each 256 tile is represented by two adjacent halves. They stay together
    # except in the explicitly mixed 4480 arm, which takes the stronger half.
    unit = 128 if b == 256 else b
    z = score.view(N,-1,unit).sum(-1) if b != 1 else score
    if mode == 'document':
        z = z.view(D,T,-1).sum(1)
    if b == 256:
        halves = z.view(len(z),-1,2)
        r = ranks(halves.sum(-1))
        second = halves[:,:,1] > halves[:,:,0]
        return (2*r[:,:,None]+torch.stack([second,~second],-1)).flatten(1), unit
    return ranks(z), unit


def measure(h, w, y, den, rank, unit, width, monitor):
    mask = rank < width//unit
    check((mask.sum(1)*unit == width).all().item(), 'width')
    m = mask.view(D,-1,mask.shape[1])
    union = {}
    for batch in (8,32):
        used = m.view(D//batch,batch,m.shape[1],-1).any(1)
        union[str(batch)] = (used.sum((1,2))*unit).tolist()
    monitor.pace()
    masked = (h.view(D,T,-1,unit)*m.unsqueeze(-1)).view(N,C)
    yhat = masked @ w
    rse = (yhat.sub_(y).square_().sum(1)/den).view(D,T)
    doc_means = rse.mean(1,dtype=torch.float64).tolist()
    monitor.pace()
    return dict(rse=sum(doc_means)/D, by_doc=doc_means, union_channel_counts=union)


def evaluate(layer, monitor):
    with safe_open(MODEL,framework='pt') as f:
        w = f.get_tensor(f'model.layers.{layer}.mlp.down_proj.weight').to(DEVICE,torch.float32).T.contiguous()
    path = CACHE/f'{layer}.safetensors'
    with safe_open(path, framework='pt') as f:
        h = f.get_tensor('h').to(DEVICE)
        y = f.get_tensor('y').to(DEVICE)
    check(h.shape == (2*N,C) and y.shape == (2*N,H), 'harvest dimensions')
    norms = w.norm(dim=1)
    orders, history = fit_orders(h[:N],norms,monitor)
    print('fit',layer,round(time.monotonic()-monitor.begin,2),max(monitor.temps),flush=True)
    h, y = h[N:], y[N:]
    den = y.square().sum(1)
    check(den.min().item() > 0, 'zero denominator')
    rows, invariance = [], {}
    def sweep(name, b, z, down, energy, modes):
        widths = [3584,4352,4480,4608,6400] if b in (1,256) else WIDTHS
        for mode in modes:
            rank, unit = routing(energy,b,mode)
            for width in widths:
                values = measure(z,down,y,den,rank,unit,width,monitor)
                rows.append(dict(order=name, block=b, mode=mode, width=width, **values))

    for key, order in orders.items():
        check(sorted(order)==orders['identity'], 'permutation')
        p = torch.tensor(order,device=DEVICE)
        z, down = h.index_select(1,p), w.index_select(0,p)
        monitor.pace()
        diff = (z @ down - y).square().sum(1)
        mx = (diff/den).sqrt().max().item()
        check(mx <= 1e-5, f'permutation mismatch {mx}')
        invariance[key] = dict(max_token=mx, global_l2=(diff.sum()/den.sum()).sqrt().item())
        energy = z.mul(norms[p]).square_()
        if key == 'identity':
            sweep('neuron_oracle',1,z,down,energy,['token'])
        sizes = (int(key.rsplit('_',1)[1]),) if key.startswith('coact_') else SIZES
        for b in sizes:
            sweep(key,b,z,down,energy,['token','document'])
        del z,down,energy
        print(layer,key,round(time.monotonic()-monitor.begin,2),max(monitor.temps),flush=True)
    return dict(layer=layer, orders=orders, coherence=history, invariance=invariance, rows=rows,
                harvest_sha256=digest(path))


def aggregate(layers):
    cells = {}
    for layer in layers:
        for row in layer['rows']:
            mode, b, width, key = (row[k] for k in ('mode','block','width','order'))
            name = 'random_perm' if key.startswith('random_') else key
            name = name.removesuffix(f'_{b}')
            cell = f"{mode}/{b}/{width}/{name}"
            unions = row['union_channel_counts']
            size = C*(T if mode == 'token' else 1)
            values = [row['rse'],sum(unions['8'])/(4*size),unions['32'][0]/size]
            cells.setdefault(cell,{}).setdefault(layer['layer'],[]).append(values)
    means = {}
    for cell, by_layer in cells.items():
        array = np.array(list(by_layer.values())).mean(axis=1)
        means[cell] = dict(values=array.tolist(), average=array.mean(axis=0).tolist())
    return means


def decision(means):
    tests = []
    for mode in ('token','document'):
        for b in SIZES:
            for name in ('coact_kmeans','coact_spectral_or_doc'):
                def metric(width, key):
                    return means[f'{mode}/{b}/{width}/{key}']
                absolute = (metric(4480,name)['average'][0] <= .08 or
                            metric(6400,name)['average'][0] <= .05)
                for width in [3584,4480]:
                    arm = metric(width,name)
                    base = [metric(width,k) for k in ('identity','energy_sorted')]
                    wins = sum(all(ref['values'][i][0] >= 2*v[0] for ref in base)
                               for i,v in enumerate(arm['values']))
                    tests.append(dict(mode=mode,block=b,order=name,width=width,wins=wins,
                         absolute=absolute,ratio_id=base[0]['average'][0]/arm['average'][0],
                         ratio_energy=base[1]['average'][0]/arm['average'][0]))
    if any(r['wins']>=5 and r['absolute'] for r in tests):
        verdict = 'PROMOTE_TO_MODAL_DESIGN'
    elif max(r['ratio_energy'] for r in tests if r['order']=='coact_kmeans') < 1.3:
        verdict = 'ISOTROPIC_NEGATIVE'
    else:
        verdict = 'INCONCLUSIVE'
    return dict(verdict=verdict,tests=tests)


def combine(meta):
    check(os.environ.get('CUDA_VISIBLE_DEVICES')=='', 'CPU merge only')
    def read(path):
        return json.loads(path.read_bytes())
    def stats(record, prefix):
        mib, temp = map(int,(ROOT/f'{prefix}.post').read_text().split(','))
        return dict(**record['stats'], post_mib=mib, post_c=temp)
    harvest_record = read(ROOT/'harvest.json')
    check(harvest_record['meta']==json.loads(json.dumps(meta)), 'source changed')
    runs = {'harvest':stats(harvest_record,'harvest')}
    layers = []
    for i in LAYERS:
        rec = read(ROOT/f'eval_{i}.json')
        check(rec['layers']==[i], 'expected one guarded evaluation per layer')
        runs[str(i)] = stats(rec,f'evaluate{i}')
        layers.append(read(CACHE/f'{i}.json'))
    cells = aggregate(layers)
    results = dict(schema='lpi329.v1', meta=meta, gpu=runs, offline=True, cloud_usd=0,
                   layers=layers, cells=cells, decision=decision(cells),
                   columns=['rse','union8','union32'],random_seeds=RANDOM)
    dump(ROOT/'results.json',results)
    (ROOT/'results.sha256').write_text(digest(ROOT/'results.json')+'  results.json\n')
    print(results['decision']['verdict'])


if __name__ == "__main__":
    main()
