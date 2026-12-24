"""W3-B. Offline endpoint interventions with batched exact suffix replay."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",
                  TOKENIZERS_PARALLELISM="false", OPENBLAS_NUM_THREADS="1")
import json
import time
from pathlib import Path

start = time.perf_counter()
import numpy as np
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.utils import logging

logging.disable_progress_bar()
logging.set_verbosity_error()
torch.set_num_threads(8)
torch.manual_seed(207)
torch.use_deterministic_algorithms(True)
torch.utils.deterministic.fill_uninitialized_memory = False
RANKS = (1, 4, 8, 16, 32, 64)
OPS = ('rad', 'sphere', 'ang', 'rand')
PROMPTS = """The capital city of France sits on the river Seine and is called Paris.
If a train travels sixty miles in two hours its average speed is thirty.
After the storm the sailor looked up at the clouds and saw a rainbow.
Translate this short phrase from English to Spanish please: good morning my friend.
Write a Python function to return the first element of a sorted list of numbers.
The doctor asked the young patient to take a deep breath and count to ten.
Which planet in our solar system has the largest number of known moons today?
In a quiet corner of the garden a little bird was building its nest.
Mix the flour with warm water and a pinch of salt before adding the yeast.
The judge said that the witness did not remember the name of the suspect.
To solve the equation for x first subtract five from both sides and then divide.
Dear team please review the notes from our last meeting before the end of Friday.
A triangle with three equal sides must have three equal angles of sixty degrees each.
In the final minute of the game the goalkeeper ran across the field to help.
The following sequence doubles at each step starting from one: 1, 2, 4, 8.
When light travels from air into water the direction of the ray changes because of refraction.""".splitlines()
B = len(PROMPTS)


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def dot(x, y):
    return (x*y).sum(-1, keepdim=True)


def norm(x):
    return x.norm(dim=-1, keepdim=True)


def variants(x, y, spectral):
    """FP64 geometry on all positions, edits on the final position only."""
    a, b = (t.double().flatten(0, 1) for t in (x, y))
    d = b-a
    u = a/norm(a)
    c = dot(d, u)
    p, q = torch.pdist(a), torch.pdist(b)
    valid = (p > 1e-9*p.median()) & (q > 0)
    stretch = q[valid]/p[valid]
    # Thin SVD via the small token Gram matrix. Use only leading vectors.
    eig, left = np.linalg.eigh((d @ d.T).numpy())
    s = torch.from_numpy(eig[::-1].copy()).clamp_min(0).sqrt()
    if spectral:
        v = (torch.from_numpy(left[:, -64:][:, ::-1].copy()).T @ d)/s[:64,None]
        check((v @ v.T - torch.eye(64)).abs().max()<1e-7, 'SVD basis')
    s = s[s > 0]
    bins = torch.log2(s).floor().unique(return_inverse=True)[1]
    mass = torch.zeros(int(bins.max())+1, dtype=s.dtype).scatter_add_(0, bins, s.square())
    mass /= mass.sum()
    g = dict(kappa=float(stretch.max()/stretch.min()), radial=float(c.square().sum()/d.square().sum()),
             H=float(-dot(mass, mass.log())), relative=float(norm(d).mean()/norm(a).mean()))
    a, b, u, c, d = [t.reshape(B, -1, t.size(-1))[:, -1:] for t in (a,b,u,c,d)]
    z = torch.randn_like(u)
    z -= dot(z,u)*u
    z /= norm(z)
    r = c*u
    edits = dict(rad=b-r, sphere=b*(norm(a)/norm(b)), ang=a+r, rand=b-c*z)
    check(dot(z,u).abs().max()<1e-10 and torch.allclose(norm(c*z),norm(r)), 'control')
    check(torch.allclose(norm(edits['sphere']), norm(a)) and
          dot(d-r,u).abs().max()<1e-8, 'decomposition')
    energy = {}
    if spectral:
        check(len(s)>64, 'degenerate rank ladder')
        for k in RANKS:
            top = (d @ v[:k].T) @ v[:k]
            edits[f'keep{k}'] = a+top
            edits[f'drop{k}'] = b-top
            energy[k] = float(s[:k].square().sum()/s.square().sum())
    return g, energy, edits


class Prefix:
    """HF attention appends current keys and values to immutable prompt prefixes."""
    def __init__(self, cache):
        self.layers = cache.layers

    def update(self, k, v, i, **kwargs):
        layer = self.layers[i]
        return tuple(torch.cat((t[..., :-1, :].repeat(len(k)//B,1,1,1), h), -2)
                     for t,h in ((layer.keys,k),(layer.values,v)))


def hone_step(block, clean, x, angles):
    """Hone modeling_hone_v2.py:149-163 restricted to the last query."""
    rope = block.forward.__globals__['_apply_rope']
    t = clean.shape[1]
    last = tuple(a[:,:,t-1:t] for a in angles)
    h = block.norm1(x)
    kv = torch.cat((block.norm1(clean[:,:-1]), h.reshape(-1,B,h.size(-1)).transpose(0,1)),1)

    def heads(y):
        return y.reshape(len(y),y.size(1),-1,block.head_dim).transpose(1,2)

    def expand(y, rotate):
        prefix, current = y.split([t-1,y.size(2)-t+1],2)
        current = current.permute(2,0,1,3).reshape(len(x),block.n_kv_heads,1,-1)
        if rotate:
            prefix, current = rope(prefix,*angles), rope(current,*last)
        return torch.cat((prefix.repeat(len(x)//B,1,1,1),current),2)

    q = rope(heads(block.wq(h)),*last)
    kb = block.k_bias-block.k_bias.mean(-1,keepdim=True)
    k = expand(heads(block.wk(kv)),True)+rope(kb.expand(1,-1,t,-1),*angles)
    v = expand(heads(block.wv(kv)),False)
    out = torch.nn.functional.scaled_dot_product_attention(
        q,k.repeat_interleave(block.n_rep,1),v.repeat_interleave(block.n_rep,1))
    x = x+block.wo(out.reshape_as(x))
    h = block.norm2(x)
    return x+block.w_down(torch.nn.functional.silu(block.w_gate(h))*block.w_up(h))


def trace(model, ids, hone):
    states = []
    hooks = []
    def record(module, args, out):
        states.append((args[0], out))
    blocks = model.blocks if hone else model.model.layers
    for block in blocks:
        hooks.append(block.register_forward_hook(record))
    if hone:
        for module in model.modules():
            if hasattr(module, 'dequant_weight'):
                weight = module.dequant_weight(torch.float32)
                module.dequant_weight = lambda dtype, w=weight: w.to(dtype)
    out = model(ids, use_cache=True)
    for hook in hooks:
        hook.remove()
    if hone:
        rope = model.forward.__globals__['_get_rope']
        cfg = model.config
        angles = rope(cfg.max_seq_len, cfg.d_model//cfg.n_heads, cfg.rope_theta, ids.device)
        rw = model.route_logits.softmax(0)
        def step(i, h):
            loop, j = divmod(i,len(blocks))
            if i and j == 0:
                h = h+model.step_mod[loop]
            return hone_step(blocks[j], states[i][0], h, angles)
        def finish(h):
            return model.out_norm(rw[0]*h+rw[1]*model.mem(h))
    else:
        cache = Prefix(out.cache if hasattr(out,'cache') else out.past_key_values)
        pos = torch.tensor([[ids.size(1)-1]])
        angles = model.model.rotary_emb(states[0][0],pos)
        def step(i,h):
            return blocks[i](h, position_embeddings=angles, cache=cache, position_ids=pos)
        finish = model.model.norm
    return states, step, finish, out.logits[:,-1].clone()


def measure(logits, ref):
    lp = ref.double().log_softmax(-1)
    lq = logits.double().log_softmax(-1)
    kl = (lp.exp()*(lp-lq)).sum(-1)
    check(kl.min()>-1e-11 and torch.isfinite(kl).all(), 'invalid KL')
    return dict(kl=float(kl.mean()), flip=float((lp.argmax(-1)!=lq.argmax(-1)).double().mean()))


def correlations(rows):
    rng = np.random.default_rng(207)
    perm = np.array([rng.permutation(len(rows)) for _ in range(500)])
    def ranks(values):
        x = np.array(values)
        r = np.sign(x[:,None]-x).sum(1)
        return r/np.linalg.norm(r)
    stats = {}
    for key in rows[0]['geometry']:
        x = ranks([row['geometry'][key] for row in rows])
        stats[key] = {}
        for op in OPS:
            y = ranks([row[op]['kl'] for row in rows])
            rho = float(x@y)
            p = (1+int((abs(y[perm]@x)>=abs(rho)-1e-12).sum()))/501
            stats[key][op] = [rho,p]
    return stats


@torch.inference_mode()
def run(name, path):
    hone = name=='hone'
    tok = AutoTokenizer.from_pretrained(path, local_files_only=True, trust_remote_code=hone)
    model = AutoModelForCausalLM.from_pretrained(path, local_files_only=True, trust_remote_code=hone,
                                                dtype=torch.float32, attn_implementation='eager').eval()
    tokens = [tok.encode(t) for t in PROMPTS]
    length = min(16, min(map(len,tokens)))
    ids = torch.tensor([t[:length] for t in tokens])
    states, step, finish, ref = trace(model, ids, hone)
    print('trace',name,time.perf_counter()-start,flush=True)
    n = len(states)
    check(n == {'qwen':24,'smol':32,'hone':12}[name], 'block count')
    rows, labels = [], ['replay','cumulative']
    h = states[0][0][:,-1:].repeat(2,1,1)
    for i,(x,y) in enumerate(states):
        g, energy, edits = variants(x,y,i in (0,1,n//4,n//2,3*n//4,n-1))
        rows.append(dict(geometry=g, energy=energy))
        prev = h[B:2*B].double()
        if hone and i and i%len(model.blocks)==0:
            prev += model.step_mod[i//len(model.blocks)]
        h = step(i,h)
        if 3<=i<n-3:
            now = h[B:2*B].double()
            u = prev/norm(prev)
            h[B:2*B] = now-dot(now-prev,u)*u
        h = torch.cat([h]+[t.float() for t in edits.values()])
        labels.extend((i,k) for k in edits)
    print('suffix',name,time.perf_counter()-start,flush=True)
    h = finish(h)[:,0]
    result = dict(path=str(path), tokens=ids.tolist(), layers=rows)
    for j in range(0,len(labels),16):
        scores = model.lm_head(h[j*B:(j+16)*B])
        for label, logits in zip(labels[j:],scores.split(B)):
            metric = measure(logits,ref)
            if isinstance(label,str):
                result[label] = metric
            else:
                rows[label[0]][label[1]] = metric
    check(result['replay']['kl']<1e-6 and result['replay']['flip']==0, str(result['replay']))
    result['tests'] = correlations(rows)
    print(name, length, result['replay'], time.perf_counter()-start, flush=True)
    return result


def main():
    models = {}
    for name, repo in [('qwen','Qwen--Qwen2.5-0.5B'),('smol','HuggingFaceTB--SmolLM2-360M'),('hone',None)]:
        path = (sorted((Path.home()/'.cache/huggingface/hub'/('models--'+repo)/'snapshots').glob('*/'))[-1]
                if repo else Path.home()/'hf-releases/Hone-0-v2-600Cell-Muon-125M')
        models[name] = run(name,path)
    result = {'models':models, 'seconds':time.perf_counter()-start, '__debug__':__debug__}
    Path(__file__).with_name('w3b_results.json').write_text(json.dumps(result,allow_nan=False,indent=2)+'\n')


if __name__ == '__main__':
    main()
