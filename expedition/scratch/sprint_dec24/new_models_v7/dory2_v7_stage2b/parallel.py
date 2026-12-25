"""One k=4 CUDA graph per verification cycle, with physical prefix history."""
import hashlib
import time
from unittest.mock import patch
import dory2_crystalspec_engine as fused
import torch
from dory2_crystalspec_engine import Dory2CrystalSpecEngine, StaticDory2State
from policy import accept, pointer
from kernels import specialize


class ExactAux:
    """Preserve cuBLAS reduction order for the auxiliary BF16 transforms.

    Shape-dependent GEMM kernels round the K=3072 products differently at
    M>1. Capture independent rows only for those auxiliary products, inside
    the single graph. Packed projections and the target stay batched.
    """
    def __getattr__(self, key):
        return getattr(torch, key)

    @staticmethod
    def mm(x, w, *, out):
        if x.shape[0] == 1 or x.shape[1] != 3072:
            return torch.mm(x, w, out=out)
        for i in range(x.shape[0]):
            torch.mm(x[i:i+1], w, out=out[i:i+1])
        return out


class Runner:
    def __init__(self, engine):
        self.engine = e = engine
        self.sc = sc = e.scratch
        self.st = s = StaticDory2State(e.config, 256, 4, 'per_loop', e.device,
                                       rollback_steps=4, alloc_pre_snap=True)
        sc.sparse_idx = sc.sparse_idx.repeat(8)
        sc.d_nnz = sc.d_nnz.repeat(8)
        with patch.object(fused,'torch',ExactAux()):
            self.graphs = {m:e.capture_decode_graph('verify',m,s,4,save_hist=m>1) for m in (1,3,4,5)}
        self.probe = e.capture_decode_graph('draft',1,s,2)

    def start(self, ids):
        self.st.reset()
        self.st.k_cache.zero_()
        self.st.v_cache.zero_()
        x = torch.tensor(ids, device=self.engine.device)
        return self.engine.prefill(x, self.st, 4)[0].argmax().item()

    def native(self, token):
        s = self.st
        s.save_pre_verify()
        self.sc.tok_in[0] = token
        self.probe.replay()
        guess = self.sc.logits[0].argmax().item()
        s.restore_pre_verify(s.past_len)
        return guess

    def target(self, ids):
        m = len(ids)
        self.sc.tok_in[:m].copy_(torch.tensor(ids, dtype=torch.long))
        self.graphs[m].replay()
        # torch.argmax resolves tied maxima to the lowest token ID.
        return self.sc.logits[:m].argmax(-1).tolist()

    def commit(self, n, m):
        s = self.st
        if n < m:
            s.rollback_to_step(n-1, s.past_len+n)
        else:
            s.past_len += m

    def check(self, ids):
        def difference(a, b):
            # Count in bounded pieces, including sign bits on floating zeros.
            if a.ndim==1:
                a,b = a[None],b[None]
            return sum(torch.count_nonzero(x.contiguous().view(torch.uint8) != y.contiguous().view(torch.uint8)).item()
                       for x,y in zip(a.split(4,0),b.split(4,0),strict=True))
        results = {}
        s = self.st
        for m in (3,4,5):
            inputs = [self.start(ids[:32]), *ids[32:32+m-1]]
            self.target(inputs)
            logits = self.sc.logits[:m].clone()
            # Compare every history slot as well as the final state. The
            # serial graph does not write either history array.
            final = [v.clone() for v in (s.gdp_states, s.conv_states)]
            kv = [v[:,:32+m].clone() for v in (s.k_cache,s.v_cache)]
            self.start(ids[:32])
            rows = []
            for i, token in enumerate(inputs):
                self.target([token])
                self.commit(1,1)
                g,c = final if i==m-1 else (s.gdp_hist[:,i],s.conv_hist[:,i])
                pairs = [(self.sc.logits[0], logits[i]), (s.gdp_states,g), (s.conv_states,c)]
                pairs += [(v[:,:33+i],ref[:,:33+i]) for v,ref in zip((s.k_cache,s.v_cache),kv)]
                rows.append({k:difference(a,b)
                             for k,(a,b) in zip(('logits','gdp','conv','k','v'),pairs)})
            results[m] = rows
            del final, kv, pairs, g, c
        print('prefix byte differences', results, flush=True)
        return results

    def generate(self, prompt, arm, k):
        tokens = [self.start(prompt)]
        native = hits = 0
        cycles = []
        t = time.perf_counter()
        while len(tokens)<48:
            context = prompt+tokens
            draft, hit = pointer(context,k) if k else ([],False)
            if arm=='A2' and not hit:
                first = self.native(tokens[-1])
                draft = [first]+pointer(context+[first],k-1)[0]
                native += 1
            predictions = self.target([tokens[-1],*draft])
            out, n = accept(draft,predictions,48-len(tokens))
            self.commit(len(out),k+1)
            hits += n
            tokens.extend(out)
            cycles.append([draft,predictions])
        torch.cuda.synchronize()
        seconds = time.perf_counter()-t
        if self.st.d_past_len.item()!=len(prompt)+47 or self.st.past_len!=len(prompt)+47:
            raise RuntimeError('cursor drift')
        return dict(tokens=tokens, seconds=seconds, tok_s=47/seconds, accepted=hits,
                    cycles=len(cycles), native=native, trace=cycles)


def timed(runner, prompts, arm, k, monitor):
    before = monitor.total_energy_j()
    start = time.perf_counter()
    rows = {}
    for key,ids in prompts.items():
        initial = monitor.total_energy_j()
        tick = time.perf_counter()
        data = rows[key] = runner.generate(ids,arm,k)
        data['with_prefill_s'] = time.perf_counter()-tick
        data['joules'] = monitor.total_energy_j()-initial
    wall = time.perf_counter()-start
    energy = monitor.total_energy_j()-before
    def stats(names):
        n = len(names)*47
        sec = sum(rows[x]['seconds'] for x in names)
        cycles = sum(rows[x]['cycles'] for x in names)
        joules = sum(rows[x]['joules'] for x in names)
        duration = sum(rows[x]['with_prefill_s'] for x in names)
        return dict(nvml_avg_power_w=joules/duration,energy_j_per_tok=joules/n,
                    energy_tok_per_j=n/joules,energy_wh_run=joules/3600,
                    decode_tokens=n, seconds=sec, decode_tok_s=n/sec, cycles=cycles,
                    emitted_per_cycle=n/cycles, accepted=sum(rows[x]['accepted'] for x in names))
    fixed = list(prompts)[:4]
    n = 47*len(rows)
    return dict(arm=arm, K=k, M=k+1, prompts=rows, fixed=stats(fixed), all=stats(rows),
                repeat_code=stats(['det_count','det_python_fib','repeat']),
                diverse=stats(['det_math_quad','det_chat_arith','wt2']),
                wall_seconds=wall, with_prefill_tok_s=n/wall, nvml_avg_power_w=energy/wall,
                energy_j_per_tok=energy/n, energy_tok_per_j=n/energy, energy_wh_run=energy/3600,
                peak_temp_c_so_far=monitor.gpu_temp_c, peak_gib_so_far=monitor.peak_used_mib/1024)


def run(phase, base, engine_dir, device, prompts, wt, monitor, compile_backend):
    source = specialize((engine_dir/'dory2_mixed_sm86.cu').read_text())
    engine = Dory2CrystalSpecEngine(base, device, backend=compile_backend(source))
    runner = Runner(engine)
    prompts.update(wt2=wt[700:780], repeat=prompts['det_python_fib'][-8:]*8)
    result = dict(source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                  prefix_byte_differences=runner.check(wt), input_ids=prompts)
    if any(any(row.values()) for rows in result['prefix_byte_differences'].values() for row in rows):
        # Check whether cuBLAS selected a different BF16 reduction tree.
        cond = engine.layers[engine.n_in].loop_cond
        gen = torch.Generator(device=device).manual_seed(353)
        for w in (cond.down_w,cond.up_w,engine.su_proj_w):
            x = torch.randn((5,w.shape[1]),dtype=w.dtype,device=device,generator=gen)
            one = torch.cat([torch.mm(v,w.t()) for v in x.split(1)])
            print('BF16',tuple(w.shape),[(m,(torch.mm(x[:m],w.t())!=one[:m]).sum().item())
                                         for m in (3,4,5)],flush=True)
        if phase!='test':
            raise RuntimeError('Prefix byte parity failed before timing')
    if phase!='test':
        runner.generate(prompts['det_count'],'A2',2)
        for arm,k in [('control',0),('A1',2),('A2',3),('A1',4),('A2',4),('A1',3),('A2',2),('repeat_control',0)]:
            tag = arm if not k else f'{arm}_K{k}'
            row = result[tag] = timed(runner,prompts,arm,k,monitor)
            ref = result['control']['prompts']
            row['mismatch'] = {key:sum(x!=y for x,y in zip(data['tokens'],ref[key]['tokens'],strict=True))
                               for key,data in row['prompts'].items()}
            print(tag, row['fixed'], row['mismatch'], flush=True)
    del runner
    engine.close()
    return result
