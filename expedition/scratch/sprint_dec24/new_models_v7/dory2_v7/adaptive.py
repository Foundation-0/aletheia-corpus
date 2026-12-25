"""Single-token target and budget-conditioned probes on a common causal prefix."""
import math
import time
import torch
from crystalspec_v7_gate import exit_two, fisher, halfshift_pointer, verify_prefix

# Stable prefix scan in ascending K order. The old cross-warp atomicAdd assigned
# a scheduling-dependent summation order even when M=1 was unchanged.
STABLE = r"""
    if (blockIdx.x) return;
    __shared__ int counts[8];
    int tid=threadIdx.x, lane=tid&31, warp=tid>>5;
    int base=0;
    for (int tile=0; tile<K; tile+=256) {
        int k=tile+tid;
        float vals[BM];
        bool live=false;
        #pragma unroll
        for (int m=0;m<BM;m++){
            float u=(m<M && k<K)?to_f32<T>(up_out[m*K+k]):0.f;
            vals[m]=apply_relu2?(u>0?u*u:0.f):u;
            live |= vals[m]!=0;
        }
        unsigned mask=__ballot_sync(0xffffffffu, live);
        if (lane==0) counts[warp]=__popc(mask);
        __syncthreads();
        int dst=base+__popc(mask&((1u<<lane)-1u));
        #pragma unroll
        for(int w=0;w<8;w++) {
            if(w<warp) dst+=counts[w];
            base+=counts[w];
        }
        if(live){
            active_idx[dst]=k;
            #pragma unroll
            for(int m=0;m<BM;m++) if(m<M) active_vals[dst*BM+m]=vals[m];
        }
        __syncthreads();
    }
    if(!tid) *d_nnz=base;
"""


def stabilize(source):
    start = source.index(') {',source.index('__global__ void relu2_compact_kernel'))+3
    end = source.index('\n}',start)
    return (source[:start]+STABLE+source[end:]).replace(
        'const int k_blocks = (K + 255) / 256;', 'const int k_blocks = 1;')


class Runner:
    def __init__(self, engine, state):
        self.engine, self.st, self.sc = engine, state, engine.scratch
        self.full = engine.capture_decode_graph('target',1,state,4)
        self.graphs = engine.capture_2level_adaptive_graphs(state)
        self.one = engine._capture_graph_safe(('probe1',id(state)),[state],
            lambda: engine._run_ro_head_body(1,self.sc.h_after_i[:1],state,1,False,False,False),1)
        start = state.n_prelude_gdp
        self.buffers = [torch.empty_like(x[start:]) for x in (state.gdp_states,state.conv_states)]
        self.margin = 1.

    def reset(self):
        self.st.reset()
        self.st.k_cache.zero_()
        self.st.v_cache.zero_()

    def probe(self,token,threshold):
        self.sc.tok_in[0] = token
        self.graphs['prelude'].replay()
        self.st.save_ro_snapshot_into(*self.buffers)
        self.one.replay()
        l1 = self.sc.logits[0].float()
        self.st.restore_ro_snapshot_from(*self.buffers)
        self.graphs['ro_k2'].replay()
        l2 = self.sc.logits[0].float()
        t2, margin = fisher(l2,l2-l1)
        return bool(exit_two(t2,margin,threshold,self.margin).item())

    def finish(self,early):
        s = self.st
        if early:
            # Per-loop approximation only. Fill skipped positions with loop 2's
            # KV and carry its recurrent state forward to avoid holes on fallback.
            for layer in self.engine.layers[self.engine.n_in:self.engine.n_in+self.engine.n_rec]:
                src = layer.layer_idx+self.engine.n_layers
                for offset in (1,2):
                    dest = src+offset*self.engine.n_layers
                    if src in s.kv_slot_to_i:
                        for buf in (s.k_cache,s.v_cache):
                            buf[s.kv_slot_to_i[dest],s.past_len].copy_(buf[s.kv_slot_to_i[src],s.past_len])
                    elif src in s.gdp_slot_to_i:
                        for buf in (s.gdp_states,s.conv_states):
                            buf[s.gdp_slot_to_i[dest]].copy_(buf[s.gdp_slot_to_i[src]])
        else:
            # Current KV rows are overwritten by k=4. Older rows never changed.
            s.restore_ro_snapshot_from(*self.buffers)
            self.graphs['ro_k4'].replay()
        s.set_past_len(s.past_len+1)
        return self.sc.logits[0]

    def target(self,token):
        self.sc.tok_in[0] = token
        self.full.replay()
        self.st.past_len += 1
        return self.sc.logits[0]

    def generate(self,prompt,spec):
        self.reset()
        x = torch.tensor(prompt,device=self.engine.device)
        first = self.engine.prefill(x,self.st,4)[0].argmax().item()
        tokens = [first]
        cycles = accepted = early = pointer_hits = proposed = 0
        start = time.perf_counter()
        while len(tokens)<48:
            if not spec:
                tokens.append(self.target(tokens[-1]).argmax().item())
                continue
            cycles += 1
            budget = min(4,48-len(tokens))
            use_two = self.probe(tokens[-1],.5)
            early += int(use_two)
            draft = [self.sc.logits[0].argmax().item()] if use_two else []
            draft.extend(halfshift_pointer(prompt+tokens+draft,budget-len(draft)))
            proposed += len(draft)
            # Commit only exact M=1 steps. Roll back the probes even on high
            # confidence. Each accepted successor becomes the next target input.
            verified = []
            def step():
                logits = self.target(verified[-1]) if verified else self.finish(False)
                verified.append(logits.argmax().item())
                return verified[-1]
            emitted,hits = verify_prefix(draft,step,48-len(tokens))
            accepted += hits
            pointer_hits += max(hits-int(use_two),0)
            tokens.extend(emitted)
        torch.cuda.synchronize()
        return dict(tokens=tokens,cycles=cycles,accepted=accepted,proposed=proposed,
                    pointer_hits=pointer_hits,k2_drafts=early,seconds=time.perf_counter()-start)

    def suite(self,prompts,monitor,spec):
        torch.cuda.synchronize()
        energy = monitor.total_energy_j()
        start = time.perf_counter()
        rows = {name:self.generate(prompt,spec) for name,prompt in prompts.items()}
        wall = time.perf_counter()-start
        joules = monitor.total_energy_j()-energy
        def total(key):
            return sum(row[key] for row in rows.values())
        n = sum(len(row['tokens'])-1 for row in rows.values())
        cycles = total('cycles')
        return dict(prompts=rows,decode_tokens=n,decode_tok_s=n/total('seconds'),
                    decode_with_prefill_tok_s=n/wall,wall_seconds=wall,
                    prefill_prompt_tokens=sum(map(len,prompts.values())),
                    nvml_avg_power_w=joules/wall,energy_j_per_tok=joules/n,
                    energy_tok_per_j=n/joules,energy_wh_run=joules/3600,
                    cycles=cycles,accepted_draft_tok_cycle=total('accepted')/cycles if spec else None,
                    emitted_tok_cycle=n/cycles if spec else None)

    def score(self,ids,threshold):
        self.reset()
        torch.cuda.synchronize()
        start = time.perf_counter()
        early = 0
        losses,tops = [],[]
        for x,y in zip(ids,ids[1:]):
            if threshold is None:
                logits = self.target(x)
            else:
                use_two = self.probe(x,threshold)
                early += int(use_two)
                logits = self.finish(use_two)
            z = logits.float()
            losses.append(z.logsumexp(0)-z[y])
            tops.append(z.argmax())
        nll = torch.stack(losses).double().mean().item()
        top = torch.stack(tops).tolist()
        elapsed = time.perf_counter()-start
        n = len(losses)
        return dict(threshold=threshold,ppl=math.exp(nll),tokens=n,early=early,
                    mean_k=4-2*early/n,seconds=elapsed,tok_s=n/elapsed),top


def benchmark(runner, prompts, monitor):
    runner.generate(next(iter(prompts.values())),False)
    base = runner.suite(prompts,monitor,False)
    repeat = runner.suite(prompts,monitor,False)
    spec = runner.suite(prompts,monitor,True)
    def diff(reference):
        return {key:sum(a!=b for a,b in zip(row['tokens'],reference['prompts'][key]['tokens'],strict=True))
                for key,row in base['prompts'].items()}
    return dict(control=base,repeat_mismatches=diff(repeat),mismatches=diff(spec),
                checked=sum(len(row['tokens']) for row in base['prompts'].values()),strict=spec,
                policy='Stage1B stable sparse order, argmax lowest ID, per_loop, M1 serial verification, fixed 48 positions',
                draft='T2 < 0.5, margin >= 1, otherwise pointer only. Always verify k4.')


def frontier(runner,ids):
    runner.score(ids[:8],.5)
    base,ref = runner.score(ids,None)
    points = [base]
    for threshold in (0.,.125,.25,.5,1.,2.,8.):
        row,top = runner.score(ids,threshold)
        row['mismatch_vs_fixed'] = sum(a!=b for a,b in zip(ref,top,strict=True))
        print(row,flush=True)
        points.append(row)
    for row in points:
        row['pareto'] = not any(p['tok_s']>=row['tok_s'] and p['ppl']<=row['ppl']
                                and (p['tok_s']>row['tok_s'] or p['ppl']<row['ppl']) for p in points)
    return dict(points=points, margin=runner.margin,
                scope='Stage1B WT2 first 256, 255 M1 teacher-forced steps incl CE and all probes. null=fixed k4.',
                policy='native k1/k2 probes, p=softmax(l2), v=l2-l1, T<threshold and margin>=1. Copy loop 2 into skipped slots.')
