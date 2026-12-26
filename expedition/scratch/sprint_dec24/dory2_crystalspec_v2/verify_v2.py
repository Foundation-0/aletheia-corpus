"""Measure a sealed build on the local GPU. No inherited benchmark values."""
from __future__ import annotations

from contextlib import contextmanager
import argparse
import ctypes as ct
import json
import sys
import threading
import time
from pathlib import Path

import torch as t
from transformers import AutoModelForCausalLM, AutoTokenizer

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_and_ablate_dory_v2 as b
from build_and_ablate_dory_v2 import V, HERE, check, door, write, GiB
sys.path[:0] = [str(HERE.parent / p) for p in ('dory2_e2e_crystalspec','dory2_lyap_su2_probe')]
from dory2_mixed_backend import NvmlMonitor, ENERGY_DISCLAIMER
import dory2_lyapunov_k1_to_k8 as lyap

STATUS = 'UNCONTROLLED_LAPTOP_NOT_CLAIMED'


class Telemetry(NvmlMonitor):
    def __init__(self):
        super().__init__(0)
        check(self.available, 'NVML missing')
        lib = self._lib
        self.temp = lib.nvmlDeviceGetTemperature
        self.temp.argtypes = [ct.c_void_p, ct.c_uint, ct.POINTER(ct.c_uint)]
        self.reasons = getattr(lib,'nvmlDeviceGetCurrentClocksEventReasons',None) or lib.nvmlDeviceGetCurrentClocksThrottleReasons
        supported = getattr(lib,'nvmlDeviceGetSupportedClocksEventReasons',None) or lib.nvmlDeviceGetSupportedClocksThrottleReasons
        self.reasons.argtypes = supported.argtypes = [ct.c_void_p,ct.POINTER(ct.c_ulonglong)]
        known = ct.c_ulonglong()
        check(supported(self._handle,ct.byref(known)) == 0, 'NVML supported bits')
        self.known = known.value
        self.phases = {}
        self.samples = []
        self.stop = threading.Event()
        self.start = time.perf_counter()
        self.thread = threading.Thread(target=self.sample,daemon=True)
        self.thread.start()

    def sample(self):
        deadline = self.start
        mask, temp = ct.c_ulonglong(), ct.c_uint()
        while not self.stop.is_set():
            stamp = time.perf_counter()
            if self.temp(self._handle,0,ct.byref(temp)) or self.reasons(self._handle,ct.byref(mask)):
                return
            self.samples.append([round(stamp-self.start,6),self.power_w(),temp.value,mask.value,self.used_vram_mib()])
            deadline += .01
            self.stop.wait(max(0,deadline-time.perf_counter()))

    @contextmanager
    def phase(self,name):
        t.cuda.synchronize()
        begin = len(self.samples)
        e0, start = self.total_energy_j(), time.perf_counter()
        row = {}
        yield row
        t.cuda.synchronize()
        elapsed = time.perf_counter()-start
        e1 = self.total_energy_j()
        samples = self.samples[begin:]
        check(samples and self.thread.is_alive(),'missing samples')
        power = sum(s[1] for s in samples)/len(samples)
        counter = e0 is not None and e1 is not None
        joules = e1-e0 if counter else elapsed*power
        row.update(seconds=elapsed,n_samples=len(samples),nvml_avg_power_w=power,
                   energy_wh_run=joules/3600,energy_method='NVML counter' if counter else 'sample mean',
                   peak_nvml_mib=max(s[4] for s in samples))
        if row.get('tokens'):
            row.update(tokens_per_second=row['tokens']/elapsed,energy_j_per_tok=joules/row['tokens'],
                       energy_tok_per_j=row['tokens']/joules)
        self.phases[name] = row
        print(name,row,flush=True)

    def finish(self):
        self.stop.set()
        self.thread.join()
        self.close()
        mask = 0
        for s in self.samples:
            mask |= s[3]
        return dict(energy_power_status=STATUS,disclaimer=ENERGY_DISCLAIMER,target_hz=100,
                   measured_hz=(len(self.samples)-1)/(self.samples[-1][0]-self.samples[0][0]),
                   gpu_temp_c=max(s[2] for s in self.samples),throttle_mask=mask,unknown_bits=mask & ~self.known,
                   peak_used_mib=max(s[4] for s in self.samples),phases=self.phases,
                   columns=['seconds','watts','temperature_c','clock_event_mask','used_mib'],samples=self.samples)


def gen12(model, tok, cache_type):
    answers = []
    _,expected = door.prompts()
    for index,(query,gold) in enumerate(door.TASKS):
        prompt = tok.apply_chat_template([dict(role='user',content=query+door.SUFFIX)],
                 add_generation_prompt=True,enable_thinking=True,medium_effort=True,tokenize=False)
        ids = tok(prompt,add_special_tokens=False,return_tensors='pt').input_ids
        check(ids[0].tolist() == expected[index], 'prompt drift')
        generated, end = [], None
        with cache_type('last_loop') as cache:
            x = ids.cuda()
            for step in range(1024):
                y = model._step(x,cache,4).argmax(-1)
                token = y.item()
                if token in door.EOS:
                    end = token
                    break
                generated.append(token)
                x = y[:,None]
        text = tok.decode(generated,skip_special_tokens=False)
        grade = door.grade(text,end,gold)
        answers.append(dict(tokens=len(generated)+int(end is not None),gold=gold,**grade))
        print('generation',index+1,grade['correct'],len(generated),flush=True)
    return dict(correct=sum(x['correct'] for x in answers),tasks=answers,all_eos=all(x['eos'] is not None for x in answers))


def decode(model,cache_type,ids,n):
    result = []
    with cache_type('last_loop') as cache:
        x = ids
        for _ in range(n):
            x = model._step(x,cache,4).argmax(-1)[:,None]
            result.append(x)
    return t.cat([ids,*result],1)


def timed_greedy(model,cache_type,ids,nv,n):
    decode(model,cache_type,ids,3)
    model.generate_self_spec(ids,3,eos_token_id=None)
    model.generate_direct_margin(ids,3,eos_token_id=None)
    with nv.phase('greedy_k4') as stats:
        baseline = decode(model,cache_type,ids,n)
        stats['tokens'] = n
    return baseline


def benchmark(model,cache_type,ids,nv):
    n = 64
    baseline = timed_greedy(model,cache_type,ids,nv,n)
    repeated = decode(model,cache_type,ids,n)
    with nv.phase('self_spec') as stats:
        spec,accept = model.generate_self_spec(ids,n,eos_token_id=None,return_stats=True)
        stats['tokens'] = n
    with nv.phase('direct_margin') as stats:
        early,exit_info = model.generate_direct_margin(ids,n,tau=1.,eos_token_id=None,return_stats=True)
        stats['tokens'] = n
    tie = sys.modules[model.__class__.__module__]._greedy
    ties = t.tensor([[0.,1.,1.]],device='cuda').expand(n,-1)
    return dict(tokens=n,repeat_flips=(baseline!=repeated).sum().item(),tie_flips=(tie(ties)!=1).sum().item(),
                speculative_mismatches=(baseline!=spec).sum().item(),direct_margin_differences=(early!=baseline).sum().item(),
                tau=1.,**accept,**exit_info)


def retrieval_inputs(tok):
    corpus = json.loads((b.S/'cal_eval_corpora.json').read_text())
    def ids(text):
        return tok(text,add_special_tokens=False)['input_ids']
    hay = ids(corpus['wt2_eval_text']+'\n'+corpus['c4_eval_text'])
    code = str(100000+(314159+8192*37)%899999)
    needle = ids(f'\n[IMPORTANT RECORD: The secret verification passkey for Vault-Alpha is {code}. Remember {code}.]\n')
    query = ids('\nQuestion: Based on the text above, what is the exact 6-digit secret verification passkey for Vault-Alpha?\nAnswer: The passkey is ')
    size = 8192-len(needle)-len(query)-1
    start = 512 % max(len(hay)-size-1,1)
    body = hay[start:start+size]
    probe = [1]+body[:size//2]+needle+body[size//2:]+query
    wt = tok(corpus['wt2_eval_text'],add_special_tokens=True)['input_ids']
    check(len(probe)==8192 and len(wt)>=9216,'long input')
    return code,t.tensor([probe]),t.tensor([wt[:9216]])


def passkey(model,tok,cache_type,mode,code,probe):
    with cache_type(mode) as cache:
        for x in probe.cuda().split(256,1):
            logits = model._step(x,cache,4)
        tokens = []
        for _ in range(16):
            y = logits.argmax(-1)
            tokens.append(y.item())
            if tokens[-1] in door.EOS:
                break
            logits = model._step(y[:,None],cache,4)
        answer = tok.decode(tokens,skip_special_tokens=True).strip()
        check(cache.key_cache and cache.value_cache and all(
            x.dtype == t.bfloat16 for table in (cache.key_cache,cache.value_cache)
            for x in table.values()), 'expected BF16 KV')
        return dict(hit=answer.startswith(code) and not answer[len(code):len(code)+1].isdigit(),
                    answer=answer,kv_bytes=cache.kv_bytes(),kv_dtype=cache.kv_cache_dtype)


def long_test(model,tok,cache_type):
    code,probe,stream = retrieval_inputs(tok)
    out = {}
    reference = []
    for mode in ('per_loop','last_loop'):
        out[mode] = passkey(model,tok,cache_type,mode,code,probe)
        with cache_type(mode) as cache:
            for x in stream[:,:8192].cuda().split(256,1):
                logits = model._step(x,cache,4)
            metrics = []
            for i,y in enumerate(stream[:,8192:].cuda().split(1,1)):
                p = logits.log_softmax(-1)
                if mode=='per_loop':
                    reference.append(logits.cpu())
                base = reference[i].cuda()
                metrics.append(door.metric(logits,y[:,0],base))
                if i<1023:
                    logits = model._step(y,cache,4)
            score = t.cat(metrics).double().mean(0).tolist()
            out[mode].update(ar_tokens=1024,nll=score[0],kl_vs_per_loop=score[1],
                             flips=round(1024*(1-score[2])))
    return out


def contraction(model, corpora):
    results = {}
    for mode in ('clamped_k4','native_rescaled'):
        conds,_ = lyap._build_conds_for_mode(model.model,mode,8)
        chords = {k:[] for k in range(5,9)}
        angles = {k:[] for k in chords}
        for i,name in enumerate(('wt2','math')):
            x = lyap._run_input_block(model,corpora[name][:1].cuda())
            states = [x]
            for j,c in enumerate(conds):
                states.append(lyap._run_single_loop(model,states[-1],x,c,j,8))
            for seed in (-1,0,1,2):
                z,_ = lyap._tangent_geodesic_kick(states[4],0 if seed<0 else .01,100*max(seed,0)+i)
                for j in range(4,8):
                    z = lyap._run_single_loop(model,z,x,conds[j],j,8)
                    if seed<0:
                        check(t.equal(z,states[j+1]),'zero kick drift')
                    else:
                        m = lyap._sphere_metrics(z,states[j+1])
                        chords[j+1].append(m['chord_mean'])
                        angles[j+1].append(m['geo_mean'])
        results[mode] = lyap._compute_lyapunov_summary(chords,angles,4,.01)
    return results


@t.inference_mode()
def verify(report, metrics, *, directory=V, diagnostic=False):
    arm = b.EQ if diagnostic else report['winner']
    if diagnostic:
        check(directory.resolve().is_relative_to('/tmp') and report['winner'] is None
              and report['status']=='NO_DOMINANT_ARM', 'invalid diagnostic build')
    else:
        check(directory==V and arm and report['status']=='AWAITING_VERIFICATION','invalid release')
    _,corpora,blocks = b.data()
    base,_merged = b.source()
    # Regenerate BF16 logit references outside the release peak window.
    refs = b.bf16_logits(base, blocks)
    del base,_merged
    b.clear()
    t.cuda.reset_peak_memory_stats()
    t.cuda.set_per_process_memory_fraction(4.2*GiB/t.cuda.get_device_properties(0).total_memory)
    nv = Telemetry()
    try:
        with nv.phase('load'):
            model = AutoModelForCausalLM.from_pretrained(str(directory),trust_remote_code=True,
                     local_files_only=True,dtype=t.bfloat16,device_map={'':'cuda:0'}).eval()
            tok = AutoTokenizer.from_pretrained(str(directory),trust_remote_code=True,local_files_only=True)
            cache_type = sys.modules[model.__class__.__module__].Dory2Cache
            with b.safe_open(directory/'model.safetensors',framework='pt') as f:
                for k,v in model.state_dict().items():
                    check(v.dtype==f.get_tensor(k).dtype,'dtype drift '+k)
        with nv.phase('heldout'):
            row = b.evaluate(model,corpora,blocks,refs)
            metrics['quality'] = row
            check(row['ppl']==report['arms'][arm]['ppl'], 'staging drift')
            check(row['eval12']==report['arms'][arm]['eval12'], 'EVAL_12 drift')
        ids = corpora['wt2'][:1,:64].cuda()
        metrics['decode'] = benchmark(model,cache_type,ids,nv)
        with nv.phase('lyapunov'):
            metrics['lyapunov'] = contraction(model,corpora)
        with nv.phase('gen12') as stats:
            metrics['gen12'] = gen12(model,tok,cache_type)
            stats['tokens'] = sum(x['tokens'] for x in metrics['gen12']['tasks'])
        with nv.phase('long_context'):
            metrics['long'] = long_test(model,tok,cache_type)
        measured = row | dict(gen12=metrics['gen12'], long=metrics['long'],
                              greedy_tps=nv.phases['greedy_k4']['tokens_per_second'])
        metrics['dominates'] = b.compare(measured,report['arms'][b.REF],report['arms'][b.ANC])
        metrics['comparisons'] = measured['comparisons']
        with nv.phase('kv_precision'):
            for dtype in ('q4_0','int4'):
                try:
                    cache_type('last_loop', dtype)
                except ValueError:
                    continue
                raise RuntimeError('unsafe KV precision allowed')
            with cache_type('last_loop','q8_0') as cache:
                first = model._step(ids,cache,4)
                second = model._step(first.argmax(-1,keepdim=True),cache,4)
                check(cache.key_cache and cache.value_cache and all(
                    x.dtype == t.int8 for table in (cache.key_cache,cache.value_cache)
                    for x in table.values()) and t.isfinite(second).all().item(), 'invalid Q8 KV')
                metrics['kv_precision'] = dict(q4_rejected=True,q8_bytes=cache.kv_bytes())
            del first, second
        metrics['peak_bytes'] = t.cuda.max_memory_allocated()
    finally:
        write(HERE/'diagnostic_NVML.json' if diagnostic else V/'NVML_TELEMETRY.json',nv.finish())
        write(HERE/('diagnostic_partial.json' if diagnostic else 'verification_partial.json'),metrics)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--selected-release', action='store_true',
                        help='Verify the explicitly selected Pareto release')
    args = parser.parse_args()
    report = json.loads((b.EXPORT_REPORT if args.selected_release else b.RESULT).read_text())
    check(report['status']=='AWAITING_VERIFICATION' and report['winner'],'no selected build')
    if args.selected_release:
        check(report['winner']==b.P8, 'unexpected approved release')
    check(b.sha(V/'model.safetensors')==report['manifest']['model_sha256'],'file hash')
    b.init_gpu()
    metrics = dict(model_sha256=report['manifest']['model_sha256'],energy_power_status=STATUS,
                   gpu=t.cuda.get_device_name(),torch=t.__version__,prior_bf16_adaptation=json.loads(
                   (b.A/'TRAINING_METRICS.json').read_text())['prior_bf16_adaptation'])
    verify(report,metrics)
    b.clear()
    metrics['end_allocated_bytes'] = t.cuda.memory_allocated()
    metrics['pass'] = ((args.selected_release or metrics['dominates']) and
        metrics['end_allocated_bytes']==0 and metrics['gen12']['correct']==12 and
        metrics['lyapunov']['clamped_k4']['per_k']['k8']['lambda_L_cum'] < 0 and
        all(x['hit'] for x in metrics['long'].values()) and
        all(metrics['decode'][k]==0 for k in ('repeat_flips','tie_flips','speculative_mismatches'))
        and metrics['peak_bytes']<=4.2*GiB)
    write(V/'TRAINING_METRICS.json',metrics)
    check(metrics['pass'],'release verification failed')
    print(f"PASS peak_allocated_bytes={metrics['peak_bytes']} "
          f"end_allocated_bytes={metrics['end_allocated_bytes']}", flush=True)
