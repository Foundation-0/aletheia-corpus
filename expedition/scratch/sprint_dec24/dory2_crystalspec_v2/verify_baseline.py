"""Measure a reference checkpoint with the same runtime and probes as verify_v2."""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_v2 as v
from verify_v2 import b, t


@t.inference_mode()
def measure(arm, result):
    _, corpora, _ = b.data()
    tok = v.AutoTokenizer.from_pretrained(str(b.A), trust_remote_code=True, local_files_only=True)
    cache_type = b.runtime.Dory2Cache
    if arm == b.REF:
        weights, merged = b.source()
        del merged
        cfg = b.CFG | {'crystalspec_quant_config': None}
        result['revision'] = b.BASE.name
    else:
        path = b.A/'model.safetensors'
        result['sha256'] = b.sha(path)
        b.check(result['sha256'] == '439fdbb2e8a9ca90b71852d5be223aeb5bb6a39bd8c627ab75506f30ca64885a',
                'prototype changed')
        weights, cfg = b.load_file(path), b.CFG
    result['payload_bytes'] = sum(w.nbytes for w in weights.values())
    result['streamed'] = arm == b.REF
    model = b.model_for(cfg, weights, result['streamed'])
    ids = corpora['wt2'][:1,:64].cuda()
    nv = v.Telemetry()
    try:
        generated = v.timed_greedy(model, cache_type, ids, nv, 64)
        result['greedy'] = generated[0,64:].tolist()
        with nv.phase('lyapunov'):
            result['lyapunov'] = v.contraction(model, corpora)
        with nv.phase('passkey'):
            code, probe, _ = v.retrieval_inputs(tok)
            result['long'] = {mode: v.passkey(model,tok,cache_type,mode,code,probe)
                              for mode in ('per_loop','last_loop')}
        with nv.phase('gen12') as stats:
            result['gen12'] = v.gen12(model,tok,cache_type)
            stats['tokens'] = sum(x['tokens'] for x in result['gen12']['tasks'])
        result['peak_bytes'] = t.cuda.max_memory_allocated()
    finally:
        trace = nv.finish()
        b.write(b.HERE/(arm+'_NVML.json'),trace)
        result['telemetry'] = {k:x for k,x in trace.items() if k!='samples'}
        b.write(b.HERE/(arm+'.json'),result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('arm', choices=[b.REF,b.ANC])
    arm = parser.parse_args().arm
    b.init_gpu()
    result = dict(arm=arm,gpu=t.cuda.get_device_name(),torch=t.__version__)
    measure(arm,result)
    b.clear()
    result['end_allocated_bytes'] = t.cuda.memory_allocated()
    b.write(b.HERE/(arm+'.json'),result)
    print(arm, result['gen12']['correct'], result['long'], result['end_allocated_bytes'])
