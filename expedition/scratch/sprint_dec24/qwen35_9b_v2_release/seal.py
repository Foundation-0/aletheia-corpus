from pathlib import Path
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from protocol import grade,repeated
from telemetry import Sample,energy,ENERGY_STATUS
from validate import validate
import transformers,triton
modes=['base','opt','warn']
receipt='eval_r1_fused_receipt.json'
def gpu_record(name):
    nv=read(name+'.nvml.json')
    trace=nv.pop('samples')
    post=int(Path(name+'.mib').read_text())
    check(post<50 and nv['cleanup_bytes']==0 and nv['success'],name)
    return dict(**nv,post_exit_mib=post,peak_nvml_mib=max(x[-1] for x in trace),samples_count=len(trace),
                measured_hz=(len(trace)-1)/(trace[-1][0]-trace[0][0]))
def arm(name,mode):
    out=read(name+'-'+mode+'.json')
    d=out['decode']
    check(len(d['token_ids'])==128 and d['triple_repeat']==repeated([d['first_token']]+d['token_ids']),'tokens')
    stats=energy([Sample(*x) for x in d['trace']],d['start'],d['end'],128,d['source'])
    for k,v in stats.items():
        if k!='window': check(d[k]==v,k)
    examples=out['examples']
    for i,(key,r) in enumerate(examples.items()):
        check(r['passed']==(grade(i,r['text']) and r['eos']) and r['triple_repeat']==repeated(r['token_ids']),key)
    out['passed_prompts']=sum(r['passed'] for r in examples.values())
    out['sequences_with_triple_repeats']=sum(r['triple_repeat'] for r in examples.values())+d['triple_repeat']
    return out
def seal():
    validate()
    src=read('source-sha.json')
    for k,v in src.items(): check(v['sha256']==(BASE/k).readlink().name,k)
    check(set(src)==set(INDEX.values()),'shards')
    files={f.name:sha(f) for f in sorted(DEST.iterdir()) if f.name not in (receipt,'SHA256SUMS')}
    manifest=read(DEST/'quant_manifest.json')
    check(files['model.safetensors']==manifest['model_sha256'],'checkpoint changed')
    for k in ('config.json','LICENSE','tokenizer_config.json','tokenizer.json','vocab.json','merges.txt','chat_template.jinja'):
        check(sha(BASE/k)==files[k],k)
    par=read('parity-base.json')
    check(par['passed'] and par['runtime_sha256']==files['qwen35_spheremap.py'],'kernel')
    q=arm('ih4','base')
    b=arm('bf16','base')
    ex=q['examples']
    matched={k:ex[k]['token_ids']==b['examples'][k]['token_ids'] for k in ex}
    runs={}
    for mode in modes:
        check(read('diagnostic-'+mode+'.json')==read('diagnostic-base.json'),'diagnostics')
        check(read('parity-'+mode+'.json')==par,'kernel parity')
        a=arm('ih4',mode)
        check(a['examples']==ex and q['corpus']==a['corpus'] and all(q['decode'][k]==a['decode'][k] for k in ('token_ids','first_token')),'numerical parity')
        runs[mode]={k:a['decode'][k] for k in ('tok_s','nvml_avg_power_w','energy_j_per_tok','peak_nvml_mib','measured_hz')}
    records={k:gpu_record(k) for k in ['build-base','roundtrip-base']+[task+'-'+mode for task in ['parity','evaluate','diagnostic'] for mode in modes]}
    check(records['build-base']['peak_nvml_mib']<4096,'export budget')
    rr=read('roundtrip.json')
    check(rr['original']==225 and rr['decoded']==202 and rr['max_abs_sqnr_delta_db']<1e-4,'roundtrip')
    r4=dict(modes=['-I -B','-I -O -B','-I -B -W error'],parity='Same kernel results, packed chat logit hash, prompt tokens and 128-token greedy continuations. BF16 benchmark and full prompts measured once. BF16 corpus and P2 first-token diagnostic repeated in all modes.',packed_runs=runs)
    anchor=read('anchor.json')
    anchor['delta_file_bytes']=manifest['file_bytes']-anchor['published']['payload_bytes']
    anchor['delta_linear_bpw']=manifest['projection_bpw']-anchor['published']['linear_bpw']
    anchor['delta_mean_db']=manifest['sqnr_summary_db']['ih4']['mean']-anchor['mean_db']
    return dict(exact_prompt_parity_pass=all(matched.values()),release_status='HOLD' if not all(matched.values()) else 'pending audit',model=manifest['name'],file_sha256=files,upstream_sha256={k:v['sha256'] for k,v in src.items()},
        model_sha256_before_eval=manifest['model_sha256'],model_sha256_after_eval=files['model.safetensors'],
        energy_power_status=ENERGY_STATUS,hardware=records['build-base']['gpu'],torch=torch.__version__,
        transformers=transformers.__version__,triton=triton.__version__,execution=records,
        gdn_backend='Transformers PyTorch reference convolution and Gated DeltaNet',scope='Text inference, native precision small tensors, W8 embedding/head. CUDA only. Metal layout untested on device. H64 activation scratch then fused register dequantisation and reduction. Graph replay tested on projections only.',
        reference='Upstream text weights, CPU embedding lookup, first nine blocks and head resident, remaining 23 streamed. Both arms score the complete templated dialogue shifted by one with no padding, head chunks of 16. Greedy fixed-length benchmark after five tasks.',
        down_projection_analysis=read('exp2_qwen35_cliff_predictor.json'),protocol=read('protocol.json'),bf16=b,ih4=q,comparison=read('comparison.json'),exact_token_match=matched,
        r4=r4,diagnostic=read('diagnostic-base.json'),parity=par,roundtrip=rr,ancestry=anchor,decode_budget_pass=all(a['peak_nvml_mib']<=6656 for a in runs.values()))
if __name__=='__main__':
    out=seal()
    save('sealed-'+sys.argv[1]+'.json',out)
