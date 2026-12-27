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
    smi=read(name+'-'+mode+'.smi.json')
    check(max(v for _,v in smi)==out['peak_nvidia_smi_mib'],'smi peak')
    check(max(v for t,v in smi if d['start']<=t<=d['end'])==d['peak_nvidia_smi_mib'],'decode smi peak')
    check(out['nan_logits']==out['inf_logits']==0,'nonfinite')
    examples=out['examples']
    for i,(key,r) in enumerate(examples.items()):
        check(r['passed']==(grade(i,r['text']) and r['eos']) and r['triple_repeat']==repeated(r['token_ids']),key)
    out['passed_prompts']=sum(r['passed'] for r in examples.values())
    out['sequences_with_triple_repeats']=sum(r['triple_repeat'] for r in examples.values())+d['triple_repeat']
    return out
def seal():
    replay=validate()
    src=read('source-sha.json')
    check(set(src)==set(INDEX.values()),'source')
    for k,v in src.items(): check(v['sha256']==(BASE/k).readlink().name,k)
    files={f.name:sha(f) for f in sorted(DEST.iterdir()) if f.name not in (receipt,'SHA256SUMS')}
    manifest=read(DEST/'quant_manifest.json')
    check(files['model.safetensors']==manifest['model_sha256'],'checkpoint changed')
    for k in ('generation_config.json','tokenizer_config.json','tokenizer.json','chat_template.jinja'):
        check(sha(BASE/k)==files[k],k)
    cfg=read(DEST/'config.json')
    check(cfg['architectures']==['Gemma4ForCausalLM'] and cfg['model_type']=='gemma4_text','config')
    par=read('parity-base.json')
    check(par['passed'] and par['runtime_sha256']==files['gemma4_spheremap.py'],'kernel')
    for shape in set(tuple(c['shape']) for c in par['cases']):
        check({(r['m'],r['dtype']) for r in par['cases'] if tuple(r['shape'])==shape}==
              {(m,d) for m in [1,2,5,17] for d in ['torch.float32','torch.bfloat16']},'coverage')
    q=arm('ih4','base')
    b=arm('bf16','base')
    ex=q['examples']
    matched={k:ex[k]['token_ids']==b['examples'][k]['token_ids'] for k in ex}
    for a in [b,q]:
        check(a['examples']['P3']['passed'],'executable sieve')
        check(a['sequences_with_triple_repeats']==0,'repetition')
        check(a['corpus']['tokens']==len(read('protocol.json')['chat_ids'])-1,'shifts')
    runs={}
    tasks=['build-base','roundtrip-base','upstream-base']
    for mode in modes:
        check(read('parity-'+mode+'.json')==par,'kernel parity')
        a=arm('ih4',mode)
        check(a['examples']==ex and q['corpus']==a['corpus'] and all(q['decode'][k]==a['decode'][k] for k in ('token_ids','first_token')),'numerical parity')
        check(a['decode']['graph_exact_logits_steps']==128,'graph')
        runs[mode]={k:a['decode'][k] for k in ('tok_s','nvml_avg_power_w','energy_j_per_tok','peak_nvml_mib','measured_hz','graph_exact_logits_steps')}
        tasks.extend(['parity-'+mode,'evaluate-'+mode])
    diagnostics={}
    if not all(matched.values()):
        diagnostics=read('diagnostic-base.json')
        check(set(diagnostics)=={k for k,v in matched.items() if not v},'diagnosis')
        check([k for k in matched if not matched[k]]==['P3'],'unexpected divergence')
        import textwrap
        check(textwrap.dedent(ex['P3']['text'])==textwrap.dedent(b['examples']['P3']['text']),'indentation')
        a=diagnostics['P3']
        check(a['unpack_confirms'] and a['dense_ih4_bf16_embeddings']['id']==a['packed'],'independent decision')
        a['interpretation']='Only indentation differs. The difference persists with independent FP32 unpack and BF16 embedding tables and head, implicating IH-4 projection quantization.'
        tasks.append('diagnostic-base')
    records={k:gpu_record(k) for k in tasks}
    rr=read('roundtrip.json')
    check(rr['original']==338 and rr['decoded']==381 and rr['max_abs_sqnr_delta_db']<1e-4,'roundtrip')
    r4=dict(modes=['-I -B','-I -O -B','-I -B -W error'],parity='Same kernel results, packed chat logit hash, prompt tokens and 128-token greedy continuations. BF16 arm measured once.',packed_runs=runs)
    return dict(exact_prompt_parity_pass=all(matched.values()),release_status='staged locally',model=manifest['name'],file_sha256=files,upstream_sha256={k:v['sha256'] for k,v in src.items()},
        model_sha256_before_eval=manifest['model_sha256'],model_sha256_after_eval=files['model.safetensors'],
        energy_power_status=ENERGY_STATUS,hardware=records['build-base']['gpu'],torch=torch.__version__,
        transformers=transformers.__version__,triton=triton.__version__,execution=records,
        scope='Text only. SDPA and upstream Gemma4ForCausalLM. W8 tied embedding and CPU-pinned PLE. Native small tensors. All 379 IH-4 projections packed, 343 active. 18 shared layers reuse KV from 22 and 23. CUDA tested, Metal untested. H64 activation scratch followed by register-direct fused IH-4 GEMV.',
        reference='BF16 CPU PLE, tied embedding and blocks 0-23 on GPU, blocks 24-41 streamed from pinned CPU. Both arms score all shifted dialogue tokens with final cap and 16-row head chunks. Dynamic cache on five prompts. Short static cache for 128-step benchmark, packed graph checked against eager at every step. nvidia-smi polled every 50 ms and direct NVML at 100 Hz.',
        protocol=read('protocol.json'),bf16=b,ih4=q,comparison=read('comparison.json'),exact_token_match=matched,
        spectrum_check=dict(first_max_rel_diff=read(DEST/'cliff_predictor_receipt.json')['invariance']['max_rel_diff'],cpu_replay_max_rel_diff=replay,precision='FP64 Gram eigvalsh'),
        environment=dict(HF_HUB_OFFLINE=1,PYTORCH_CUDA_ALLOC_CONF='expandable_segments:True',guard='host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500'),
        r4=r4,diagnostic=diagnostics,parity=par,roundtrip=rr,
        upstream_text_crosscheck=read('upstream.json'),independent_chat=read('dense-chat.json'),
        diagnosis_method='First differing token replay using sequential trellis unpack, dense FP32 GEMMs with BF16 outputs, and a separate replay restoring BF16 embeddings and tied head. P3 loops dedented then indented in the supplied scaffold.',
        energy_note='Board power only. CPU and system energy excluded. Thermal conditions uncontrolled.')
if __name__=='__main__':
    save('sealed-'+sys.argv[1]+'.json',seal())
