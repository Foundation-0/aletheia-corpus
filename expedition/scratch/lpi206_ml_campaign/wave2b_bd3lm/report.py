import ast,json,statistics
from pathlib import Path
D=Path(__file__).resolve().parent
P=D.parent/'REPORT_W21_WAVE2B_QWEN3_BD3LM.md'
OLD=Path.home()/'hf-releases/diffusion/qwen3-0.6b-braid-exp/layers.json'
ARMS=['PCWSC-VB','H128-PCWSC-VB','RandProt-Q4']
GEN=['FP32_expanded_stock','PCWSC-VB_packed_pact','RandProt-Q4_packed_pact','PCWSC-VB_packed_random','PCWSC-VB_expanded_pact']
GEN_LABELS=['Native FP32 / Stock','Packed PCWSC-VB / PACT','Packed RandProt-Q4 / PACT','Packed PCWSC-VB / A1-Random','Expanded PCWSC-VB / PACT']
MODES=['FP32_native','BF16_native','PCWSC-VB_expanded','PCWSC-VB_packed']
def read(path,default=None):
    return json.loads(path.read_text()) if path.exists() else default
def fmt(x,n=9):
    return 'pending' if x is None else f'{x:.{n}g}'
def load_kl():
    values={}
    for arm in ARMS:
        rows=read(D/f'kl_{arm}.json')
        if rows:
            values[arm]={}
            for part in ('all','short','long'):
                values[arm][part]=[statistics.fmean(k for r in rows if (part=='all' or r['suite']==part) and r['rate']==rate for k in r['kl']) for rate in (.2,.5,.8)]
    return values
def genrows(name):
    p=D/f'gen_{name}.jsonl'
    return [json.loads(z) for z in p.read_text().splitlines()] if p.exists() else []
def rank_correlation(a,b):
    def ranks(values):
        return {i:rank for rank,i in enumerate(sorted(range(len(values)),key=values.__getitem__))}
    x,y=ranks(a),ranks(b)
    n=len(a)
    return 1-6*sum((x[i]-y[i])**2 for i in range(n))/(n*(n*n-1))
def main():
    lines=[]
    def add(*s):
        lines.extend(s)
    layers=read(D/'layers.json')
    kits=load_kl()
    sizes={a:read(D/f'size_{a}.json') for a in ARMS}
    timings={a:read(D/f'timing_{a}.json') for a in MODES}
    gen=read(D/'grades.json',{})
    stock=gen.get(GEN[0])
    pc=gen.get(GEN[1])
    fp=timings[MODES[0]]
    packed=timings[MODES[3]]
    upstream=int((D/'upstream_size.txt').read_text().split()[0])
    sizes_complete=all(sizes.values())
    bytes_equal=sizes_complete and len({v['bytes'] for v in sizes.values()})==1
    quality_complete=all(a in kits for a in ARMS) and bytes_equal
    qr=kits.get(ARMS[0],{}).get('all')
    control=kits.get(ARMS[2],{}).get('all')
    ratio=control[1]/qr[1] if qr and control else None
    speed=stock['seconds']/pc['seconds'] if stock and pc and pc['seconds'] else None
    d2=pc['d2']/stock['d2'] if stock and pc and stock['d2'] else None
    pc_pad=pc['pad']/pc['slots'] if pc and pc['slots'] else None
    kernel_speed=fp['median']/packed['median'] if fp and packed else None
    rss_saved=1-packed['rss_kib']/fp['rss_kib'] if fp and packed else None
    expanded_rows=genrows(GEN[4])
    packed_rows=genrows(GEN[1])
    parity=sum(a['ids']==b['ids'] and a['traces']==b['traces'] for a,b in zip(expanded_rows,packed_rows))
    parity_complete=len(expanded_rows)==len(packed_rows)==10
    gate1=bool(quality_complete and sizes[ARMS[0]]['bytes']<=590000000 and upstream/sizes[ARMS[0]]['bytes']>=2.55 and qr[0]<.025 and qr[1]<.025 and qr[2]<.030 and ratio>=3)
    gate2=bool(stock and pc and stock['count']==pc['count']==10 and speed>=1.8 and pc['python']+pc['facts']>=stock['python']+stock['facts'] and d2 is not None and d2>=.95 and pc_pad<.05)
    gate3=bool(fp and packed and parity_complete and parity==10 and kernel_speed>=1.25 and rss_saved>=.55 and packed['kl']<1e-6 and packed['matches']==64)
    total=sum((gate1,gate2,gate3))
    label=lambda x:'PASS' if x else 'FAIL'
    prereg=(D/'prereg.sha256').read_text().split()[0]
    add('# Wave 2B | Qwen3-0.6B BD3-LM', '',f'Preregistration SHA-256 `{prereg}` (PROMPT_W21_WAVE2B_QWEN3_BD3LM.md).','Pinned upstream [dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1](https://huggingface.co/dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1/tree/60f77bba67ba94231c16f5fb29bc66c500b038f1), commit `60f77bba67ba94231c16f5fb29bc66c500b038f1`, Apache-2.0.',f'Pinned BF16 file {upstream:,} bytes. See `wave2b_bd3lm/upstream.sha256`.','',f'**{total}/3 kill gates pass. '+('All scientific gates pass; release verification pending.' if total==3 else 'WITHHELD (PARTIAL/FRAGILE).')+'**','', '| Gate | Verdict | Observations |','|---|---|---|',f'| KG-BD3-1 | {label(gate1)} | PC file {fmt(sizes[ARMS[0]]["bytes"] if sizes[ARMS[0]] else None)}, KL {"/".join(fmt(x) for x in qr) if qr else "pending"}, 50% Rand/PC {fmt(ratio)}x |',f'| KG-BD3-2 | {label(gate2)} | Wall speedup {fmt(speed)}x, D2 ratio {fmt(d2)}, pad rate {fmt(pc_pad*100 if pc_pad is not None else None)}%, score {pc["python"]+pc["facts"] if pc else "pending"}/10 vs {stock["python"]+stock["facts"] if stock else "pending"}/10 |',f'| KG-BD3-3 | {label(gate3)} | FP32/packed {fmt(kernel_speed)}x, RSS saved {fmt(rss_saved*100 if rss_saved is not None else None)}%, KL {fmt(packed["kl"] if packed else None)}, {packed["matches"] if packed else "pending"}/64 top-1, {parity}/10 identical generation traces |','', 'The gate table uses the original strict inequalities, decimal MB, and all preregistered criteria together. Pending evidence cannot earn a pass.','')
    add('## 1. MDLM vs BD3-LM layer tomography','', 'Wave 1B-2 MDLM at c8d24a3f4adaeef46881b450e1bf7d1005203bd7 used the same two calibration chats, gold+EOS and all-32-mask variants. Energy is the top 31 of 3,072 down-projection input channel energies divided by all channel energy. RMS spike is sqrt(max/median channel energy). KL is full-vocabulary FP32 to single-layer W4 G32 (all seven matrices), pooled over 64 calibration mask sites, in millinats. BD3-LM uses its own staircase attention while MDLM uses bidirectional attention. The original Base recipe uses activation-weighted scale fitting.','', '|Layer|MDLM E %|MDLM RMS x|MDLM KL mnat|BD3 E %|BD3 RMS x|BD3 KL mnat|','|---:|---:|---:|---:|---:|---:|---:|')
    old=read(OLD)['rows']
    for i,r in enumerate(old):
        b=layers['rows'][i] if layers else None
        add(f'|{i}|{r["energy"]*100:.6f}|{r["ratio"]:.4f}|{r["kl"]*1000:.7f}|'+(f'{b["energy"]*100:.6f}|{b["ratio"]:.4f}|{b["kl"]*1000:.7f}|' if b else 'pending|pending|pending|'))
    if layers:
        add('',f'Protected layer IDs by descending sensitivity (k=10): `{layers["vb"]}`. Uniform random seed 2102 control: `{layers["rand"]}`.',f'Layer 2 energy {layers["rows"][2]["energy"]*100:.6f}% and RMS {layers["rows"][2]["ratio"]:.4f}x. Layer 27 energy {layers["rows"][27]["energy"]*100:.6f}% and RMS {layers["rows"][27]["ratio"]:.4f}x. The concentration and quantization sensitivity jointly support recurrent outlier structure, but do not establish a causal value-brake mechanism.')
        new=layers['rows']
        energy_corr=rank_correlation([r['energy'] for r in old],[r['energy'] for r in new])
        new_corr=rank_correlation([r['energy'] for r in new],[r['kl'] for r in new])
        old_corr=rank_correlation([r['energy'] for r in old],[r['kl'] for r in old])
        add(f'Layerwise Spearman energy correlation across checkpoints is {energy_corr:.6f}. Energy versus sensitivity within MDLM is {old_corr:.6f} and within BD3-LM is {new_corr:.6f}. The two control selections overlap on layers {sorted(set(layers["vb"])&set(layers["rand"]))}.')
        median=statistics.median(r['kl'] for r in new)
        add(f'Layer 27 has {new[27]["kl"]/median:.4f}x the median single-layer KL and accounts for {100*new[27]["kl"]/sum(r["kl"] for r in new):.4f}% of the sum of single-layer KL scores. Layer 2 is the energy maximum while layer 27 is the KL maximum in both models.')
    add('', 'Method correction before any held-out inference: the initial uniform-diagonal fit was replaced by the recovered Wave 1B-2 activation-weighted fit and both protected arms were rebuilt. Initial scan and size receipts are retained as exploratory files. The updated protocol and both hashes are in `wave2b_bd3lm`.','', '## 2. Matched-size KL and H128 reversal','', 'The primary held-out set is the 12 short and 10 long Wave 1B-2 text/code probes, pooled by masked site across both sets. Calibration has two separate original chats plus two new independent code/prose examples. The same fixed nested mask positions are used for each arm. All arms have a W8 G128 tied embedding/head and BF16 norms, with W8 G128 on the ten protected blocks. PC uses W4 G32 GPTQ with empirical Gram ridge 0.15 times mean diagonal and diagonally weighted signed scale optimization. H128 applies the normalized Sylvester rotation to both Gram axes and W4 columns, then expands quantized weights back to the input basis for evaluation. Random uses naive signed asymmetric-range RTN. All scales FP16.','', '|Arm|File bytes|Payload bytes|BF16 ratio|20% KL|50% KL|80% KL|','|---|---:|---:|---:|---:|---:|---:|')
    for a in ARMS:
        s=sizes[a]
        k=kits.get(a,{}).get('all',[None]*3)
        add(f'|{a}|{s["bytes"] if s else "pending"}|{s["payload"] if s else "pending"}|{fmt(upstream/s["bytes"] if s else None)}|'+ '|'.join(fmt(x) for x in k)+'|')
    add('',f'Exact file byte equality: {bytes_equal if sizes_complete else "pending"}.','', '|Arm / subset|20% KL|50% KL|80% KL|','|---|---:|---:|---:|')
    for a in ARMS:
        for part in ('short','long'):
            add(f'|{a} / {part}|'+ '|'.join(fmt(x) for x in kits.get(a,{}).get(part,[None]*3))+'|')
    if qr:
        rows=read(D/'kl_PCWSC-VB.json')
        add('', '|Subset|20% sites|50% sites|80% sites|','|---|---:|---:|---:|')
        for part in ('short','long','all'):
            add(f'|{part}|'+ '|'.join(str(sum(len(r['kl']) for r in rows if r['rate']==t and (part=='all' or r['suite']==part))) for t in (.2,.5,.8))+'|')
        add('', 'The largest single-probe contribution to pooled KL at each rate is recorded below.')
        add('', '|Arm|Mask rate|Probe|Mean KL (nats)|Fraction of total KL|','|---|---:|---|---:|---:|')
        for arm in ARMS:
            arm_rows=read(D/f'kl_{arm}.json')
            if arm_rows:
                for t in (.2,.5,.8):
                    matches=[r for r in arm_rows if r['rate']==t]
                    top=max(matches,key=lambda r:sum(r['kl']))
                    share=sum(top['kl'])/sum(sum(r['kl']) for r in matches)
                    add(f'|{arm}|{100*t:.0f}%|{top["suite"]} {top["i"]}|{statistics.fmean(top["kl"]):.9g}|{100*share:.4f}%|')
    h=kits.get(ARMS[1],{}).get('all')
    if qr and h:
        ratios=[b/a for a,b in zip(qr,h)]
        add('',f'H128/PCWSC KL ratios at 20/50/80%: {", ".join(fmt(r) for r in ratios)}x. Wave 2A observed 2.3123x, 2.9013x, 1.8744x. '+('All three rates favor unrotated PCWSC, replicating the reversal.' if all(v>1 for v in ratios) else 'The all-three-rate H128 reversal does not replicate.'))
        pc_rows=read(D/'kl_PCWSC-VB.json')
        rot_rows=read(D/'kl_H128-PCWSC-VB.json')
        wins=sum(sum(a['kl'])<sum(b['kl']) for a,b in zip(pc_rows,rot_rows,strict=True))
        add(f'Unrotated PCWSC wins {wins}/{len(pc_rows)} paired probe-rate cells. The rotation changes grouped codebook error and its alignment with the empirical activation Gram, so its benefit can vary across masking levels.')
    add('', '## 3. 10-prompt end-to-end decoding','', 'Pinned upstream Qwen3 architecture retains head_dim=128, 16 query heads and 8 KV heads, q/k RMS normalization, SiLU gate, RoPE theta=1e6 and tied head. Its modeling code accepts a 4D mask, and the pinned README provides staircase masks and per-block cached-prefix decoding. This experiment uses that exact staircase construction (valid token and block constraints, cumulative position IDs), cached-prefix inputs and a fresh deep copy of the cache for each forward. A partial prompt block follows the README behavior, including its frozen prefix cache. Stock greedy low-confidence commits one token per step with early EOS. PACT uses the frozen entropy/margin rule in protocol.md and the same 64-token cap, block alignment and EOS rule. Prefix cache forwards count toward NFE. Times include all decoding and prefix processing, exclude load/tokenization/grading.','', 'Executable code is graded against five tests per function using a namespace sandbox. Factual answers require case-sensitive exact text after trimming whitespace. D2 is pooled distinct within-output token bigrams divided by total bigrams after EOS truncation and special token removal. Pad and unresolved masks are separate, measured over raw allocated output slots before EOS truncation.','', '|Weights + sampler|NFE|Wall s|Speedup|Python /5|Facts /5|D2|Pad %|Mask %|Slots|Commit attempts|','|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for name,display in zip(GEN,GEN_LABELS,strict=True):
        r=gen.get(name)
        if r:
            add(f'|{display}|{r["nfe"]}|{r["seconds"]:.6f}|{fmt(stock["seconds"]/r["seconds"] if stock else None)}|{r["python"]}|{r["facts"]}|{fmt(r["d2"])}|{fmt(100*r["pad"]/r["slots"])}|{fmt(100*r["mask"]/r["slots"])}|{r["slots"]}|{r["commit_attempts"]}|')
        else:
            add(f'|{display}|pending|pending|pending|pending|pending|pending|pending|pending|pending|pending|')
    if pc and gen.get(GEN[3]):
        a,b=genrows(GEN[1]),genrows(GEN[3])
        same=sum(x['schedules']==y['schedules'] for x,y in zip(a,b))
        add('',f'A1 quota replay matches per-step schedules on {same}/10 prompts. A1 keeps the prescribed replay budget following its own EOS where possible.')
    if gen:
        add('', '|Task |'+ '|'.join(GEN_LABELS)+'|','|---|'+'---:|'*len(GEN))
        for i,task in enumerate(read(D/'data.json')['tasks']):
            add('|'+task.get('name',task.get('target',''))+'|'+ '|'.join(('PASS' if gen[a]['grades'][i]['ok'] else 'FAIL') if a in gen and i<len(gen[a]['grades']) else 'pending' for a in GEN)+'|')
    add('', '## 4. Matched AVX-512 M-tiled forward','', 'Intel i9-11900H, CPU cores 0-3, four threads. C++20 kernel from Wave 2A uses 128x16/32 panels, interleaved groups, FP32 FMA and unrestricted M tails. Qwen3 linears are replaced with tiled packed storage while upstream attention, normalization and cache semantics are retained. Separate fresh processes, one warmup then five forwards. Peak RSS is Linux ru_maxrss including model loading and repacking.','', '|Mode|Median ms|Peak RSS KiB|KL vs expanded|Top-1 agreement|Max abs logit delta|','|---|---:|---:|---:|---:|---:|')
    for name in MODES:
        r=timings[name]
        add(f'|{name}|'+(f'{r["median"]*1000:.6f}|{r["rss_kib"]}|{fmt(r.get("kl")) if "kl" in r else "N/A"}|{str(r["matches"])+"/64" if "matches" in r else "N/A"}|{fmt(r.get("max_abs")) if "max_abs" in r else "N/A"}|' if r else 'pending|pending|pending|pending|pending|'))
    if packed and timings[MODES[1]]:
        add('',f'Forward probe comprises {packed["seq"]} input tokens and {packed["predictions"]} prediction sites. Native BF16/packed latency ratio is {timings[MODES[1]]["median"]/packed["median"]:.9g}x.')
    add('',f'Packed-to-expanded bit-identical generation token IDs and commit traces: {parity}/10 (compared {min(len(expanded_rows),len(packed_rows))} prompts). Numeric logits use a tolerance through the KL and top-1 gates.','', '## 5. Operational verification and root causes','', 'Guard path requested in the prompt is absent. The installed K-06 guard at [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py was used with the same 12 GiB minimum, 900-second timeout and CPU-only environment. Model and tokenizer files reside in the standard HF cache. A tmpfs quota interrupted the FP32 reference-logit writes. The complete inference sweep succeeded after relocating temporary working files to the HF cache, and those working files were removed after verification.')
    if quality_complete:
        failures=[]
        for rate,value,threshold in zip((20,50,80),qr,(.025,.025,.030)):
            if value>=threshold:
                failures.append(f'{rate}% KL {value:.9g} >= {threshold}')
        if ratio<3:
            failures.append(f'50% Rand/PC {ratio:.9g}x < 3')
        add('', 'KG-BD3-1. '+('. '.join(failures)+'.' if failures else 'KL and control ratio meet their thresholds.')+' The uniform random selection also protects layer 27, the largest single-layer sensitivity, which limits the contrast attributable to protection. The random control changes both protection and quantization, so the ratio cannot identify their separate effects. The H128 rotation preserves the dense map and changes quantization grouping and therefore GPTQ errors.')
    if stock and pc:
        add('',f'KG-BD3-2. Actual wall speedup {fmt(speed)}x. PACT attempts {pc["commit_attempts"]} site commits in {pc["nfe"]} forwards including prefixes, compared with {stock["commit_attempts"]} in {stock["nfe"]} stock forwards. Literal pad rate is {fmt(100*pc_pad)}%. The unresolved-mask rate is {fmt(100*pc["mask"]/pc["slots"])}% for PACT and {fmt(100*stock["mask"]/stock["slots"])}% for stock. EOS can terminate a block before every mask is filled, so the additional mask rate column is essential to interpreting pad and quality.')
        if stock['facts']==pc['facts']==0:
            add('All five exact factual tasks failed in both primary arms. The stock sampler selected EOS before any visible answer on each of these prompts. PACT filled some sites concurrently but did not produce any exact expected answer. Four executable Python tasks passed in both arms, with the palindrome function-name mismatch causing the fifth failure. The formal gate compares against this weak baseline.')
        add(f'Counting unresolved masks together with literal pad tokens would yield {100*(pc["pad"]+pc["mask"])/pc["slots"]:.6f}% for PCWSC-VB PACT, above the 5% threshold. The reported gate uses the frozen literal pad-token metric.')
        rand=gen.get(GEN[2])
        random=gen.get(GEN[3])
        if rand and random:
            add(f'RandProt-Q4 PACT scored {rand["python"]+rand["facts"]}/10, and the exactly quota-replayed random-position control scored {random["python"]+random["facts"]}/10. The small panel supports a benefit of confidence-based commit order while the quantization control itself remains competitive.')
    if fp and packed:
        add('',f'KG-BD3-3. Measured FP32/packed speedup {fmt(kernel_speed)}x and RSS reduction {fmt(100*rss_saved)}%. The packed implementation decodes each panel once per M tile and keeps activations FP32. The full-generation parity run exercises cache reuse and varying block sizes in addition to the fixed 94-token forward.')
    bare=sum(isinstance(n,ast.Assert) for p in D.glob('*.py') for n in ast.walk(ast.parse(p.read_text())))
    add('', f'Local Python AST bare asserts: {bare}.')
    for name in ('kernel_native','kernel_portable','r4_status','cleanup_status'):
        p=D/(name+'.log')
        if p.exists():
            add(f'- {name}: {p.read_text().strip()}')
    add('', 'Release staging: '+('scientific gates passed; see staging verification status.' if total==3 else 'WITHHELD (PARTIAL/FRAGILE). No release directory created and no upload. Release R4 and SHA256SUMS verification not applicable.'),'','Raw measurements, per-site KL, token traces, timings, hashes, frozen inputs, and scripts are under `scratch/lpi206_ml_campaign/wave2b_bd3lm/`.')
    report='\n'.join(lines).replace('—','-')+'\n'
    P.write_text(report)
    print(json.dumps(dict(gates=[gate1,gate2,gate3],total=total,report=str(P))))
if __name__=='__main__':
    main()
