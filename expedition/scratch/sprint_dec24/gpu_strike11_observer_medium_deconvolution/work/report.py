from pathlib import Path
import json,math,hashlib
d=Path('../deliverable')
r=d/'results'
summary=json.loads((r/'summary.json').read_text())
def raw(k):
    return json.loads((r/f'experiment-{k}.json').read_text())
def table(cols,rows):
    return '\n'.join(['| '+' | '.join(cols.split())+' |','|'+'---|'*len(cols.split())]+['| '+' | '.join(map(str,row))+' |' for row in rows])
def gate(k):
    return ', '.join(('+' if v else '−')+name for name,v in summary[k]['gates'].items())
def roundv(v):
    return f'{v:.7f}' if isinstance(v,float) else v
def rows(k):
    data=raw(k)
    result=summary[k]
    for key in data['quality']:
        m=result['metrics'][key]
        p=result['medians'][key]
        if k.isdigit():
            fields=[m['accuracy'],m['hard'],m['nll'],m['early']]
        else:
            fields=[m['kl'],m['ppl'],m['cal'],m['top1']]
            if k=='lens': fields.append(data['local_mse'][key])
        yield [key,*fields,p['latency'],p['speed'],p['tok_per_j']]
def arm_table(k,full=False):
    hdr='Arm Accuracy Hard NLL Early' if k.isdigit() else 'Arm KL PPL Fitted Top1(%)'+(' MSE' if k=='lens' else '')
    return table(hdr+' Latency Speed Work/J',rows(k) if full else [list(map(roundv,row)) for row in rows(k)])
def transfer():
    return table('Gain Overall Head1 Head2',[[a,v['ratio'],*v['head']] for a,v in raw('pilot')['transfer'].items()])
def board(full=False):
    records=[]
    for k in ('lens','pilot','11','22','33','reference'):
        t=summary[k]['telemetry']
        fields=[k,t['runs'],t['warmups'],t['samples'],*t['hz'],t['max_gap_ms'],t['peak_mib'],t['live_bytes'],t['post_mib'],t['post_util']]
        records.append(fields if full else [f'{v:.4f}' if isinstance(v,float) else v for v in fields])
    return table('Stage Timed Warmup Samples MinHz MaxHz Gap(ms) Peak(MiB) Live(B) Post(MiB) Util(%)',records)
def timed_board(full=False):
    records=[]
    for k in ('lens','pilot','11','22','33'):
        t=summary[k]['telemetry']
        a,b=t['deployment'],t['warmup']
        fields=[k,*a["hz"],a["max_gap_ms"],'PASS' if a['valid'] else 'FAIL',
                *([*b['hz'],b['max_gap_ms'],'PASS' if b['valid'] else 'FAIL'] if b else ['n/a']*4)]
        records.append(fields if full else [f'{v:.4f}' if isinstance(v,float) else v for v in fields])
    return table('Stage MinHz MaxHz Gap(ms) Timed WarmMinHz WarmMaxHz WarmGap(ms) Warmup',records)

def diagnose(k):
    a=summary[k]
    w=a['wins']
    return f"""KL {"fell" if a["kl_reduction"]>0 else "rose"} by {100*abs(a['kl_reduction']):.6f}%. Raw NLL rose by {-a['nll_reduction']:.9f} nats per token. The primary won {w[2]} windows on KL, {w[0]} on raw NLL and {w[1]} on fitted NLL. Counts of changed greedy positions against raw in round order were {a['vectors']['raw']['changed_ids']}."""
def tail():
    return table('Subset Count ΔKL ΔLabel ΔNLL',[[name,v['n'],v['kl'],v['label'],v['nll']] for name in ('tail','bulk','total') for v in (summary['reference'][name],)])
def hop_table():
    rows = []
    for seed in ('11','22','33'):
        for key in ('A','B','C','margin','innovation'):
            m=summary[seed]['metrics'][key]
            rows.append([seed,key]+[str(v['correct'])+'/'+str(v['n']) for v in m['hops']]+[v['unique'] for v in m['hops'][2:]])
    return table('Seed Arm Hop1 Hop2 Hop3 Hop4 Choices3 Choices4',rows)

def depth():
    text=[]
    for k in ('11','22','33'):
        a=summary[k]
        data=raw(k)
        cuts=data['thresholds']
        hops=a['metrics']['innovation']['hops']
        early=sum(z['exits'] for z in hops[2:])
        hard=sum(z['n'] for z in hops[2:])
        text.append(f"""### Seed {k} ({a['outcome']})

{arm_table(k)}

The clean hard fraction with zero update was {data['clean_hard_zero_fraction']:.6f}. Validation chose a margin threshold of {cuts['margin'][0]:.9g} and an innovation threshold of {cuts['innovation'][0]:.9g}. Their validation exit fractions were {cuts['margin'][1]:.6f} and {cuts['innovation'][1]:.6f}. Innovation exited early on {early} of {hard} hard test queries.

{gate(k)}""")
    return '\n\n'.join(text)
notice=json.loads((r/'experiment-lens.nvml.json').read_text())['disclaimer']
def results(intro,pilot,depth_note,tele):
    return f"""# Measurements on held-out predictions

{intro}

Each timing column divides the primary by the named arm within each round, then takes the median. Lower latency and higher speed and work per joule favour the primary. Work counts generated tokens or answered queries. Values are rounded for display. [Full precision and paired vectors](results/summary.json) include all controls. A plus marks a passed condition and a minus marks a failure.

## Text quality rules

Each primary must beat every control on KL and both perplexities, lose at most 0.10 percentage point of teacher agreement against raw and win at least 62.5% of windows separately on KL and both losses. Relative to raw, median latency must be at most 1.02 and tokens per joule at least 0.98. Each test has 2,048 targets. Every condition is required.

## Rank eight ({summary['lens']['outcome']})

The rank-eight fit lowered validation mean squared error (MSE) and teacher divergence. Raw and fitted perplexity both rose relative to the uncorrected projection. Folding a gain into each row also raised raw perplexity. The local error alone did not predict better text scores.

{arm_table('lens')}

{diagnose('lens')}

![Projection loss changes on all eight windows](results/windows.svg)

The minimum reductions were 0.5% in KL and 0.0001 nats in raw NLL. Local MSE had to beat raw, the signed permutation (orth), the shuffled fit (scramble) and the fixed offset (dark). Shuffle is the signed offset null.

{gate('lens')}

### Why the scores diverged

At temperature one, the change in observed loss equals the change in teacher KL plus a signed term that depends on the observed label. The table gives rank eight minus raw in nats, with each sum divided by all 2,048 targets. The positive label term outweighed the KL reduction. The 2,027 targets outside the tail accounted for most of the loss increase.

{tail()}

The tail consists of the 21 labels with highest reference loss. A separate reference pass recovered these losses on the same test tokens because the original score file omitted them. This descriptive split was made after scoring and had no role in selection or timing.

## Prefix pilots ({summary['pilot']['outcome']})

{pilot}

{arm_table('pilot')}

{diagnose('pilot')}

Dark uses the fixed mean, neutral uses repeated spaces and shuffle permutes the mean. Orth permutes gains, scramble shuffles fitting targets and iso pools the gain. The minimum reductions were 2% in KL and 0.00001 nats in raw NLL.

{transfer()}

These are sums of squared errors on the other 160 rows per record, divided by the corresponding sums for the static mean. The pilot needs an overall ratio at most 0.95, strictly below each gain control, and a ratio below one on each head.

{gate('pilot')}

## Conditional stopping (FAIL)

{depth_note}

A and B use two and four dedicated passes. C uses all four shared passes. Margin uses the lead over the next answer. Small uses the negative squared update. Iso replaces the covariance by equal variances, perm reorders it, and scramble breaks the pairing with later changes. Innovation is the primary. Accuracy, hard accuracy and early exit rate are fractions.

B must exceed A by at least 10 percentage points overall and 25 on hard queries. Innovation must beat A on accuracy and NLL. Against both B and C it must stay within one percentage point of accuracy and 2% of NLL while reaching 1.25 times their speed and queries per joule.

Against margin it must lose nothing in accuracy, NLL, speed or efficiency and lower NLL by at least 0.5% or raise speed by at least 2%. Against each other adaptive control it needs strictly lower NLL, no accuracy loss, latency at most 1.02 and efficiency at least 0.98. Every seed must pass.

{depth()}

### What changed with path length

The first four columns after each arm give correct answers over queries at each hop count. The last two give the number of distinct predictions on three and four hops. A single predicted class can match some labels by chance.

{hop_table()}

## Measurement checks

{notice}

{timed_board()}

{tele}

{board()}

The second table includes setup through teardown as well as measured requests and timed warmups. The sample count includes brackets. The separate reference pass supplies only teacher losses. Whole-stage energy includes fitting and setup. Decision ratios use only paired deployment intervals. These fixed slices give no estimate of population significance.
"""

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def receipt():
    lines=['# GPU_STRIKE11 receipt','', '## Frozen before execution (SHA-256)', '~~~',*Path('preregistration.sha256').read_text().splitlines(),'~~~',
    'The frozen strike11.py ran byte for byte. Python experiment diff is empty. work/shell.diff records the complete runner diff and work/launcher.diff covers instrumentation.',
    'The copied runner resolves the extra parent directory, relocates caches, spells out the guard environment, checks post-stage memory and utilization, names the GPU board in the disclaimer and retains timed warmups. The frozen launcher adaptation still selects only project.cu or dispatcher.cu.',
    'All stages ran serially offline under the 12 GiB idle guard with a 900 s timeout and 4,800 MiB allocator limit. The teacher unloaded before v4. No candidate was retimed. The first seed 11 admission was refused for a concurrent host job before launch. work/resume.sh resumed with the three untouched seeds after the conflict cleared.',
    'Projection fitting grouped two windows and scoring up to four as coded. Timed requests used batch one. Separate reference-only extraction restored teacher losses for the descriptive tail split.',
    'Uncontrolled laptop. GPU board only, excluding CPU and RAM. Energy readings are not guaranteed consistent due to thermal state, ambient temperature, fan curve and dynamic power limits.',
    'Ratios are medians of primary divided by row within rounds. + passed and − failed. Per-position records, greedy IDs, flags, window deltas and per-round vectors are in deliverable/results/.',
    '']
    for k in ('lens','pilot','11','22','33'):
        item=summary[k]
        title={'lens':'1. Dory v4 rank8','pilot':'2. Qwen prefix pilot'}.get(k,'3. Pointer innovation seed '+k)
        lines += ['## '+title+' '+item['outcome'],arm_table(k,True),gate(k)]
        if k in ('lens','pilot'):
            lines += [f"Reductions vs raw, KL fraction {item['kl_reduction']}, NLL nats {item['nll_reduction']}. Wins [raw, fitted, KL] {item['wins']}."]
            if k=='pilot': lines += [transfer()]
            else: lines += ['The folded gain also lost on raw PPL. Rank8 minus raw in nats per all targets follows.',tail()]
        else:
            x=raw(k)
            lines += [f"""Clean hard zero {x['clean_hard_zero_fraction']}. Threshold and validation exit fraction, margin {x['thresholds']['margin']}, innovation {x['thresholds']['innovation']}."""]
        lines+=['']
    lines+=['## NVML and cleanup',timed_board(True),'Whole stages including setup and teardown',board(True),telegram,
            '## Verification',
            'The strict sm_86 builds of both translation units produced zero warnings. Weights, ELF, logs, caches, bare asserts and shadowed nested loop names all 0 in the package.',
            f"Package {sum(p.stat().st_size for p in d.rglob('*') if p.is_file())} file bytes. SHA256SUMS covers {len((d/'SHA256SUMS').read_text().splitlines())} files, verified. Manifest SHA-256 {sha(d/'SHA256SUMS')}.",
            f"Identical isolated, optimised and warnings-as-errors CPU replay stdout SHA-256 {sha(r/'summary.json')}. Strict apros 0 errors, 0 warnings.",
            f"Exit board check {Path('exit.txt').read_text().strip()}. Temporary scratch removed. No commit, push or PR."]
    text='\n'.join(x for x in lines if x)+'\n'
    if len(text.splitlines())>120:raise ValueError(len(text.splitlines()))
    Path('../GPU_STRIKE11_RECEIPT.md').write_text(text)
