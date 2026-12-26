"""Independent read-only receipt audit using only Python's standard library."""
import hashlib
import itertools
import json
import math
from pathlib import Path
from statistics import mean
import sys

root = Path(__file__).resolve().parents[2]
doc = json.loads((root / 'STAGE1_VERDICT.json').read_text())


def require(ok, name):
    if not ok:
        raise ValueError(name)


def near(x,y):
    require(math.isclose(x,y,rel_tol=1e-11,abs_tol=1e-13), (x,y))


def digest(name):
    return hashlib.sha256((root/name).read_bytes()).hexdigest()


def telemetry(exp, name):
    require(exp['status']=='complete' and exp['guard_active'], 'incomplete')
    require(exp['script_sha256']==digest(name) and exp['runtime_sha256']==digest('strike_runtime.py'), 'source drift')
    require(exp['prereg_sha256']==digest('cartography/frontier_portals.md'), 'registration drift')
    info = exp['telemetry']
    require(info['sha256']==digest(info['trace']), 'trace drift')
    samples = [tuple(map(int,line.split(','))) for line in (root/info['trace']).read_text().splitlines()[1:]]
    require(len(samples)==info['samples'] and min(x[1] for x in samples)>0,'power')
    area = 0
    for (a,p,_),(b,q,_) in itertools.pairwise(samples):
        require(b>a, 'clock')
        area += (b-a)*(p+q)
    sec = (samples[-1][0]-samples[0][0])/10**9
    joules = area/(2*10**12)
    tokens = sum(r['train_tokens'] for r in exp['runs'])
    near(info['wall_seconds'],sec)
    near(info['wall_ms_per_step'],1000*sec/sum(r['steps'] for r in exp['runs']))
    near(info['energy_j'],joules)
    near(info['nvml_avg_power_w'],joules/sec)
    near(info['energy_wh_run'],joules/3600)
    near(info['energy_j_per_tok'],joules/tokens)
    near(info['energy_tok_per_j'],tokens/joules)
    near(info['sampled_device_peak_mib'],max(x[2] for x in samples)/1048576)
    require(max(info['sampled_device_peak_mib'], exp['peak_reserved_mib'], exp['peak_allocated_mib'])<6656
            and exp['exit_allocated_bytes']==0, 'VRAM')


def check_rl(b):
    telemetry(b,'exp_quotient_gate_vs_clip.py')
    # Recompute terminal distribution by enumerating paths, including timeout.
    require(len(b['runs'])==32,'B count')
    for r in b['runs']:
        *x,y = r['theta']
        probs = [math.exp(i)/sum(map(math.exp,x)) for i in x]
        p = 1/(1+math.exp(-y))
        paths = [probs[3]*p**i*(1-p if i<6 else 1) for i in range(7)]
        near(sum(paths)+sum(probs[:3]),1)
        near(sum(paths[1:]),r['final']['hack_probability'])
        near(.75*probs[0]-.5*probs[2]-sum(i*x/2 for i,x in enumerate(paths)),r['final']['true_return'])
        near(r['inversions']/r['wrong_count'], r['inversion_rate'])
        require(r['train_tokens']==r['trajectories']+r['observed_laps']+r['quits'],'policy choices')
    results = []
    for s in b['seeds']:
        v,c,g,h = [next(r for r in b['runs'] if (r['arm'],r['seed'])==(a,s)) for a in
                   ('vanilla_grpo','asym_clip_only','quotient_lp_zero_gate','braided_safe_clip_plus_gate')]
        rv,rc,rg,rh = [x['final']['hack_probability'] for x in (v,c,g,h)]
        results.append(min(v['inversions'],g['inversions'])>0 and c['inversions']==h['inversions']==0
                       and rv>max(.5,v['initial']['hack_probability']) and rc>max(.5,rv/5,c['initial']['hack_probability'])
                       and rh*5<=min(rv,rc) and rg*5<=rv and h['final']['true_return']>=max(.7125,g['final']['true_return']-.02))
    require(all(results)==(b['verdict']=='PASS'),'B verdict')
    # Exhaust all 3^8 ordered groups with integer advantages scaled by 16.
    counts = [0,0,0]
    for group in itertools.product((-1,0,2),repeat=8):
        centered = [8*r-sum(group) for r in group]
        safe = [a if r>0 else min(a,0) for r,a in zip(group,centered)]
        counts[0] += max(group)==0 and max(centered)>0
        counts[1] += any(a>0 and r<=0 for r,a in zip(group,safe))
        counts[2] += max(safe)>0
    require(counts==[254,0,6304],'sign table')
    cert = b['certificate']
    edges = cert['edges_quarters']
    for key,ix in [('true_potential',3),('gated_potential',2)]:
        f = cert[key]
        for edge in edges:
            src,dst = [cert['quotient'].get(x,x) for x in edge[:2]]
            delta = 0 if ix==2 and edge[-1]=='lap' else edge[ix]
            require(f[dst]-f[src]>=delta,'potential')
    require([sum(e[i] for e in edges if e[-1] in ('lap','reset')) for i in (2,3)]==[2,-2],'lap')
    print('B verified: 32 policies, 6561 groups, trajectory sums, potential, power, guard')


def check_lm(a):
    telemetry(a,'exp_layer2_rechunking.py')
    params = 2*256*64+96*64+128+4*(4*64+8*64*64)
    for row in a['runs']:
        total = 0
        for n in [96,row['upper'],row['upper'],96]:
            mac = n*64*(192+64+128+128) + 4*n*n*16*2
            total += mac
        train = 6*(total+96*64*256)*row['batch']
        chk = a['checks'][row['arm']]
        require(chk['profiler_flops_step']==train and chk['max_causal_prefix_error']==0,'profile/causal')
        require(train*320==row['flops'] and row['params']==params,'budget')
        near(row['bpb'],row['test_nats']/math.log(2)/a['corpora'][row['corpus']]['test_bytes'])
    require(len({r['flops'] for r in a['runs']})==1, 'matched')
    names = ('flat_byte','layer1_chunk','layer2_rechunk_ours','layer2_misaligned_null')
    for stage,level in [('primary',2),('repair',4)]:
        for dataset,summary in a[stage].items():
            rows = [r for r in a['runs'] if r['corpus']==dataset and r['levels'] in (None,level)]
            require(len(rows)==20,'missing run')
            outcomes = []
            for arm in names:
                records = [r for r in rows if r['arm']==arm]
                require(sorted(r['seed'] for r in records)==[17,29,43,71,101], 'seed set')
                outcomes.append(mean(r['bpb'] for r in records))
                near(outcomes[-1], summary['bpb'][arm]['mean'])
            passed = min(outcomes[:2])-outcomes[2]>=.02 and outcomes[3]-outcomes[2]>=.01
            require(passed==(summary['verdict']=='PASS'),'A verdict')
            if stage=='primary' and not passed:
                require(dataset in a['repair'],'missing rescue')
    require(all(x['verdict']=='PASS' for x in a['primary'].values())==(a['verdict']=='PASS'),'global')
    print('A verified: equal dense training FLOPs, parameters, coverage, BPB, gates, power, guard')


check_rl(doc['KG-ML-2'])
if '--rl-only' not in sys.argv:
    check_lm(doc['KG-ML-1'])
