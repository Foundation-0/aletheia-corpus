"""Offline audit. NumPy and stdlib only. Never load model or GPU code."""
import ast
import bisect
import csv
import hashlib
import io
import json
import math
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stimuli

PLAN_PIN = '02bf9bafddb985951817c54a9e5a24d8629b726337ac8c8486ef86fb38042ddf'
RECEIPT_PIN = '0b2ed577696e5aa3bf2bb757cde8059e0e784c6cb67c9928127f8b20ce75a283'
LENGTHS = (1024, 2048, 4096, 8192)
PRIMARY = LENGTHS[:3]
SEEDS = (24017, 24043, 24089)
BANKS = [(1, 2), (4, 8), (16, 32), (1, 1)]
ARMS = 'ACRH'
NAMES = ('NUM',) + tuple(f'W{t}' for t in LENGTHS) + tuple(f'J{s}' for s in SEEDS)
TABLES = ('TRAIN_SCALING', 'DECODE_SCALING', 'WIKITEXT_NLL', 'EXTRAPOLATION', 'NEEDLE_RECALL')


class Invalid(RuntimeError):
    pass


def check(condition,message):
    if not condition:
        raise Invalid(message)


def fingerprint(data):
    return hashlib.sha256(data).hexdigest()


def pin(data,expected):
    check(fingerprint(data)==expected,'SHA-256 mismatch')


def raw(path):
    return (HERE/path).read_bytes()


def unique(pairs):
    obj=dict(pairs)
    check(len(obj)==len(pairs),'duplicate JSON key')
    return obj


def read(path):
    obj=json.loads(raw(path),object_pairs_hook=unique,parse_constant=lambda x: float('nan'))
    def visit(x):
        if type(x)==float:
            check(math.isfinite(x),'nonfinite')
        elif isinstance(x,(list,dict)):
            for y in x.values() if isinstance(x,dict) else x:
                visit(y)
    visit(obj)
    return obj


def cpu_system(t,ds,real):
    # Regenerate inputs without reading any device-produced coefficient.
    rng=np.random.default_rng(210000+100*t+ds[0])
    r=rng.uniform(-.2,.2,size=(4,t,2)).astype(np.float32)
    mag=rng.uniform(.05,.999,(4,t))
    arg=rng.uniform(-math.pi,math.pi,(4,t))
    upstream=rng.uniform(-1,1,size=(4,t,2)).astype(np.float32)
    mag[-1,:]=.999
    arg[-1,:]=math.tau/32
    a=np.empty_like(r)
    a[...,0]=mag*np.cos(arg)
    a[...,1]=mag*np.sin(arg)
    # Real 2x2 operator matrices enable the same matrix-transpose test for
    # independent real channels and for the coupled complex recurrence.
    matrix=np.zeros((4,t,2,2),np.float64)
    matrix[:,:,0,0]=a[:,:,0]
    if real:
        matrix[:,:,1,1]=a[:,:,1]
    else:
        matrix[:,:,1,1]=a[:,:,0]
        matrix[:,:,1,0]=a[:,:,1]
        matrix[:,:,0,1]=-a[:,:,1]
    z=np.empty_like(r,dtype='d')
    adj=upstream.astype('d')
    coef_grad=np.zeros_like(z)
    replay=np.empty_like(z)
    for h,d in enumerate(ds):
        sl=slice(2*h,2*h+2)
        operators=matrix[sl]
        zz=z[sl]
        prev=np.zeros_like(zz)
        u=adj[sl]
        for k in range(t):
            if k>=d:
                prev[:,k]=zz[:,k-d]
            zz[:,k]=r[sl,k]+np.einsum('bij,bj->bi',operators[:,k],prev[:,k])
        for k in range(t-1,d-1,-1):
            u[:,k-d]+=np.einsum('bji,bj->bi',operators[:,k],u[:,k])
        if real:
            coef_grad[sl]=u*prev
        else:
            coef_grad[sl,:,0]=(u*prev).sum(axis=2)
            coef_grad[sl,:,1]=u[...,1]*prev[...,0]-u[...,0]*prev[...,1]
        # Different memory layout and addressing from either the matrix
        # recurrence above or the GPU. Read the oldest state from a FIFO.
        from collections import deque
        fifo=deque(np.zeros((d,2,2)))
        for k in range(t):
            item=(operators[:,k] @ fifo.popleft()[...,None])[...,0]+r[sl,k]
            fifo.append(item)
            replay[sl,k]=item
    check(np.max(np.abs(replay-z))<1e-12,'CPU ring parity')
    return np.stack((z,adj,coef_grad)),replay




def registration(data):
    pin(data, PLAN_PIN)
    p = json.loads(data)
    check(list(SEEDS) == p['seeds'] and list(LENGTHS) == p['lengths'] and
          list(ARMS) == p['arms'] and list(map(list, BANKS)) == p['banks'], 'design')
    count = 4 * (8*256**2 + 11*256) + 2*256**2 + 3*256
    check(p['params'] == dict.fromkeys(ARMS, count), 'parameter formula')
    return p


def source_check(data):
    tree = ast.parse(data)
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), 'bare assert')
    check(b'/'+b'home/' not in data, 'host path')


def receipts():
    pin(raw('RECEIPTS.sha256'), RECEIPT_PIN)
    seen = set()
    for line in raw('RECEIPTS.sha256').decode().splitlines():
        code, f = line.split('  ')
        check(f not in seen and '..' not in f and not f.startswith('/'), 'receipt name')
        seen.add(f)
        pin(raw(f), code)
    check({'PREREGISTRATION.json', 'scan_arrays.npz', 'kernel_scan.py', 'models.py',
           'run_benchmark.py', 'numerical.py', 'stimuli.py', 'guard.sh'} <= seen, 'receipts')
    check({str(p.relative_to(HERE)) for p in (HERE/'raw').iterdir()} ==
          {f for f in seen if f.startswith('raw/')}, 'unsealed run')
    for f in HERE.rglob('*'):
        if f.suffix == '.py':
            source_check(f.read_bytes())
        if f.suffix in ('.json', '.csv', '.md', '.py', '.sh'):
            check(b'/'+b'home/' not in f.read_bytes(), 'host path ' + f.name)
    check(raw('PREREGISTRATION.sha256') == (PLAN_PIN+'  PREREGISTRATION.json\n').encode(), 'plan receipt')
    return len(seen)


def compare_case(out, ring, ref, fifo):
    check(out.shape == ref.shape and ring.shape == fifo.shape and
          out.dtype == ring.dtype == np.float32, 'scan shape or dtype')
    values = {}
    for key, a, b in zip(['forward','dV','dW','ring'], [*out, ring], [*ref, fifo]):
        err = np.abs(a-b)
        ratios = err.max(1) / np.maximum(np.abs(b).max(1), 1e-30)
        check(np.isfinite(ratios).all(), 'nonfinite residual')
        values[key] = dict(max_rel=float(ratios.max()), max_abs=float(err.max()),
                           rel_by_lane=ratios.tolist())
    return values


def replay():
    num = read('raw/NUM.json')
    pin(raw('scan_arrays.npz'), num['arrays'])
    cases = [(t, ds, real) for t in LENGTHS[2:] for ds in BANKS for real in [False, True]]
    check(len(num['cases']) == len(cases), 'scan coverage')
    rows = []
    with np.load(HERE/'scan_arrays.npz', allow_pickle=False) as arrays:
        check(len(arrays.files) == 2*len(cases), 'arrays')
        for j, (t, ds, real) in enumerate(cases):
            r = num['cases'][j]
            check((r['t'], tuple(r['delays']), r['real']) == (t, ds, real), 'case order')
            out, ring = arrays[f'out{j}'], arrays[f'ring{j}']
            values = compare_case(out, ring, *cpu_system(t, ds, real))
            check(r['ring_abs'] == float(np.abs(out[0]-ring).max()), 'parallel vs ring')
            rows.append(dict(t=t, banks=list(ds), real=real, errors=values,
                             parallel_ring_abs=r['ring_abs']))
    return rows


def integrate(trace, intervals, times=None):
    """Twice the trapezoid area is an integer in nanosecond milliwatts."""
    if times is None:
        times = [v[0] for v in trace]
    ns, area, count = 0, 0, 0
    previous = times[0] - 1
    for a, b in intervals:
        check(times[0] <= a[0] < b[0] <= times[-1] and previous < a[0], 'invalid interval')
        check(min(a[1:] + b[1:]) > 0, 'invalid endpoint')
        i, j = bisect.bisect_right(times, a[0]), bisect.bisect_left(times, b[0])
        points = [a] + trace[i:j] + [b]
        for left, right in zip(points, points[1:]):
            area += (right[0] - left[0]) * (right[1] + left[1])
        count += len(points)
        ns += b[0] - a[0]
        previous = b[0]
    return ns * 1e-9, area / 2e12, count


def check_meter(trace, times, key, obs):
    decode = key.endswith('/decode')
    spans = obs['intervals']
    check(len(spans) >= 1 and (decode or len(spans) == 1), 'repetitions')
    tokens = len(spans)*32 if decode else 8192*(512 if key.startswith('J') else 128)
    sec, joules, n = integrate(trace, spans, times)
    check(not decode or sec >= 1, 'short decode')
    fields = dict(tokens=tokens, samples=n, seconds=sec, joules=joules,
                  nvml_avg_power_w=joules/sec, energy_j_per_tok=joules/tokens,
                  energy_tok_per_j=tokens/joules, energy_wh_run=joules/3600)
    check(obs == dict(intervals=spans, **fields), 'NVML integral or units')
    return fields


def load_runs(names=NAMES):
    runs, meters, compiled, summary, lifetimes = {}, {}, {}, [], []
    env = read('ENVIRONMENT.json')
    for name in names:
        successes = 0
        for log in sorted((HERE/'raw').glob(name+'.*.log')):
            tag = str(log.relative_to(HERE).with_suffix(''))
            post, rc, used = map(int, raw(tag+'.post_mib').split())
            check(0 <= used < 50, 'post-run MiB')
            if not (HERE/(tag+'.run.json')).exists():
                check(rc != 0 and raw(tag+'.log').startswith(b'ERROR['), 'guard refusal')
                continue
            meta = read(tag+'.run.json')
            check(meta['tag'] == tag and meta['guarded'] and meta['plan'] == PLAN_PIN, 'run seal')
            check(meta['started'] < meta['ended'] < post and meta['cleanup_bytes'] == 0, 'cleanup')
            lifetimes.append((meta['started'], post))
            check('RTX 3080' in meta['device'] and meta['sm'] == [8, 6] and
                  7.5*2**30 < meta['device_bytes'] <= 8.1*2**30, 'hardware')
            check(meta['nvml_binding'] == env['nvml_module_sha256'] and
                  meta['triton'] == env['packages']['triton'] and
                  meta['torch'].split('+')[0] == env['packages']['torch'], 'software')
            for f, code in meta['source'].items():
                data = raw(f)
                if meta['state'] == 'failed' and f == 'stimuli.py':
                    data = data.replace(b'x if isinstance(x, bytes) else ', b'')
                pin(data, code)
            pin(raw(tag+'.power.json'), meta['power'])
            power = read(tag+'.power.json')
            trace = power['trace']
            times = [v[0] for v in trace]
            check(len(times) > 1 and all(v > u for u, v in zip(times, times[1:])), 'trace times')
            check(all(len(sample) == 3 and all(type(x) is int and x > 0 for x in sample)
                      for sample in trace), 'NVML reading')
            sec, j, _ = integrate(trace, [(trace[0], trace[-1])], times)
            active = {}
            previous = times[0]
            for key, obs in power['meters'].items():
                active[key] = check_meter(trace, times, key, obs)
                check(obs['intervals'][0][0][0] >= previous, 'overlapping intervals')
                previous = obs['intervals'][-1][1][0]
            summary.append(dict(pass_name=name, attempt=tag.split('.')[-1], status=meta['state'],
                                started=meta['started'], ended=meta['ended'],
                                post_mib=used, cleanup_bytes=meta['cleanup_bytes'],
                                seconds=sec, energy_wh=j/3600, mean_w=j/sec,
                                samples=len(trace), distinct_mw=len(set(a[1] for a in trace)),
                                max_gap_ms=max(y-x for x, y in zip(times, times[1:])) / 1e6,
                                min_w=min(a[1] for a in trace)/1000, max_w=max(a[1] for a in trace)/1000))
            compiled.update(meta['compiled'])
            if meta['state'] == 'failed':
                check(rc and 'AttributeError' in meta['error'] and name == 'W1024', 'failed run')
                continue
            check(rc == 0 and meta['state'] == 'ok', 'worker status')
            successes += 1
            path = 'raw/' + name + '.json'
            pin(raw(path), meta['result'])
            runs[name] = read(path)
            wanted = set()
            if name != 'NUM':
                for r in runs[name]['cells']:
                    check('oom' not in r, 'OOM boundary ' + r['key'])
                    wanted.add(r['key'])
                    if name.startswith('W'):
                        wanted.add(r['key'] + '/decode')
            check(wanted == set(active), 'timing coverage')
            meters.update(active)
        check(successes == 1, 'missing or repeated run ' + name)
    lifetimes.sort()
    check(env['preregistration_sha256'] == PLAN_PIN and
          env['registration_ns'] <= env['checksum_ns'] < lifetimes[0][0], 'preregistration order')
    check(all(b < c for (_, b), (c, _) in zip(lifetimes, lifetimes[1:])), 'overlapping workers')
    return runs, meters, compiled, summary


def kernels(compiled, num):
    for r in num['cases']:
        check(len(r['kernels']) == 2, 'launch count')
        for direction, h in zip(('forward', 'vjp'), r['kernels']):
            fn = compiled[h]
            check(fn['direction'] == direction and fn['channels'] == 8 and
                  all(fn[k] == r[k] for k in ('delays', 't', 'real')), 'specialization')
    for width in [8, 256]:
        for real in [False, True]:
            for ds in BANKS:
                spec = [v for v in compiled.values() if v['real'] == real and
                        v['channels'] == width and v['delays'] == list(ds)]
                check(any(v['direction'] == 'step' for v in spec), 'ring specialization')
                for t in (LENGTHS[2:] if width == 8 else LENGTHS):
                    check({'forward','vjp'} <= {v['direction'] for v in spec if v['t'] == t},
                          'scan specialization')
    return {kind: dict(count=len(items), max_registers=max(v['registers'] for v in items),
                       max_shared=max(v['shared'] for v in items), max_spills=max(v['spills'] for v in items))
            for kind, real in [('complex', False), ('real', True)]
            for items in [[v for v in compiled.values() if v['real'] == real]]}


def check_inputs(plan, runs):
    corpus = read('CORPUS.json')
    initial, finals = {}, set()
    for name, run in runs.items():
        if name == 'NUM':
            continue
        joint = name.startswith('J')
        t = 128 if joint else int(name[1:])
        index = 4 if joint else LENGTHS.index(t)
        check(run['sizes'] == ({} if joint else corpus['sizes']) and
              run['corpus'] == ({} if joint else corpus['corpus']), 'corpus fingerprint')
        expected = []
        for j, seed in enumerate(SEEDS):
            if joint and name != f'J{seed}':
                continue
            if joint:
                example = stimuli.joint(seed, 512)
                data, offsets = {k:stimuli.pin(x) for k,x in example.items()}, {}
            else:
                offsets, _ = stimuli.wiki(seed, t, plan, run['sizes'])
                data = corpus['windows'][f'{t}/{seed}']
            for i in range(4):
                arm = ARMS[(i+j+index) % 4]
                expected.append((seed, arm, data, offsets))
        check(len(expected) == len(run['cells']), 'arm coverage')
        for cell, (seed, arm, data, offsets) in zip(run['cells'], expected):
            check((cell['seed'],cell['arm'],cell['t'],cell['key']) ==
                  (seed,arm,t,f'{name}/{seed}/{arm}'), 'pair or order')
            check(cell['data'] == data and cell['offsets'] == offsets, 'input mismatch')
            check(cell['params'] == plan['params'][arm] and 0 < cell['peak'] < 8*2**30, 'size')
            check(len(cell['losses']) == (512 if joint else 128) and min(cell['losses']) >= 0,
                  'training budget')
            check(initial.setdefault(seed, cell['initial']) == cell['initial'], 'initial weights')
            check(cell['final'] != cell['initial'] and cell['final'] not in finals, 'updated weights')
            finals.add(cell['final'])
    check(len(set(initial.values())) == 3, 'seed independence')


def cache_sizes(arm, t):
    if arm == 'A':
        return [2*2*256*(t+31)]*4
    sizes = [4*256*max(bank) for bank in BANKS]
    if arm == 'H':
        sizes[1:2] = [2*2*192*256, 2*2*64*(t+31)]
    return sizes


def mean(numbers):
    return math.fsum(numbers) / len(numbers)


def wiki_tables(runs, meters):
    train, decode, wiki = [], [], []
    for t in LENGTHS:
        cells = runs[f'W{t}']['cells']
        scores = {(r['seed'], r['arm']): mean(r['test']) for r in cells}
        for r in cells:
            seed, arm, key = r['seed'], r['arm'], r['key']
            ident = dict(T=t, seed=seed, arm=arm)
            obs = meters[key]
            train.append(dict(**ident, B=8192//t, steps=128, ms_step=1000*obs['seconds']/128,
                              peak_mib=r['peak']/2**20, **obs))
            d = r['decode']
            check(d['cache_bytes'] == cache_sizes(arm, t), 'cache formula')
            check(len(d['first']) == len(d['parallel']) == 256 and len(d['stream']) == 32
                  and d['stream'][0] == int(np.argmax(d['first'])) and
                  all(0 <= b < 256 for b in d['stream']), 'greedy bytes')
            err = max(abs(a-b) for a,b in zip(d['first'], d['parallel']))
            obs = meters[key+'/decode']
            decode.append(dict(**ident, ms_tok=1000*obs['seconds']/obs['tokens'],
                               cache_bytes=sum(d['cache_bytes']), first_max_abs=err,
                               same_top1=int(np.argmax(d['parallel']) == d['stream'][0]), **obs))
            check(len(r['test']) == 64 and len(r['valid']) == 32 and
                  min(r['test']+r['valid']) > 0, 'Wiki windows')
            nll = scores[seed, arm]
            wiki.append(dict(**ident, validation=mean(r['valid']), test_nll=nll,
                             delta_A=nll-scores[seed,'A'], delta_R=nll-scores[seed,'R']))
    return train, decode, wiki


def phase_rows(record, seed, arm):
    n = record['generated']
    check(n == 4095 or n in range(256,4096,256), 'greedy horizon')
    trajectory = np.frombuffer(bytes.fromhex(record['rollout']), dtype='u1').reshape(256,n)
    a, v = np.meshgrid(np.arange(32), np.arange(1,16,2), indexing='ij')
    desired = (a.reshape(-1,1)+v.reshape(-1,1)*np.arange(2,n+2)) % 32
    wrong = trajectory != desired
    check(n == 4095 or wrong.any(axis=1).all(), 'premature stop')
    teacher = record['teacher']
    check(len(teacher) == 256, 'grid')
    for row in teacher:
        check(2 <= row['first'] <= 8193 and len(row['means']) == 4 and min(row['means']) >= 0
              and sorted(row['errors']) == row['errors'] and len(row['errors']) == 4, 'phase shape')
        for t, errors in zip(LENGTHS, row['errors']):
            check(0 <= errors <= t-1 and (errors == 0) == (row['first'] > t), 'phase error')
    out = []
    for i, t in enumerate(LENGTHS):
        exact = int((~wrong[:, :t-1].any(1)).sum()) if t in PRIMARY else ''
        out.append(dict(T=t, seed=seed, arm=arm, sequences=256, greedy_exact=exact,
                        parallel_exact=sum(x['first'] > t for x in teacher),
                        teacher_errors=sum(x['errors'][i] for x in teacher),
                        teacher_nll=mean([x['means'][i] for x in teacher])))
    return out


def needle_rows(record, seed, arm, probes):
    out = []
    check(len(record['recall']) == len(probes), 'probe coverage')
    for got, (t, d, x, y) in zip(record['recall'], probes):
        check((got['t'], got['d']) == (t,d) and got['prompts'] == stimuli.pin(x)
              and got['targets'] == y.tolist(), 'needle pin')
        # Recover the answer from the queried key without consulting the label generator.
        pos = t-1-d
        check(np.array_equal(x[:,pos-1], x[:,-1]) and np.array_equal(x[:,pos], y)
              and np.all((x[:,:-1] == x[:, -1:]).sum(1) == 1), 'answer location')
        check(np.all((x[:64] != x[64:]).sum(1) == 1) and np.all(y[:64] != y[64:]), 'counterfactual')
        pred = np.array(got['pred'])
        check(pred.shape == (128,) and pred.min() >= 0 and pred.max() <= 255, 'answer range')
        ok = pred == y
        out.append(dict(T=t, seed=seed, arm=arm, distance=d, exact=int(ok.sum()), trials=128,
                        accuracy=float(ok.mean()), both_correct=int((ok[:64]&ok[64:]).sum()),
                        changed_pred=int((pred[:64] != pred[64:]).sum()), pairs=64))
    return out


def tables_from(runs, meters):
    phase, needle = [], []
    for seed in SEEDS:
        probes = list(stimuli.probes(seed, LENGTHS))
        for r in runs[f'J{seed}']['cells']:
            phase.extend(phase_rows(r, seed, r['arm']))
            needle.extend(needle_rows(r, seed, r['arm'], probes))
    tables = [*wiki_tables(runs, meters), phase, needle]
    for table in tables:
        table.sort(key=lambda r: (r['T'], r['seed'], ARMS.index(r['arm']), r.get('distance', 0)))
    return tables


def suffix(grid, predicate):
    for i, t in enumerate(grid):
        if all(predicate(u, s) for u in grid[i:] for s in SEEDS):
            return t
    return None


def paired(deltas, higher):
    wins = sum(d > 0 if higher else d < 0 for d in deltas)
    n = sum(d != 0 for d in deltas)
    return dict(deltas=deltas, mean=mean(deltas), wins=wins, ties=len(deltas)-n,
                p_one_sided=sum(math.comb(n, k) for k in range(wins,n+1))/2**n)


def decisions(tables, hardware, numeric):
    train, decode, wiki, phase, needle = tables
    values = {}
    for table, prefix, fields in [
        (train, 'train_', ['ms_step', 'peak_mib', 'energy_tok_per_j']),
        (decode, 'decode_', ['ms_tok','cache_bytes','energy_tok_per_j']),
        (wiki, '', ['test_nll']), (phase, '', ['greedy_exact'])]:
        for r in table:
            key = r['T'], r['seed'], r['arm']
            values.setdefault(key, {}).update({prefix+k:r[k] for k in fields})
    for r in needle:
        t, s, arm, d = (r[k] for k in ('T','seed','arm','distance'))
        label = 'near' if d == 64 else 'middle' if d == t//2 else 'far'
        values[t,s,arm][label] = r['exact']
    training = ['train_ms_step', 'train_peak_mib', 'train_energy_tok_per_j']
    decoding = ['decode_ms_tok', 'decode_cache_bytes', 'decode_energy_tok_per_j']
    systems = training + decoding
    seven = systems + ['test_nll']
    distances = ['near','middle','far']
    behavioral = ['greedy_exact'] + distances
    higher = set(behavioral + [training[2], decoding[2]])

    def wins(a, b, fields, t, s):
        x, y = values[t,s,a], values[t,s,b]
        return all((x[f] > y[f] if f in higher else x[f] < y[f]) for f in fields)

    def cross(arms, fields, grid=LENGTHS):
        return suffix(grid, lambda t,s: all(wins(a,'A',fields,t,s) for a in arms))

    groups = dict(train=training, decode=decoding, systems=systems, systems_wiki=seven)
    crossovers = {}
    for arms in ('C','R','H','CH'):
        row = {name:cross(arms, fields) for name,fields in groups.items()}
        row.update({k:cross(arms,[k]) for k in seven})
        row['all_with_recall_phase_primary'] = cross(arms,seven+behavioral,PRIMARY)
        crossovers[arms] = row

    signs = {}
    for a, b in ['CA','RA','HA','CR','HC']:
        block = {}
        for t in LENGTHS:
            block[str(t)] = {field:paired([values[t,s,a][field] - values[t,s,b][field] for s in SEEDS],
                                          field in higher)
                             for field in seven + behavioral if t in PRIMARY or field != 'greedy_exact'}
        signs[a+'-'+b] = block

    def all_primary(a,b,fields):
        return all(wins(a,b,fields,t,s) for t in PRIMARY for s in SEEDS)

    quality = {a:all_primary(a,'A',['test_nll']) for a in 'CRH'}
    tests = {}
    for a in ARMS:
        rows = [values[t,s,a] for t in PRIMARY for s in SEEDS]
        tests[a] = dict(phase=all(r['greedy_exact']/256 >= .95 for r in rows),
                        needle=all(r[d]/128 >= .95 for r in rows for d in distances),
                        phase_above_A=all_primary(a, 'A', ['greedy_exact']),
                        far_above_C=all_primary(a, 'C', ['far']))
        tests[a]['joint'] = tests[a]['phase'] and tests[a]['needle']
    contrast = {k:all_primary('C','R',[k]) for k in ['test_nll','greedy_exact']}
    worst = {k:max(row['errors'][k]['max_rel'] for row in numeric if not row['real'])
             for k in ['forward','dV','dW','ring']}
    gates = dict(G1=max(worst.values()) < 1e-5 and hardware['complex']['max_spills'] == 0,
                 G2=crossovers['CH']['train'] is not None,
                 G3=crossovers['CH']['decode'] is not None,
                 G4=quality['C'] and quality['H'], G5=tests['H']['joint'], G6=all(contrast.values()))
    return dict(plan_sha256=PLAN_PIN, gates=gates, complex_max_rel=worst, kernels=hardware,
                T_star=crossovers, wiki_vs_A=quality, synthetic=tests, C_vs_R=contrast, paired=signs)


def check_row(actual, expected):
    check(list(actual) == list(expected) and all(actual[k] == str(v) for k,v in expected.items()),
          'CSV field or header')


def check_verdict(actual, expected):
    check(json.dumps(actual, sort_keys=True, allow_nan=False) ==
          json.dumps(expected, sort_keys=True, allow_nan=False), 'derived JSON mismatch')


def evaluate():
    n = receipts()
    plan = registration(raw('PREREGISTRATION.json'))
    runs, meters, compiled, summary = load_runs()
    check_inputs(plan, runs)
    info = kernels(compiled, runs['NUM'])
    numeric = replay()
    tables = tables_from(runs, meters)
    verdict = decisions(tables, info, numeric)
    return n, summary, numeric, tables, verdict


def audit():
    n, summary, numeric, tables, verdict = evaluate()
    for name, table in zip(TABLES, tables):
        actual = list(csv.DictReader(io.StringIO(raw(name+'.csv').decode())))
        check(len(actual) == len(table), 'CSV coverage')
        for a,b in zip(actual, table):
            check_row(a,b)
    check_verdict(read('VERDICTS.json'), verdict)
    check_verdict(read('CPU_REPLAY.json'), numeric)
    check_verdict(read('NVML.json'), summary)
    return dict(audit='PASS', preregistration=PLAN_PIN, receipts=n, scan_cases=len(numeric),
                workers=len(summary), rows=dict(zip(TABLES, map(len, tables))),
                gates=verdict['gates'], complex_max_rel=verdict['complex_max_rel'],
                crossover=verdict['T_star']['CH'])


if __name__ == '__main__':
    print(json.dumps(audit(), allow_nan=False, sort_keys=True))
