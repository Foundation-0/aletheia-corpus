"""Gate arithmetic and run-table audit from the recorded verdict.

Core gate decisions are recomputed with exact Fractions of the recorded
per-seed decimal BPB values; floats appear only at the measurement boundary.
"""
import json
from fractions import Fraction as Q
from pathlib import Path

root = Path(__file__).resolve().parents[2]
doc = json.loads((root/'STAGE1_VERDICT_3B.json').read_text())
row = doc['KG-ML-3B']

ARMS = ('L1_baseline', 'L2_mi_pool', 'L2_entropy_spike', 'L2_entropy_spike_null',
        'L2_factored_supersymbol', 'L2_supersymbol_misaligned_null')
SEEDS = (17, 29, 43, 71, 101)


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


require(row['status'] == 'complete', 'status')
require(row['guard_active'] is True, 'guard')
require(row['exit_allocated_bytes'] == 0, 'exit allocator')
require(max(row['peak_reserved_mib'], row['telemetry']['sampled_device_peak_mib']) < 6144, 'peak cap')
runs = row['runs']
require(len(runs) == 60, 'run count')
require(len({(r['params'], r['flops'], r['steps']) for r in runs}) == 1, 'budget uniform')
require(runs[0]['params'] == 171136 and runs[0]['flops'] == 2138088407040 and runs[0]['steps'] == 320, 'budget values')

for name in ('grammar', 'cpython'):
    cmeta = row['corpora'][name]
    rs = [r for r in runs if r['corpus'] == name]
    require(len(rs) == 30, 'corpus run count')
    groups = {}
    for arm in ARMS:
        g = sorted([r for r in rs if r['arm'] == arm], key=lambda r: r['seed'])
        require(tuple(r['seed'] for r in g) == SEEDS, 'seeds')
        require(all(r['scored_bytes'] == cmeta['test_bytes'] for r in g), 'byte denominator')
        if arm in ARMS[4:]:
            tag = 'aligned' if arm == ARMS[4] else 'null'
            require(all(r['scored_tokens'] == cmeta['level2_'+tag]['test_z_tokens'] for r in g), 'Z denominator')
            require(all(r['local_nats'] == 0 and r['total_nats'] == r['test_nats'] for r in g), 'point mass local')
            require(all(r['softmax_sum_max_err'] < 1e-9 for r in g), 'normalization')
        else:
            require(all(r['scored_tokens'] == cmeta['test_tokens'] for r in g), 'L1 denominator')
        groups[arm] = g
    means = {a: sum(Q(str(r['bpb'])) for r in g)/5 for a, g in groups.items()}
    for a, g in groups.items():
        recorded = row['primary'][name]['bpb'][a]['mean']
        require(abs(float(means[a])-recorded) < 1e-9, 'mean agreement')
        print('%s %-32s mean BPB %.8f' % (name, a, recorded))
    def paired(x, y):
        return sum(Q(str(r['bpb']))-Q(str(s['bpb'])) for r, s in zip(groups[x], groups[y]))/5
    g1_mi, g1_null = paired(ARMS[1], ARMS[2]), paired(ARMS[3], ARMS[2])
    g2_l1, g2_null = paired(ARMS[0], ARMS[4]), paired(ARMS[5], ARMS[4])
    gate1 = g1_mi >= Q(1, 100) and g1_null >= Q(1, 100)
    gate2 = g2_l1 >= Q(1, 50) and g2_null >= Q(1, 100)
    prim = row['primary'][name]
    require(gate1 == prim['gate1'] and gate2 == prim['gate2'], 'gate recomputation')
    for key, val in (('g1_mi_minus_entropy', g1_mi), ('g1_entropy_null_minus_entropy', g1_null),
                     ('g2_l1_minus_factored', g2_l1), ('g2_factored_null_minus_factored', g2_null)):
        require(abs(float(val)-prim['paired'][key]['mean']) < 1e-9, 'paired agreement')
        print('%s %-32s exact paired mean %s' % (name, key, val))
    print('%s gate1=%s gate2=%s' % (name, gate1, gate2))

g1 = any(row['primary'][n]['gate1'] for n in ('grammar', 'cpython'))
g2 = any(row['primary'][n]['gate2'] for n in ('grammar', 'cpython'))
require(row['gates'] == dict(gate1_entropy_spike=g1, gate2_factored_supersymbol=g2), 'overall gates')
require(row['verdict'] == ('PASS' if (g1 or g2) else 'FALSIFIED'), 'verdict logic')
tel = row['telemetry']
require(tel['samples'] >= 3 and tel['energy_j'] > 0 and tel['nvml_avg_power_w'] > 0, 'telemetry')
require(tel['steps'] == 19200 and tel['tokens'] == sum(r['train_tokens'] for r in runs), 'telemetry totals')
for key, val in row['checks'].items():
    require(val['profiler_flops_step'] == 6681526272, 'profiler ledger')
    require(val['max_causal_prefix_error'] == 0, 'causality')
require(len(row['checks']) == 12, 'audit coverage')
print('Overall: gate1=%s gate2=%s verdict=%s; 12 profiler/causality audits exact' % (g1, g2, row['verdict']))
