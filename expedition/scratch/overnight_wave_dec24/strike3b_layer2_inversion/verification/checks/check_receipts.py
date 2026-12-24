"""Receipt integrity: preregistration pin, script hashes, NVML trapezoids, SHA256SUMS."""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

root = Path(__file__).resolve().parents[2]
doc = json.loads((root/'STAGE1_VERDICT_3B.json').read_text())
row = doc['KG-ML-3B']


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


require(row['prereg_sha256'] == sha(root/'cartography/frontier_portals_3b.md'), 'prereg pin')
require(row['prereg_sha256'] == '1428e0cd3a50068b94221e576c0bf74be488ce12a8fce8e7d615554867270314', 'prereg constant')
require(row['runtime_sha256'] == sha(root/'strike_runtime_3b.py'), 'runtime hash')
require(row['script_sha256'] == sha(root/'exp_layer2_inversion.py'), 'script hash')

tel = row['telemetry']
trace = root/tel['trace']
require(tel['sha256'] == sha(trace), 'nvml trace hash')
lines = trace.read_text().splitlines()
require(lines[0] == 'ns,mW,device_used_bytes', 'csv header')
samples = [tuple(int(x) for x in line.split(',')) for line in lines[1:]]
require(len(samples) == tel['samples'] and len(samples) >= 3, 'sample count')
require(all(w > 0 for _, w, _ in samples), 'positive power')
require(all(b[0] > a[0] for a, b in zip(samples, samples[1:])), 'monotone clock')
# Exact trapezoid integral: mW * ns = 1e-12 J, halved by the trapezoid rule.
s = sum((b[0]-a[0])*(a[1]+b[1]) for a, b in zip(samples, samples[1:]))
joules = Q(s, 2*10**12)
require(abs(float(joules)-tel['energy_j']) < 1e-6*float(joules), 'energy integral')
sec = Q(samples[-1][0]-samples[0][0], 10**9)
require(abs(float(joules/sec)-tel['nvml_avg_power_w']) < 1e-6*tel['nvml_avg_power_w'], 'average power')
peak = max(m for _, _, m in samples)
require(abs(peak/2**20-tel['sampled_device_peak_mib']) < 1e-9, 'sampled peak')
print('NVML: %d samples, exact trapezoid energy %s J, avg %s W over %s s' % (
    len(samples), joules, joules/sec, sec))

sums = root/'SHA256SUMS'
if sums.exists():
    n = 0
    for line in sums.read_text().splitlines():
        digest, name = line.split('  ', 1)
        if name == 'SHA256SUMS':
            continue
        require(sha(root/name) == digest, 'SHA256SUMS entry ' + name)
        n += 1
    print('SHA256SUMS: %d entries verified' % n)
print('Verdict sha256:', sha(root/'STAGE1_VERDICT_3B.json'))
print('Receipt integrity complete')
