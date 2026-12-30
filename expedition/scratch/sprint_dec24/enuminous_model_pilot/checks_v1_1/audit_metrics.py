"""Read-only checks of the gate, score arithmetic and external device samples."""
import csv
from dataclasses import asdict
from datetime import datetime
import hashlib
import json
import math
from pathlib import Path
import statistics
import sys

import numpy as np

here = Path(__file__).resolve().parent
base = here.parent
sys.path.insert(0, str(base.parent/'portal_enuminous/inbound_upgrades'))
import lineage_applicability_gate as gate

def read(path):
    return json.loads(path.read_bytes())

def check(ok):
    if not ok:
        raise ValueError('inconsistent record')

cfg = read(base/'stage1_v1_1.json')
out = Path(cfg['output'])
dec = read(out/'decision.json')
check(dec == read(here/'guard.stdout'))
zoo = read(here/'measured.json')
groups, verified, per_study = [], {}, {}
for study, lock in cfg['studies'].items():
    file = base/'studies'/(study+'.json')
    check(hashlib.sha256(file.read_bytes()).hexdigest() == lock)
    plan = read(file)
    record = read(out/(study+'.json'))
    values = {k:np.array(v) for k,v in record['rows'].items()}
    sample = np.random.default_rng(plan['seed']).integers(256,size=(2000,256))
    gains = []
    for arm in ['plain','sham']:
        diff = values[arm]-values['lag']
        g = float(diff.mean())
        bound = float(np.partition(diff[sample].mean(axis=1),49)[49])
        pair = dict(full=float(values['lag'].mean()),ablated=float(values[arm].mean()))
        check(record['contrasts'][arm] == dict(CAT=pair, gain=g, lower=bound))
        check(zoo['CAT'][study][arm]['penalty'] == pair['ablated']-pair['full'])
        gains.append(g)
    source = gate.Source(plan['root'],plan['sha256'],plan['seed'],hashlib.sha256(bytes(range(256))).hexdigest(),plan['cut'],lock)
    verified[lock] = 'verified'
    groups.append(gate.Evidence(study,source,str(min(gains)),True,((lock,),)))
    per_study[study] = min(gains)
lineage = gate.assess(groups,verified,scope='study')
check(lineage.status==zoo['study_gate'])
z = [math.tanh(g/.02) for g in per_study.values()]
check(dec['macro']==statistics.mean(per_study.values()))
check(dec['TURTLE']['invariant_score']==statistics.mean(z)*(1-min(1,statistics.pstdev(z))))
power = []
for row in csv.reader((here/'nvml.csv').read_text().splitlines()):
    power.append((datetime.strptime(row[0],'%Y/%m/%d %H:%M:%S.%f'),float(row[1])))
dt = [(b[0]-a[0]).total_seconds() for a,b in zip(power,power[1:])]
energy = sum((a[1]+b[1])*t/2 for a,b,t in zip(power,power[1:],dt))
telemetry = dict(samples=len(power),span_s=math.fsum(dt),joules=energy,Wh=energy/3600,
                 mean_W=energy/math.fsum(dt),peak_W=max(row[1] for row in power),max_gap_s=max(dt))
print(json.dumps(dict(lineage=asdict(lineage),g=per_study,telemetry=telemetry),indent=2))
