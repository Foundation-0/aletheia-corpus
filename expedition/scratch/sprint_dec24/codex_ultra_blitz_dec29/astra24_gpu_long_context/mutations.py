"""In-memory negative controls against the actual offline predicates."""
from collections import Counter
from copy import deepcopy
import csv
import json
import math
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_audit as audit


def boolean_paths(node, path=()):
    if type(node) is bool:
        yield path
    elif isinstance(node, dict):
        for k, value in node.items():
            yield from boolean_paths(value, path+(k,))


def exercise():
    _, summary, numeric, tables, truth = audit.evaluate()
    audit.check_verdict(audit.read('VERDICTS.json'), truth)
    audit.check_verdict(audit.read('NVML.json'), summary)
    audit.check_verdict(audit.read('CPU_REPLAY.json'), numeric)
    killed, survivors = {}, []

    def attack(kind, label, validator, *args):
        key = f'{kind}/{label}'
        if key in killed or key in survivors:
            raise RuntimeError('duplicate mutation')
        try:
            validator(*args)
        except audit.Invalid as exc:
            killed[key] = str(exc)
        else:
            survivors.append(key)

    for name, rows in zip(audit.TABLES, tables):
        with (audit.HERE/(name+'.csv')).open(newline='') as f:
            actual = list(csv.DictReader(f))
        for i, (got, expected) in enumerate(zip(actual, rows, strict=True)):
            audit.check_row(got, expected)
            cols = [k for k in got if k not in ('arm', 'seed', 'T') and got[k] != '']
            k = cols[i % len(cols)]
            edited = got.copy()
            value = edited[k]
            edited[k] = str(int(value)+1) if value.isdigit() else str(math.nextafter(float(value),math.inf))
            attack('csv', f'{name}.{i}.{k}', audit.check_row, edited, expected)
            if name == 'WIKITEXT_NLL' and expected['arm'] != 'A':
                edited = dict(got, delta_A=str(-expected['delta_A']))
                attack('sign_delta', i, audit.check_row, edited, expected)

    for path in boolean_paths(truth):
        mutant = deepcopy(truth)
        row = mutant
        for k in path[:-1]:
            row = row[k]
        row[path[-1]] = not row[path[-1]]
        attack('inversion', '.'.join(path), audit.check_verdict, mutant, truth)
    for arm, suffixes in truth['T_star'].items():
        for metric, value in suffixes.items():
            mutant = deepcopy(truth)
            mutant['T_star'][arm][metric] = 1024 if value is None else None
            attack('crossover', arm+'.'+metric, audit.check_verdict, mutant, truth)

    # Hold the numerical evidence hashes out of this test. Only the replay
    # residuals are allowed to reject the mutated floating-point arrays.
    def validate(out, ring, ref, fifo, expected):
        audit.check_verdict(audit.compare_case(out, ring, ref, fifo), expected)

    with np.load(audit.HERE/'scan_arrays.npz', allow_pickle=False) as arrays:
        for i, row in enumerate(numeric):
            if row['real']:
                continue
            t, ds = row['t'], row['banks']
            ref, fifo = audit.cpu_system(t, ds, False)
            args = (ref, fifo, row['errors'])
            out, ring = arrays[f'out{i}'], arrays[f'ring{i}']
            validate(out, ring, *args)
            for axis in range(3):
                mutant = out.copy()
                mutant[axis, ..., 1] *= -1
                attack('imaginary_sign', f'{i}.{axis}', validate, mutant, ring, *args)
            dv = ref[1, ..., 0] + 1j*ref[1, ..., 1]
            z = ref[0, ..., 0] + 1j*ref[0, ..., 1]
            bad = out.copy()
            for h, delay in enumerate(ds):
                sl = slice(2*h, 2*h+2)
                wrong = dv[sl, delay:] * z[sl, :-delay]
                bad[2, sl, delay:, 0] = wrong.real
                bad[2, sl, delay:, 1] = wrong.imag
            attack('missing_conjugate', i, validate, bad, ring, *args)
            # Simulate a buffer with one extra state per residue bank.
            rng = np.random.default_rng(210000+100*t+ds[0])
            v = rng.uniform(-.2,.2,(4,t,2)).astype('f')
            radius = rng.uniform(.05,.999,(4,t))
            angle = rng.uniform(-np.pi,np.pi,(4,t))
            radius[-1], angle[-1] = .999, np.pi/16
            w = (radius * np.exp(1j*angle)).astype('complex64')
            shifted = v[...,0] + 1j*v[...,1]
            for h,delay in enumerate(ds):
                sl = slice(2*h,2*h+2)
                for k in range(delay+1,t):
                    shifted[sl,k] += w[sl,k]*shifted[sl,k-delay-1]
            wrong_ring = np.stack((shifted.real,shifted.imag),axis=-1)
            attack('ring_off_by_one', i, validate, out, wrong_ring, *args)

    source = audit.raw('kernel_scan.py')
    pin = audit.read('raw/NUM.2.run.json')['source']['kernel_scan.py']
    audit.pin(source, pin)
    for i,(before,after) in enumerate([
            ('wi = -wi','wi = wi'), ('idx + d if REV','idx - d if REV'),
            ('zr*xr + zi*xi','zr*xr - zi*xi'), ('zi*xr - zr*xi','zi*xr + zr*xi'),
            ('-ci,ai','ci,ai'), ('wr*a - wi*b','wr*a + wi*b'), ('wi*a + wr*b','wi*a - wr*b'),
            ('POS % d','(POS + 1) % d'), ('POS % d','(POS - 1) % d'), ('k + CAP','k + CAP + 1'),
            ('enable_fp_fusion=real','enable_fp_fusion=True'), ('s+e','s-e')]):
        mutant = source.replace(before.encode(),after.encode(),1)
        if mutant == source:
            raise RuntimeError(before)
        audit.source_check(mutant)
        attack('kernel_source', i, audit.pin, mutant, pin)
    for file in sorted(audit.HERE.glob('*.py')):
        data = file.read_bytes()
        audit.source_check(data)
        attack('source_ast', file.name, audit.source_check, data + b'\nassert False\n')

    plan = audit.raw('PREREGISTRATION.json')
    audit.registration(plan)
    for i, word in enumerate(['24017','24043','24089','2240256','1e-5','8192','1024','512',
                              '128','95%','4000','0.','10000','900','FMA','seed']):
        if word.encode() in plan:
            alt = str(int(word)+1) if word.isdigit() else 'changed'
            mutant = plan.replace(word.encode(), alt.encode(), 1)
            json.loads(mutant)
            attack('preregistration', i, audit.registration, mutant)
    for i in (0, 9, 32, 63):
        code = list(audit.PLAN_PIN)
        code[i] = '0' if code[i] != '0' else '1'
        attack('hash', i, audit.pin, plan, ''.join(code))

    power = audit.read('raw/W1024.2.power.json')
    trace = power['trace']
    times = [v[0] for v in trace]
    for key, record in power['meters'].items():
        audit.check_meter(trace, times, key, record)
        mutant = deepcopy(record)
        mutant['intervals'][0][0][1] += 1000
        attack('power', key, audit.check_meter, trace, times, key, mutant)
    result = dict(killed=len(killed), survivors=survivors, total=len(killed)+len(survivors),
                  families=dict(Counter(k.split('/')[0] for k in killed)), reasons=killed)
    if survivors or len(killed) < 250:
        raise RuntimeError(result)
    return result


if __name__ == '__main__':
    result = exercise()
    (audit.HERE/'MUTATIONS.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'reasons'}, sort_keys=True))
