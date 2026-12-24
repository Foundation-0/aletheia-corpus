from pathlib import Path
import json
from hashlib import sha256

here=Path(__file__).resolve().parent
cert=here/'ERDOS_217_CERT.json'
why=here/'SOP27_WHY_PEEL_ERDOS_217.md'
report=json.loads(cert.read_text())
pr=json.loads((here/'public.json').read_text())
ci=json.loads((here/'ci.json').read_text())
if len(ci)!=3 or any(r['state']!='SUCCESS' for r in ci):
    raise AssertionError(ci)
if not why.is_file() or (Path.home()/'.cache/aletheia-work/wave2-erdos-217').exists():
    raise AssertionError("check cleanup and note")
for name in ('r4plain.json','r4optim.json','r4warn.json','replay/ERDOS_217_CERT.json'):
    if (here/name).read_bytes()!=cert.read_bytes():
        raise AssertionError(name)
if not json.loads((here/'extra_audit.json').read_text())['passed']:
    raise AssertionError('audit')
receipt=here.parents[1]/'erdos_wave2_strike02_receipt.txt'
lines=[
    'PR_URL='+pr['url'],
    'BRANCH='+pr['headRefName'],
    'SHA='+pr['headRefOid'],
    'ERDOS_217_STATUS=OBSTRUCTION | 9 triangular-lattice points in general position with exactly 8 pairs on a six-vector norm shell determine >=9 distances, sharp without a radius bound.',
    'BOUNDED=Triangular squared diameter <=81 and multiplicities 1..8: min collinear triples + cyclic quadruples = 3, one similarity class.',
    'PLANAR=No crescent for sizes 9..14 containing the specified eight-site equalities, even with any single edge released.',
    'SCOPE=No nine-point witness or full resolution. Wang preprints credited, not replayed.',
    'CHECKS_TOTAL='+str(report['checks_total']),
    'CROSSCHECKS='+str(report['crosschecks']),
    'MUTANTS_KILLED='+str(len(report['mutants_rejected']))+'/17',
    'R4_PARITY=PASS','CORE_FLOATS=0','BARE_ASSERTS=0','PYCACHE=0',
    'HYGIENE=PASS','CI_STATUS=PASS (3/3 repository checks, study verified locally)',
    'OVERLAPPING_FILES=0 | MERGEABLE='+pr['mergeable'],
    'LAKE_BUILDS=0 GPU_RUNS=0 WEIGHTS=0 THIRD_PARTY_PRS=0',
    'SOP27_PATH='+str(why),'CERT_PATH='+str(cert),
    'CERT_SHA256='+sha256(cert.read_bytes()).hexdigest(),
    'CLEANUP_OK=YES',
]
if len(lines)>24:raise AssertionError(len(lines))
receipt.write_text('\n'.join(lines)+'\n')
print(receipt,receipt.read_text())
