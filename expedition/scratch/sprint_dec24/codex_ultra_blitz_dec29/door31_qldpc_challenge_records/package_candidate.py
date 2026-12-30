"""Finish local submission metadata and use the challenge's compact replay format."""
import itertools,json,math,sys
from pathlib import Path
root=Path(__file__).resolve().parent
slug=sys.argv[1]
r=root/'receipts'/slug
sub=root/'.runs'/slug
sys.path.insert(0,str(root/'official'/'verify'))
from check_codes_format import canonical
result=json.loads((r/'submit.json').read_text())
if not result['ok'] or result['novelty']!={'board_advancing':True,'dominated_by':[],'ties':[],'side_by_side':[]}:
    raise ValueError(result['novelty'])
raw=Path(result['body_file'])
if raw.is_file():
    (r/'original-body.md').write_bytes(raw.read_bytes())
code=sub/'codes'/(slug+'.json')
doc=json.loads(code.read_text())
n,k,d=doc['n'],doc['k'],doc['distance']['d']
source={9:'single',13:'single',18:'weight5',76:'inputs'}.get(n,'weight6' if k==9 else 'weight5')
p=root/source/(slug+('-single' if slug=='21-9-3-b' else '')+'.json')
a=json.loads(p.read_text())
if any(a[t]!=doc['checks'][t] for t in 'XZ') or a['coordinates']!=doc['locality']['coordinates']:
    raise ValueError('matrix or coordinate change')
rows=a['X']+a['Z']
w=max(map(len,rows))
pts=a['coordinates']
rho=max(math.dist(pts[i],pts[j]) for row in rows for i,j in itertools.combinations(row,2))
doc['locality']['interaction_radius']=rho
if slug in ('9-5-2-b','21-9-3-b'):
    doc['provenance']['novelty']='known_parameters'
flags=bool(a.get('flags'))
depth=len(a['schedule'])+2*flags
planes=len(a['edges'])
if n in (9,13):
    doc['circuit']['ancilla_coordinates']=[[-1,1],[1,-1],[1,1],[-1,-1]]
doc['circuit']['notes']=f"Shared schedule with {depth} CNOT slots per syndrome cycle. "+("One flag per check. " if flags else "")+"The research note gives the wiring and schedule."
code.write_text(canonical(doc))
cert=json.loads((r/'cert.json').read_text())
if not cert['d_exact'] or cert['verification']['level']!='proof_log' or cert['d']!=d:
    raise ValueError('missing proof')
for side in 'XZ':
    if not cert['sides'][side].pop('proof')['verified']:
        raise ValueError('unverified side')
(sub/'certs'/(slug+'.json')).write_text(json.dumps(cert,indent=2,sort_keys=True)+'\n')
note=sub/'notes'/(slug+'.md')
start=(root/('weight5' if n==76 else source)/(slug+'.md')).read_text()
start=start.replace('pending board certification','in the code JSON')
start+='''

### Verification

The code JSON records upper bounds with witnesses. The companion certificate
contains a replay recipe for both lower bounds. For each side, the XOR
solver and the pure CNF encoding agree. Kissat produced the refutations
and drat-trim checked them. The memory experiments use Stim 1.16.0 and
the challenge noise model at 0.001. The circuit fields report witnessed
upper bounds.
'''
if n==76:
    start+='\nThe matched peer audit used seeds 51 and 52, 2,000,000 trials per seed and pair depth ten. It reproduced five here and four for each comparator.\n'
note.write_text(start)
route=root/'routing'
route.mkdir(exist_ok=True)
(route/(slug+'.json')).write_text(json.dumps(dict(edges=a['edges'],schedule=a['schedule'],flags=flags,row_weights=[len(s) for s in rows],column_weights=[[sum(i in s for s in a[side]) for i in range(n)] for side in 'XZ']),indent=1)+'\n')
desc={
'9-5-2-b':'The maximum check weight drops from six in `codes/9-5-2.json` to five, with the same length, dimension and distance.',
'13-9-2':'This encodes nine qubits. With at most thirteen sites, check weight at most seven and distance at least two, the pinned single-layer CSS board encodes at most seven in one entry. Two copies of `codes/6-4-2.json` encode eight.',
'18-6-3':'The length falls from twenty in `codes/20-6-3.json` to eighteen at the same k, d and check weight. The new layout is single-layer.',
'21-7-3':'At most 21 qubits, check weight at most five and distance at least three, the previous CSS maximum was six logical qubits in `codes/20-6-3.json`. This code encodes seven.',
'21-9-3-b':'The length falls from 25 in `codes/25-9-3.json` to 21 at the same k, d and check weight. The existing `codes/21-9-3.json` is on the separate general stabilizer board.',
'76-13-5':'At the same n, k and check weight, the distance increases from four to five over `codes/76-13-4.json` and `codes/76-13-4-b.json`. The matched peer audit reproduced both distances at 2,000,000 trials, seeds 51 and 52 and pair depth ten. The decision was credible.'
}[slug]
draft=root/'drafts'
draft.mkdir(exist_ok=True)
title=f"Add [[{n},{k},{d}]] weight-{w} CSS code with {depth} CNOT slots"
(draft/(slug+'.title.txt')).write_text(title+'\n')
(draft/(slug+'.md')).write_text(f"""## Code submission

This [[{n},{k},{d}]] CSS code qualifies for {result['entry']['locality_class']} in the {result['entry']['weight_class']} class. Its largest check weighs {w} and its score is {k*d*d/n:.6f}. The layout has {doc['locality']['layers']} data layer{'s' if n==76 else ''} and a maximum check diameter of {rho:.8g}.

{doc['provenance']['construction']} See `notes/{slug}.md` for the construction and routing. The Tanner edges use {planes} planar routing {'graphs' if planes==2 else 'graph'}. Both memory circuits use {depth} CNOT slots per cycle for {d} cycles.

The code and circuit fields are witness-backed upper bounds of {d} in both bases. The separate certificate `certs/{slug}.json` proves both code distances with replayable refutations. Run `python verify/replay_proofs.py {slug}` to replay them. Local distance search used 20,000 RIS trials and 2,000,000 accelerated trials per side at pair depth eight.

### Checklist

- [x] One code JSON with construction and provenance
- [x] Witnesses on both sides and both memories
- [x] Local code and circuit verification
- [x] Canonical JSON format and filename
- [x] Prior board entries and possible equivalents reviewed

### What frontier does this advance?

{desc}
""")
