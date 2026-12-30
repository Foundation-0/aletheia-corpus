"""Extract only the proof inputs, plus an exact path and digest ledger."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
titles = {
    69: "Subspace packings and unrestricted coverings",
    70: "Equal-weight spherical designs and algebraic frames",
    73: "Extremal cosine polynomials",
    58: "Gaussian Fourier bounds for packing",
    61: "Extremal graphs and flag densities",
    48: "Binary stabilizers",
    49: "Linear codes over orders two, seven, eight and nine",
    44: "Binary, quaternary and quinary residues",
    39: "Ternary residue duals",
    53: "Constant weight and permutation codes",
    55: "Spherical codes and kissing numbers",
}
index = {}
paths = {}
for n, title in titles.items():
    mask = 'door58*exact_sos' if n == 58 else f'door{n}_*'
    directory, = root.parent.glob(mask)
    paths[n] = directory
    selected = [*directory.glob('*REPORT.md'), *directory.glob('verify*.py')]
    for name in {69:['codim.py','search/codim.md','search/moments.md','search/cover_lower.md',
                   'certificates/subspace/codim.json','certificates/subspace/codim_family.json',
                   'certificates/covering/dual.json','results/subspace_n1_table.csv','results/covering_all_table.csv'],
             70:['S2.md','HIGHER.md','results/higher.json','results/s2_120.json'],
             73:['CERTIFICATES.md','results/dual_0.json','results/landau.json'],
             58:['certificates/convergence/d08_deg23.json'],48:['certificates/gap.json'],61:['turan.md']}.get(n,[]):
        selected.append(directory/name)
    index[title] = {}
    for p in sorted(selected):
        index[title]['../'+str(p.relative_to(root.parent))] = hashlib.sha256(p.read_bytes()).hexdigest()
def read(n, name):
    return json.loads((paths[n]/name).read_bytes())
def save(filename, data):
    (root/filename).write_text(json.dumps(data, sort_keys=True, indent=1)+'\n')
save("sources.json", index)
save("gaussian.json", read(58,"certificates/convergence/d08_deg23.json"))
data = {'dual':read(73,'results/dual_0.json'),
        'primal':{k:v for k,v in read(73,'results/landau.json')['156'].items() if k in ('sos','coeff')},
        'shadow':read(48,'certificates/gap.json')[0],
        'cover':[r for r in read(69,'certificates/covering/dual.json') if r['bound'] in (380750,2737,35031)],
        'family':read(69,'certificates/subspace/codim_family.json'),
        'univariate':read(69,'certificates/subspace/codim.json')['proof'],
        'targets':{'lower':3448812211044,'upper':34488145977,'spherical':[34,74],
                   'shift':[3,1,2], 'c':[1,3,0,-1,-2,2],
                   'quadratic':[-5600,5,1], 'switch':[0,1,2,4,5,6,7,8,9],
                   'smooth':[80,1,125,73], 'shell':[9,8,4,3], 'graph':[56,6552]}}
save("witnesses.json",data)
