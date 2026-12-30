"""Seek a decomposition into two planar Tanner wiring graphs and check both."""
import argparse
import json
from pathlib import Path
import subprocess
import networkx as nx

binary = Path(__file__).resolve().with_name('route')


def route(x,z,seed=0,budget=10):
    rows = x + z
    edges = [(i,q) for i,row in enumerate(rows) for q in row]
    n = max(q for i,q in edges)+1
    spec = f'{n+len(rows)} {len(edges)} {seed} {budget}\n' + ''.join(f'{n+i} {q}\n' for i,q in edges)
    colors = [int(v) for v in subprocess.check_output([binary],input=spec,text=True).split()]
    if set(colors) != {0,1} or len(colors)!=len(edges):
        raise RuntimeError(f'No decomposition found, best has {colors.count(-1)} unassigned edges')
    planes = [[[i,q] for (i,q),color in zip(edges,colors) if color==p] for p in range(2)]
    for plane in planes:
        ok, embedding = nx.check_planarity(nx.Graph((n+i,q) for i,q in plane))
        if not ok:
            raise ValueError('Nonplanar result')
        embedding.check_structure()
    return planes


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--budget', type=int, default=10)
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    doc = data.get('checks', data)
    doc['edges'] = route(doc['X'],doc['Z'],args.seed,args.budget)
    print('edge counts',list(map(len,doc['edges'])))
    args.output.write_text(json.dumps(doc,indent=1)+'\n')
