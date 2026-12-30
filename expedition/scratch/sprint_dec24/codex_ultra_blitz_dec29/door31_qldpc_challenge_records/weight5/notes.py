"""Write template-based research notes from the incidence search."""
from itertools import combinations
from pathlib import Path
import json
from cyclic_incidence import construction, exact, dist

for m in [6,7]:
    n = 3*m
    stem = f"{n}-{m}-3"
    doc = json.loads(Path(stem+'.json').read_text())
    rows = doc['X'] + doc['Z']
    times = {tuple(edge): str(t) for t,rnd in enumerate(doc["schedule"]) for edge in rnd}
    layers = {tuple(edge): str(t) for t,layer in enumerate(doc["edges"]) for edge in layer}
    table = '\n'.join(f"{'X' if i<m else 'Z'}{i%m} | "+
         ' '.join(map(str,r))+" | "+''.join(times[i,q] for q in r)+" | "+
         ''.join(layers[i,q] for q in r) for i,r in enumerate(rows))
    x,z,stats = construction(m)
    dx,dz = exact(n,x,z),exact(n,z,x)
    side = "15-5-3" if m==6 else "20-6-3"
    k0 = 5 if m==6 else 6
    Path(stem+'.md').write_text(f"""# [[{n},{m},3]] from vertex stars and pentagons

## Direction & hypothesis

The target was a CSS code with checks of weight five and distance three
in the single-layer weight-6 cell. At most {n} qubits and check weight at
most five, the largest k I found on the unrestricted board at distance at
least three was {k0} (codes/{side}.json). The design uses distinct nonzero
columns on both sides to exclude errors of weight one and two. Having one
singleton column per row keeps the rate at one third.

## What was searched

I tested augmented squares of cycles of lengths six and seven. For this
entry I used m = {m}. Of all five-edge subsets, {stats['cycles']} had even degree at every
non-hub vertex. I searched those pentagons for an ordered list of m rows
covering each edge once or twice. Each chosen row had to contain exactly
one edge covered once and any two rows could share at most one edge.
Branching on an uncovered edge with the fewest choices gave the first
solution after {stats['nodes']} recursive calls, including the root.

## Evidence trail

The m non-hub vertex stars are independent X checks because each has its
own spoke. The Z checks are independent by the singleton condition. The
even degree condition gives CSS commutation. Both ranks are {m}, giving
k = {n} - 2({m}) = {m}. On both sides, singleton columns are distinct, and
the graph is simple for X while pairwise intersections have size at most
one for Z. Thus all columns are distinct and nonzero on each side.

I enumerated all supports up to weight four per side and removed stabilizers
by comparison with all {2**m} row sums. The numbers of X logical supports at
weights one through four were 0, 0, {len(dx[3])}, {len(dx[4])}. The Z counts were
0, 0, {len(dz[3])}, {len(dz[4])}. Examples at weight three are X on {sorted(dx[3][0])}
and Z on {sorted(dz[3][0])}. This proves both distances locally. The entry uses
witness-backed upper bounds pending board certification.

## Dead ends

A five-slot CNOT search was unsatisfiable with the additional requirement
that no single data error and hook, or two hooks, produce a logical on the
same side. This extra condition can exclude some schedules where detectors
would distinguish those faults. Six slots sufficed. No distance estimate
was discarded after screening because the search used exact low-weight
enumeration from the start.

## Tools

GPT-6 with Codex. The search used Python on a CPU, NetworkX for planarity
and PySAT with CaDiCaL for scheduling. Construction and screening of both
sizes took a few seconds on one CPU core.

## Reproduction

Use vertices 0 through {m-1} on the cycle and hub {m}. Include every edge of
cyclic separation one or two and all spokes to the hub. Number these edges
from zero in lexicographic order of endpoints, smaller endpoint first.
They are the data qubits. The table gives the X stars in vertex order and
the selected Z pentagons. The two strings in each row assign one digit per
qubit, in the same order. Slots are numbered 0 through 5 and routing
layers 0 and 1 partition the Tanner edges into two planar graphs.

Check | Qubits | Slot | Routing layer
---|---|---|---
{table}

Each slot is a matching. Every X and Z row meeting twice has the same
relative order at both intersections. The schedule search represented
each CNOT by a choice of one slot. It excluded the first and last
two-element subsets of each row as possible hooks whenever they lie in
a logical triple, or their symmetric difference with another selected
hook gives a logical quadruple.

For the routing partition, I shuffled the edges in row then qubit order
with Python seed {2*m} and tested alternate halves for planarity until both
passed. The separate geometric layout uses a single plane and distinct
integer sites. Starting from the {n} nearest sites to the origin with
lexicographic tie breaks, I swapped pairs of sites using Python seed {n}
to minimize the sum of squared-distance excesses above 13 over distinct
qubit pairs sharing a check. The largest check diameter is sqrt(13).
""")
