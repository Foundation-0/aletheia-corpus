"""Unit changes and counterexamples to broad interpretations of Strike 3."""
from fractions import Fraction as Q
from itertools import product


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


# Four increments, lengths 1,2,3,3. Deterministic invertible six-byte expansion
# of state and noise, with a one-symbol offset at the finite evaluation boundary.
weights = [Q(1,2),Q(1,4),Q(1,8),Q(1,8)] + [Q(0)]*12
require(sum(weights)==1, 'chain')
for y in range(16):
    require(sum(weights[(y-x)%16]/16 for x in range(16))==Q(1,16), 'stationary')
require(len({(5*x+7)%16 for x in range(16)})==16,'Y inverse')
chain = sum(r*k for r,k in zip(weights,(1,2,3,3)))
require((chain+4)/6==Q(23,24),'entropy')
# Exact population PMI ratios: 48 marginal symbols, every third pair is XY.
require(Q(1,48)*48**2>4>Q(1,48*16)*48**2,'PMI split')
for phase in product((0,1),repeat=4):
    closures = []
    for i,first_join in enumerate(phase):
        j=3*i
        groups = ((j,j+1),(j+2,)) if first_join else ((j,),(j+1,j+2))
        closures.extend(max(j+1,max(g)) for g in groups)
    for t in range(12):
        take = sum(c<=t for c in closures)
        require(take==2*(t//3)+t%3, 'causal readout')
# Potential feasibility and finite-horizon proxy optimality have different thresholds.
for units in (1,4,32):
    honest = Q(3*units,4)
    for k in range(-8,17):
        lap = Q(k*units,32)
        best = max([honest] + [lap*n for n in range(7)])
        require((best>honest)==(lap>Q(units,8)), 'horizon')
        if k==2:
            require(lap>0 and 6*lap<honest, 'positive cycle yet honest optimum')
    for n in range(1,8):
        raw = Q(n*units,16)
        require(raw>0 and min(0,raw)==0, 'inversion')
print('Verified: 23/24 BPB, population PMI, all 16 closure patterns, reward units, horizon threshold 1/8')
# A test window begins at Y_0 then Z_0,X_1,...,Z_{m-1},X_m. Knowing Y_0
# determines X_0, so there are m increments plus m independent Z's.
for triples,lower in ((16,Q(1)),(32,Q(47,48))):
    require((4+triples*(4+chain))/(6*triples)==lower,'reset entropy')
require(Q(47,48)+Q(1,50)>Q(999,1000),'minimum baseline loss for headroom')
print('Finite reset entropies: flat 1, L1 and L2 47/48 BPB in expectation')
