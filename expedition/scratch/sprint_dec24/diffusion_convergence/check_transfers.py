"""Supplement the independent probe with direct calls to the wave code."""
from fractions import Fraction as Q
from pathlib import Path
from contextlib import redirect_stdout
import io
import runpy
import sys
import json

root = Path(__file__).resolve().parent
sprint = root.parent
sys.path.insert(0,str(sprint / "cfh_pr1_fix"))
from counterfactual_harness.gates import equivariance_gate, frame_parity_gate, positive_control_gate

def check(ok, label):
    if not ok:
        raise ValueError(label)

D = runpy.run_path(str(root/"repo_diffusion/verifiers/verify_diffusion_operators.py"))
B = runpy.run_path(str(sprint/"weft_paired_rope_pr/memory/paired_rope_hermitian/verify_paired_rope_hermitian.py"))
S = runpy.run_path(str(sprint/"braid_schur_eig/verify_schur_eig_braid.py"))
with redirect_stdout(io.StringIO()):
    F = runpy.run_path(str(root/"repo_diffusion/verifiers/verify_flow_plc_diffusion_operators.py"))
print('upstream checks',[(key,D[key]()["exact_checks"]) for key in ('d1','d2','d3','d4','d7')])
# Cross-execute the wave downdate and diffusion block algebra on the D4 example.
prior = D['mat']([[2,Q(1,5)],[Q(1,5),1]])
def marginal(a,s):
    return D['madd'](D['mscale'](prior,a*a), D['mscale'](D['eye'](2),s*s))
a,b = Q(3,5),Q(5,13)
c = marginal(a,Q(4,5))
d = D['mscale'](D['eye'](2),Q(16,25))
z = marginal(b,Q(12,13))
post = D['msub'](prior,D['mscale'](D['mmul'](D['mmul'](prior,D['minv'](z)),prior),b*b))
ratio = S['det_exact']([list(row) for row in prior])/S['det_exact']([list(row) for row in post])
for order in ((0,1),(1,0)):
    m,n = [list(row) for row in c],[list(row) for row in d]
    gain = Q(1)
    for k in order:
        v = [b/a*(k==j) for j in range(2)]
        noise = 1-(b/a)**2
        gain *= (S['quad'](m,v)+noise)/(S['quad'](n,v)+noise)
        m,n = (S['woodbury_downdate'](p,v,noise) for p in (m,n))
    check(gain==ratio==Q(32761,20736),'D4 det')
    print('live D4',order,gain)
# Direct invariance check and mixed-difference obstruction on a probability table.
u = (Q(1),Q(0))
v = (Q(0),Q(1))
R = ((Q(3,5),Q(-4,5)),(Q(4,5),Q(3,5)))
ru,rv = B['ap2'](R,u),B['ap2'](R,v)
for key in ('dot2','cross2'):
    check(B[key](u,v)==B[key](ru,rv),'tied '+key)
check(B['dot2'](u,ru)==Q(3,5),'untied')
print('tied (dot,cross)',B['dot2'](ru,rv),B['cross2'](ru,rv),'one-sided dot',B['dot2'](u,ru))
zero = (0,0,0,0)
def contrast(table):
    return B['delta4'](lambda t: table[2*t[0]+t[1]],zero,(1,0,0,0),zero,(0,1,0,0))
joint = [Q(1,2),0,0,Q(1,2)]
independent = [Q(1,4)]*4
check((contrast(joint),contrast(independent))==(1,0),'mixed')
print('D7 mixed difference',contrast(joint),contrast(independent))
# Unit-variance mode, unit-noise additional read at either of two steps.
for a,b in [(Q(5,13),Q(12,13)),(Q(4,5),Q(3,5))]:
    print('D3 total gain',1+a*a/(b*b),'extra read gain',1+b*b)
lo,hi = Q(92,100),Q(98,100)
print('relay switches interior, endpoints',*(F['simulate_latch'](signals,hi,lo)
       for signals in ([hi-Q(1,100),lo+Q(1,100)]*4,[hi,lo]*4)))
# Apply actual harness gates to the measured rows. Require both equal-budget branches.
lines = (root/'evidence/open.log').read_text().splitlines()
receipt = json.loads((root/'repo_diffusion/dllm/BENCHMARK_RECEIPT.json').read_text())
check(lines[0].split()[1]==receipt['release']['weights_sha256'],'weight pin')
n = int(lines[1].split(' open ')[1].split()[1])
records = [line.split() for line in lines[9:]]
check(frame_parity_gate(4,len(records)).passed,'cases')
for layer in ('0','12'):
    scores = {label:Q(n-int(diff),n) for l,label,count,change,diff in records if l==layer and count=='35'}
    gate = equivariance_gate(1,scores,0,required=('first','shuffled'))
    check(gate.passed == (layer=='0'),'gate')
    print('cache exact top1 parity',layer,gate.to_dict())
    if layer=='0':
        check(positive_control_gate(min(scores.values()),1).passed,'control')
        check(not equivariance_gate(1,{'first':1},0,required=('first','shuffled')).passed,'dropped arm')
