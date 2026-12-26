"""CP-SAT with a fixed codegree target (Round 2 degree-compatible target) for fourteen rows."""
import sys, json, itertools
from pathlib import Path
from ortools.sat.python import cp_model
from r2_design import graph
k=7; n=int(sys.argv[1]); to=float(sys.argv[2]); W=int(sys.argv[3])
R=graph(k,n); V=2*k
d=[(n+int(i<k))//2 for i in range(V)]
types=list(itertools.combinations(range(V),k))
m=cp_model.CpModel()
y=[m.NewIntVar(0,n,'') for _ in types]
m.Add(sum(y)==n)
for i in range(V): m.Add(sum(y[a] for a,c in enumerate(types) if i in c)==d[i])
for i,j in itertools.combinations(range(V),2):
    m.Add(sum(y[a] for a,c in enumerate(types) if i in c and j in c)==R[i,j])
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=to; s.parameters.num_workers=W
st=s.Solve(m); print(k,n,s.StatusName(st),flush=True)
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    cols=[sum(1<<i for i in types[a]) for a in range(len(types)) for _ in range(s.Value(y[a]))]
    Path(__file__).with_name(f'r3_7_{n}.json').write_text(json.dumps(cols)+'\n'); print(cols)
