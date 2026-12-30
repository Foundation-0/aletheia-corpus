"""Additional arithmetic and schema controls, separate from independent verification.
Uses candidate only as a CLI program. No changes made to its directory.
"""
from pathlib import Path
import json
import subprocess
import sys
from fractions import Fraction as Q

here = Path(__file__).resolve().parent
snap = Path("[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/heisenberg_lti_blinded_r1")
out = here/"probe_inputs"
out.mkdir(exist_ok=True)

def run(name, data, expected):
    path = out/(name+".json")
    path.write_text(data if isinstance(data,str) else json.dumps(data))
    p = subprocess.run([sys.executable,"-I","-B",str(snap/"verify_heisenberg_lti.py"),
                        "--jobs=1",str(path)],capture_output=True,text=True)
    print(name, "exit", p.returncode)
    print("\n".join(p.stdout.splitlines()[1:]))
    if p.returncode != expected or p.stderr:
        raise ValueError("probe did not reproduce")

def four_sites(a):
    obj = dict(kind="lower",lattice="square",couplings={"J1":[1,1],"J2":[0,1]},
               sites=[[0,0],[1,0],[0,1],[1,1]],group=[[0,1,2,3]],denominator=400,
               identity=-200,e_lb=[-2,1],terms=[[100,[pair]] for pair in
               [[0,1],[0,2],[1,3],[2,3]]]+[[a,[[0,1],[2,3]]],[-a,[[0,2],[1,3]]]])
    # Compute the shifted Rayleigh numerator on |0101> - |1010> directly.
    psi = {(0,1,0,1):1,(1,0,1,0):-1}
    val = (obj["identity"]+2*obj["denominator"])*sum(x*x for x in psi.values())
    for x,b in psi.items():
        for c,match in obj['terms']:
            y = list(x)
            for i,j in match:
                y[i],y[j] = y[j],y[i]
            val += b*c*psi.get(tuple(y),0)
    energy = Q(val, 2*obj["denominator"])
    print("a =",a,"true <W-e> on normalized flip-odd test vector =",energy)
    if energy >= 0 or energy != Q(800-2*a,400):
        raise ValueError("control")
    return obj

run("finite_indefinite",four_sites(1000),1)
run("wide_indefinite",four_sites((1<<63)-201),0)
mg = (snap/"certificates/chain_J2_0p5_majumdar_ghosh_3site.json").read_text()
run("repeated_key",mg.replace('{"kind"', '{"e_lb":[0,1],"kind"'),0)
run("boolean_permutation",mg.replace('[0,1,2]', '[false,true,2]'),0)
upper = json.loads((snap/"certificates/square_J2_0p5_upper_tile4x4.json").read_bytes())
upper['couplings']['J3'] = [1,1]
run("unknown_coupling",upper,0)
