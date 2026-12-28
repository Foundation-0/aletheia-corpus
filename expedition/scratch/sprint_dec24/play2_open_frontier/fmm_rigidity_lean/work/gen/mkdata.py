"""Write FmmRigidity/Data444.lean from q444_cert.json."""
import json, sys
c = json.load(open('q444_cert.json'))
def rows(rs, ind='  '):
    return '[' + (',\n' + ind).join('[' + ', '.join(str(x) for x in r) + ']' for r in rs) + ']'
out = []
out.append('''/-!
# Data for the rank-48 `⟨4,4,4⟩` scheme

Factors are scaled to integers: the rational scheme is `U t = U2 t / 2`, `V t = V2 t / 2`,
`W t = W1 t`. Matrices are flattened row-major. Indices start at zero.
-/

namespace FmmRigidity.Data444
''')
out.append('/-- `2 * U t`, row-major. -/\ndef u2 : List (List Int) :=\n  ' + rows(c['U2']) + '\n')
out.append('/-- `2 * V t`, row-major. -/\ndef v2 : List (List Int) :=\n  ' + rows(c['V2']) + '\n')
out.append('/-- `W t`, row-major. -/\ndef w1 : List (List Int) :=\n  ' + rows(c['W']) + '\n')
out.append('/-- The 32 terms with integral outer product. -/\ndef integral : List Nat := ' + json.dumps(c['A']) + '\n')
out.append('/-- The 16 terms with fractional outer product. -/\ndef fractional : List Nat := ' + json.dumps(c['B']) + '\n')
A, B = c['A'], c['B']
es = ', '.join(f"({A[a]}, {B[b]}, {'true' if bi else 'false'})" for a, b, ai, bi in c['edges'])
assert all(ai for a, b, ai, bi in c['edges'])
out.append('''/-- The 256 conflicts `(i, j, bi)`: the word `U i V i W b U j V j W b'` with `b = i` if `bi`
and `b = j` otherwise has trace `1/2`. -/
def edges : List (Nat × Nat × Bool) :=
  [''' + es + ''']
''')
for k, bs in enumerate(c['bases']):
    ws = ', '.join(f"({w[0]}, {('some ' + str(w[1])) if len(w) > 1 else 'none'})" for w in bs['words'])
    out.append(f'/-- Mode {k}: the 16 basis words. -/\ndef words{k} : List (Nat × Option Nat) := [{ws}]\n')
    out.append(f'/-- Mode {k}: the integer basis matrices, row-major. -/\ndef basis{k} : List (List Int) :=\n  ' + rows(bs['N']) + '\n')
    out.append(f'/-- Mode {k}: row `4 r + s` expresses the matrix unit `E_rs` in the basis. -/\ndef coeff{k} : List (List Int) :=\n  ' + rows(bs['C']) + '\n')
out.append('end FmmRigidity.Data444\n')
open(sys.argv[1], 'w').write('\n'.join(out))
