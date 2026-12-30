import io

def sub(path, pairs):
    s = open(path).read()
    for old, new in pairs:
        if old not in s:
            print("MISS in", path, ":", old[:60].replace("\n", " "))
        s = s.replace(old, new)
    open(path, "w").write(s)

B = "audit/prB/pkg/README.md"
A = "audit/prA/pkg/README.md"

sub(B, [
("""- `verify_f4_hsplit_sweep.py`: independent exact verifier. Python stdlib only,
  zero floats, no bare asserts. Re-derives every Krawtchouk entry two ways,
  re-checks all 143 exclusion certificates column by column, and re-checks the
  live table snapshot against the raw HTML pages by SHA-256.""",
"""- `verify_f4_hsplit_sweep.py`: independent exact verifier. Python stdlib
  only, zero floats, no bare asserts. It re-derives every Krawtchouk entry
  two ways and re-checks all 143 exclusion certificates column by column.
  It also re-checks the live table snapshot against the raw HTML pages by
  SHA-256."""),
("""- The Lean theorems prove that no weight distribution satisfying the
  Hermitian-rank-h Delsarte system exists, for every rank h in range. The step
  from "a linear [n,k,d] code exists" to "its weight distribution satisfies one
  of these systems" is the standard Hermitian-rank argument and is carried by
  the Python verifier and the proofs here, not by a separate Lean theorem.""",
"""- The Lean theorems prove that no weight distribution satisfying the
  Hermitian-rank-h Delsarte system exists, for every rank h in range.
- The step from "a linear [n,k,d] code exists" to "its weight distribution
  satisfies one of these systems" is the standard Hermitian-rank argument.
  It is carried by the Python verifier and the proofs here, not by a separate
  Lean theorem."""),
("""- "New" means new against the sources searched (compiled MinT/Sambale/Maruta/
  Feulner/Grassl tables and the live codetables.de snapshot of 2026-12-29), not
  a claim of first publication anywhere.""",
"""- "New" means new against the sources searched: the compiled
  MinT/Sambale/Maruta/Feulner/Grassl tables and the live codetables.de
  snapshot of 2026-12-29. It is not a claim of first publication anywhere."""),
])

sub(A, [
("""- `verify_2bga_css_codes.py`: independent exact verifier. Python stdlib only,
  zero floats, no bare asserts. Rebuilds the group Cayley table from
  GAP-numbered permutations, rebuilds the check matrices, re-checks CSS
  orthogonality, ranks, and re-proves the exact distance 14 with its own
  cluster enumeration (`scripts/pydist.py`, a different branching rule from
  the C engine that produced the original record).""",
"""- `verify_2bga_css_codes.py`: independent exact verifier. Python stdlib
  only, zero floats, no bare asserts. It rebuilds the group Cayley table from
  GAP-numbered permutations and rebuilds the check matrices. It re-checks CSS
  orthogonality and ranks. It re-proves the exact distance 14 with its own
  cluster enumeration (`scripts/pydist.py`), which uses a different branching
  rule from the C engine that produced the original record."""),
("""[[192,12,14]] over SmallGroup(96,17), construction sets a = {0,1,15},
b = {0,20,85}: 192 qubits, 12 logical qubits, distance 14, check weight 6,
column weight 3, kd^2/n = 49/4 = 12.25 (above the Gross code value 12).""",
"""[[192,12,14]] over SmallGroup(96,17), construction sets a = {0,1,15},
b = {0,20,85}. It has 192 qubits, 12 logical qubits, distance 14, check
weight 6, and column weight 3. Its kd^2/n is 49/4 = 12.25, above the Gross
code value 12."""),
("""- k >= 12: twelve X-logicals in ker(HZ) independent modulo rowspace(HX), and
  twelve Z-logicals in ker(HX) independent modulo rowspace(HZ), each with an
  explicit dual witness in the opposite kernel.""",
"""- k >= 12: twelve X-logicals in ker(HZ) independent modulo rowspace(HX),
  and twelve Z-logicals in ker(HX) independent modulo rowspace(HZ). Each
  carries an explicit dual witness in the opposite kernel."""),
("""- The Lean package certifies k >= 12 and d <= 14 directly; the matching upper
  bounds rest on the Python verifier as stated above.""",
"""- The Lean package certifies k >= 12 and d <= 14 directly.
- The matching upper bounds rest on the Python verifier, as stated above."""),
])
print("edits applied")
