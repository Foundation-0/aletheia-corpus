# Blinded Mathematical & Formal-Verification Referee Audit (`brouwer_k3`)

You are an independent, strictly adversarial mathematical referee auditing a standalone theorem package in the current directory containing:
- `REPORT_BROUWER_K3.md`
- `BrouwerK3Sharp.lean`
- `verify_brouwer_k3.py`

## Audit Tasks (Read-Only)
1. **Theorem & Proof Audit (`REPORT_BROUWER_K3.md`):**
   - Audit EVERY claimed proved theorem (especially the Round 1 compactness/`l<=1` limits, Peer 1 `gap_k(G) >= -k^(3/2)`, `D_3 < 39`, `Phi_2(H, Delta) > 2 - sqrt(2)` for split `H`, `l = 2` limits `>= min(2 - sqrt(2), c_2)`, regular `>= 3 - sqrt(5)`, trees `>= 1` for `k != 2`, AND Round 2 Sharp Hub Lemma `O(1/D^2)` error + Vertex-Deletion Descent!).
   - Check EVERY boundary/edge case: disconnected graphs, isolated vertices, `D <= m + 1` denominator guards in the Sharp Hub Lemma (`m/(D(D+1)) + m(m+1)/(D(D+1)(D-1-m))`), `k = 1, 2, 3`, `n <= 10`, split vs non-split definitions, HMT dependencies (`gap_2 >= 0` and trees).
   - Check whether any claimed proof has a subtle logical gap, hidden hypothesis, or unjustified limit interchange.
2. **Exact Lean Scope (`BrouwerK3Sharp.lean`):**
   - Report the EXACT theorems proved in `BrouwerK3Sharp.lean` (algebraic identities / spectral lemmas / finite certs vs what stays prose-only in `REPORT_BROUWER_K3.md`). Check for `sorry`, custom axioms, `native_decide`, or vacuous hypotheses.
3. **Exact Python Verifier (`verify_brouwer_k3.py`):**
   - Check for silent floats, missing cases, or overclaims in the 315,638 checks (and clearly distinguish exact integer/rational checks from any floating-point numerical evidence).

## Required Output Format
Write your final response directly (read-only mode; do not edit files) in under 45 lines with:
- **VERDICT:** `PASS` / `PASS_WITH_SCOPE_TIGHTENING` / `FAIL`
- **Sharp Hub Lemma & `l = 2` Limit Rigor Check**
- **Exact Lean Scope**
- **Concrete Issues / Tightening Required** (ranked P0 / P1 / P2).
