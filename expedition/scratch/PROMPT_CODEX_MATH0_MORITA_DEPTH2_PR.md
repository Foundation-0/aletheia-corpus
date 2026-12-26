Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/math0` formalizing our **Morita $\Gamma_p$ Depth-2 Shadow Formula (3-Source Decomposition, Upper-Half Duality $\tilde{w}_{p-j} \equiv 8/(j^3 w_j)$, Euler-Number Sum, Half-Range $m=-1$ Law) and Exact Divisor-Refinement & Unique Odd-Doubling Top-Bucket Theorem ($B_{2m}(2s, p) = B_m(s, p)$)**!

Study path: `studies/bala-morita-depth2-odd-doubling`
Target repo: `Foundation-0/math0`
Branch name: `feat/bala-morita-depth2-odd-doubling-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/math0_morita_depth2`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/b3_track1a_p3109_cascade/verify_morita_depth2_and_doubling.py` (`92,777/92,777` checks, `404c0b146dfa`).
2. `$HOME/Projects/expedition/scratch/b3_track1a_p3109_cascade/b3_track1a_p3109_cascade_receipt.txt`.
3. `$HOME/Projects/expedition/scratch/b3_track1a_p3109_cascade/B3_TRACK1A_P3109_WHY_PEEL_DOSSIER.md` (Section 5 has the exact Pure-`Init` Lean 4 blueprint — read it!).
4. Existing `studies/` layout (e.g., `studies/bala-inert-harmonic-and-q21` or `studies/bala-carry-harmonic-uniqueness`) and `.github/workflows/` in `Foundation-0/math0`.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **General Parametric Pure-`Init` Theorems (ALL primes/integers, NOT just finite grids!):**
   - **Divisor-Refinement Carry Equivalence:** for all `d ≥ 1`, `s`, `k`, `p ≥ 1`, `v`,
     `((d * s) * k) / p / d = (s * k) / p` (hence `d * v ≤ (d * s * k) / p ∧ (d * s * k) / p < d * (v + 1) ↔ (s * k) / p = v`), proving exact partition $I_v(s, p) = \bigsqcup_{j=0}^{d-1} I_{dv+j}(ds, p)$ and exact bucket sum $B_v(s, p) = \sum_{j=0}^{d-1} B_{dv+j}(ds, p)$!
   - **Unique Odd-Doubling Top-Bucket Theorem:** for ALL `m : Nat`, odd `s = 2*m + 1`, `p ≥ 5`, and EVERY `1 ≤ k ≤ (p - 1) / 2`:
     `((2 * s) * k) / p = 2 * m ↔ (s * k) / p = m` (3-line exact `Nat` proof!), AND `((2 * s) * k) / p ≠ 2 * m + 1` (upper sub-bucket empty on `1 ≤ k ≤ (p-1)/2`!), proving **$B_{2m}(2s, p) = B_m(s, p)$ IDENTICALLY** for every odd $s = 2m+1$ and every prime $p \ge 5$!
   - **Upper-Half Bucket Degree Bound (`deg Q ≤ s - 1`):** for all `s ≥ 1`, `p ≥ 2`, and `1 ≤ k ≤ p - 1`, `(s * k) / p ≤ s - 1` (general exact `Nat` theorem!).
   - **Polynomial 3-Source Sum Linearity:** exact algebraic decomposition $Q(m) = Q^{(i)}(m) + Q^{(ii)}(m) + Q^{(iii)}(m)$ over $\mathbb{F}_p[m]$ (including rising-factorial to monomial conversion & degree preservation).
2. **Kernel-Checked Exact Modular Certificates (`[]` axioms):**
   - **Exact 0-Free-Parameter 3-Source Morita $\Gamma_p$ Decompositions:**
     - **`(s = 3, p = 3109)`:** $Q^{(i)}(m) = 386m$, $Q^{(ii)}(m) = 2056m^2 + 1043m$, $Q^{(iii)}(m) = 200m^2 + 702m$ (upper buckets `[0, 102, 400]`, sum `502 ≡ 8 * 840 (mod 3109)`), summing identically to **$Q_{3,3109}(m) = 2256 m^2 + 2131 m \pmod{3109}$**! Plus **`(s = 6, p = 3109)`** degree-drop certificate $P_{6,3109}(m) = 2631 m \pmod{3109}$ (2nd difference `0` vs `655 ≠ 0` at control `p = 3119`)!
     - **`(s = 4, p = 7)`:** $Q^{(i)}(m) = 2m$, $Q^{(ii)}(m) = 3m$ (`[m^2]=0` via $H_5 \equiv H_1 \pmod 7$), $Q^{(iii)}(m) = 3m^3 + 3m^2 + 2m$ (upper buckets `[0, 0, 5, 4]`), summing identically to **$Q_{4,7}(m) = 3 m^3 + 3 m^2 \pmod 7$**, plus exact rational $c_2 - c_3 = 196/45 = 4\cdot 7^2/45$ and $Q_{4,7}(-1) \equiv 0 \pmod 7$ vs $Q_{3,3109}(-1) \equiv 125 \not\equiv 0 \pmod{3109}$ (non-universality falsification witness)!
   - **Upper-Half Duality & Euler-Number Identities on Finite Primes (`5 ≤ p ≤ 43`):** kernel-checked $\tilde{w}_{p-j} \equiv 8 / (j^3 w_j) \pmod p$, $\sum \tilde{w}_k \equiv 8 (-1/p) E_{p-3} \pmod p$, and genus-0 $s=1,2$ harmonic identities $\sum w_k H_k \equiv 0 \pmod p$ & $\sum w_k H_{2k} \equiv -8 (-1/p) E_{p-3} \pmod p$!
3. **Standalone Exact Python Verifier (`verify_morita_depth2_and_doubling.py`):**
   - Include clean self-contained verifier (based on the certified `92,777`-check script, ZERO bare `assert`s, ZERO floats, ZERO host paths, ZERO internal IDs), generating deterministic `MORITA_DEPTH2_DOUBLING_CERT.json` + `SHA256SUMS`, verified under `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Include a crisp `README.md` + `EXPOSITION.md` (clean public mathematical exposition of the Morita $\Gamma_p$ depth-2 stratification, recursive derivation, and odd-doubling law in Raz's direct technical voice — author **Ahraz Arifuddin**, `git config user.name "Ahraz Arifuddin"`, ZERO internal IDs like `SOP-*`/`LPI-*`/`Track 1A`/`B3`/`CS-*`, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`!).
4. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/bala-morita-depth2-odd-doubling` -> MUST `PASS`.
   - Commit on branch `feat/bala-morita-depth2-odd-doubling-lean`, push (`git push -q -u origin feat/bala-morita-depth2-odd-doubling-lean`), open PR on `Foundation-0/math0` using `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt (`<=15` lines)** to `$HOME/Projects/expedition/scratch/math0_morita_depth2_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
