Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/math0` formalizing our **Carry-Harmonic Binomial-Stirling Theorem, Unique Uniform-Lift Classification (`(4, 7)` for $s=4$ and newly discovered `(3, 3109)` for $s=3$ across all primes $5 \le p \le 15{,}000$), Reflection Carry Law, and Two-Stage $Q_{21}$ Cancellation**!

Study path: `studies/bala-carry-harmonic-uniqueness`
Target repo: `Foundation-0/math0`
Branch name: `feat/bala-carry-harmonic-uniqueness-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/math0_carry_harmonic`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_receipt.txt` (`13,863/13,863`, `680842604c57`).
2. `$HOME/Projects/expedition/scratch/track1a_symmetry_q21_receipt.txt` (`61,532/61,532`, `8cb5873efeb9`) & `track1a_symmetry_q21_mystery/verify_track1a_symmetry_q21.py`.
3. `$HOME/Projects/expedition/scratch/track1a_p3109_prediction_receipt.txt` (`50,804/50,804`, `2e023b34801a`) & `track1a_p3109_prediction/verify_p3109_prediction.py`.
4. Existing `studies/` sibling layout (e.g., `studies/bala-inert-harmonic-and-q21`) and `.github/workflows/` in `Foundation-0/math0`.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Exact Carry-Binomial / Stirling Polynomial Identity & Reflection Law:**
   - Formalize exact modular arithmetic over $\mathbb{F}_p$ for $w_k = \binom{2k}{k}/(k \cdot 4^{k-1})$, carry buckets $a_k(s,p) = \lfloor sk/p \rfloor$, and $P_{s,p}(m) = \sum_{k=1}^{(p-1)/2} w_k (\binom{m+a_k}{a_k} - 1) \pmod p$.
   - Prove the **general Reflection Carry Law** (ALL primes $p \ge 5$, ALL $1 \le s < p$, ALL $1 \le k \le (p-1)/2$ — pure algebraic `Nat`/`Int` proof, not just finite grid!):
     $$a_k(p - s, p) = k - 1 - a_k(s, p)!$$
   - Prove the **general Single-Bucket Collapse Lemma** for $s \in \{3, 4\}$ (ALL primes $p \ge 5$): for every $1 \le k \le (p-1)/2$, $\lfloor sk/p \rfloor \in \{0, 1\}$, hence $P_{s,p}(m) \equiv B_1(s, p) \cdot m \pmod p$ identically in $\mathbb{F}_p[m]$ (explaining structurally why $p \mid B_1(s,p)$ automatically yields a uniform-in-$m$ lift for $s \in \{3, 4\}$!).
   - Prove the **general Consecutive Carry-List Equivalence Lemma**: if $\forall k \le (p-1)/2, \lfloor sk/p \rfloor = \lfloor (s+1)k/p \rfloor$, then $P_{s,p}(m) \equiv P_{s+1,p}(m) \pmod p$ identically — plus concrete witness `(9, 11)` vs `(10, 11)` sharing root set `{1, 7} ⊂ F_11^×`!
2. **Exact Finite-Grid Uniform-Lift & Pointwise Root Classification (`160` Pairs + `506` Wieferich Pairs):**
   - Kernel-checked exact certificates:
     - $P_{s,p}(1) \equiv -4 W(s, p) \pmod p$ and **`(4, 7)` unique uniform-in-$m$ lift** across `160` pairs ($s = 3..12$, primes $5 \le p \le 61$), with exact root sets for `(4,7)`, `(5,23):[1]`, `(6,13):[1]`, `(9,11):[1,7]`, `(10,11):[1,7]`, `(12,19):[1,5]`.
     - **Empty Wieferich double-lift certificate** across `506` pairs ($s = 3..24$, $5 \le p \le 97$, $\max v_p(W) = 1$).
3. **Kernel-Checked Sporadic Prime `(s = 3, p = 3109)` Certificate & Tauraso Half-Sum Bridge:**
   - Formally prove in Pure-`Init` Lean (`[]` axioms) that `3109` is prime (exact primality certificate / divisor check), **`B_1(3, 3109) ≡ 0 (mod 3109)`** AND **`B_1(3, 3109) ≡ 3805416 = 1224 * 3109 (mod 3109^2)`** (non-Wieferich simple zero!), AND **`B_1(4, 7) ≡ 42 = 6 * 7 (mod 49)`**, plus exact Tauraso identity witness $\sum_{k=1}^{(p-1)/2} \binom{2k}{k}/(k \cdot 4^k) \equiv 2 q_p(2) \pmod p$ on finite primes (`5 <= p <= 100`)!
4. **Two-Stage Exact $Q_{21}$ Algebraic Operator Identity:**
   - Formalize the exact $\mathbb{Z}[a, p]$ operator expansion $Q_2 Q_1$ with $A = Q_1 \Delta$, $B_r = A_r - a p^2 A_{r-1}$, and $B_r + p^5 A_{r-2} = (Q_{21})_r$, proving the exact algebraic decomposition that explains how two-stage leading-unit cancellation bypasses the single-step `(3,5,1,1,1)` obstruction!
5. **Standalone Exact Python Verifier (`verify_bala_carry_harmonic_uniqueness.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `BALA_CARRY_HARMONIC_UNIQUENESS_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
   - Re-verify: `160`-pair polynomial law, `506`-pair Wieferich exclusion, `(s=3, p=3109)` out-of-sample `Δ_1` uniform lift across `m ∈ {-2,-1,0,1,2,7,137,2026}` vs controls `3089, 3119`, AND `s = 3, 4` uniqueness of `3109` & `7` across all `1,752` primes `5 <= p <= 15,000`!
6. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/bala-carry-harmonic-uniqueness` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/bala-carry-harmonic-uniqueness-lean`, push (`git push -q -u origin feat/bala-carry-harmonic-uniqueness-lean`), open PR on `Foundation-0/math0` using `gh pr create --body-file - <<'EOF'`.
7. **Write Receipt (`<=15` lines)** to `$HOME/Projects/expedition/scratch/math0_carry_harmonic_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
