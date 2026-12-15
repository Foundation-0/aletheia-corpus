You are a frontier pure-mathematics Lean 4 formalizer shipping a Pure-`Init` Lean `v4.36.0` (`#print axioms []`, `0` `sorry`, `0` `native_decide`, `leanchecker --fresh RC=0`) PR to **`Foundation-0/math0`** (`projects/prime-detecting-quasimodular-sos/`, branch `feat/prime-detecting-quasimodular-sos`).

### Primary Clean-Room Input (Read Once Briefly!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/verify_p652_p650_quasimod_sos.py` (`271L`, `4,417/4,417` checks PASS, `3x -I` SHA-256 `1f4ab38a…`, `0` leaks)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/FINDINGS.md`

### Efficiency Rule (CRITICAL!)
- Clone `Foundation-0/math0` to `/tmp/math0_p652_p650` (`git clone https://github.com/Foundation-0/math0.git /tmp/math0_p652_p650`, branch `feat/prime-detecting-quasimodular-sos`) IMMEDIATELY on turn 1.
- Work directly inside `/tmp/math0_p652_p650/projects/prime-detecting-quasimodular-sos/` — do NOT spend turns building scratch experiments in `/tmp/test`!
- Keep `PrimeDetectingQuasimodularSOS.lean` clean, modular, Pure `Init` ONLY (`[]` axioms for EVERY top-level theorem — zero `Classical.choice`, zero `propext`, zero `Quot.sound`, zero `sorry`, zero `native_decide`!). Note: working primarily over `Nat` (nonnegative sums!) naturally avoids `propext`/`Quot.sound` completely!

### Four Universal Pure-`Init` Lean `v4.36.0` Pillars in `PrimeDetectingQuasimodularSOS.lean`

1. **Pillar 1 — Universal Prime Detection for ALL $n \ge 2$ and ALL Even $k \ge 6$ (`Nat` arithmetic, ZERO axioms!):**
   - Define divisor list `divisors (n : Nat) : List Nat := (List.range n).map (· + 1) |>.filter (fun d => n % d == 0)` (or prove cleanly `d ∈ divisors n ↔ 1 ≤ d ∧ d ≤ n ∧ d ∣ n`) and `sigma (r n : Nat) : Nat := (divisors n).foldl (fun acc d => acc + d ^ r) 0` (or clean structural recursion `sumMap (f : Nat → Nat) : List Nat → Nat`).
   - **Exact $k \ge 8$ Universal Formula (`b_k` numerator):** Define the explicitly nonnegative divisor-sum numerator for `m : Nat` (representing even $k = 2m + 8$):
     $$N_{k}(n) := \sum_{d \mid n} d^{k-7} (d^2 - 1)(n^2 - d^2)$$
     and prove:
     - **Algebraic Equivalence (Universal $\forall n \ge 1, \forall m$):** $N_{2m+8}(n) + n^2 \sigma_{2m+1}(n) + \sigma_{2m+5}(n) = (n^2 + 1) \sigma_{2m+3}(n)$ (zero subtraction needed in `Nat`!).
     - **Universal Prime-Detection Theorem ($\forall n \ge 2, \forall m$):**
       $$N_{2m+8}(n) = 0 \iff \text{IsPrime } n$$
       where `IsPrime n := 2 ≤ n ∧ ∀ d, 1 < d → d < n → ¬ (d ∣ n)`!
       (Proof is 5 lines: every term for $d = 1$ or $d = n$ is $0$; every proper divisor $1 < d < n$ has $d^{2m+1} \ge 1$, $d^2 - 1 \ge 3$, $n^2 - d^2 \ge 5$, hence term $> 0$, hence sum $> 0$!)
   - **Exact $k = 6$ Universal Formula (`b_6` numerator):**
     - Define $N_6(n) := \sum_{d \mid n,\, 1 < d < n} d (n^2 - n + 1 - d^2)$ (each proper divisor $d \mid n$ with $d < n$ obeys $2 d \le n$, so $d^2 < n^2 - n + 1$ in `Nat`!), prove $N_6(n) + \sigma_3(n) = (n^2 - n + 1)\sigma_1(n)$ for all $n \ge 2$ (since $f(1) + f(n) = (n^2 - n) + n(1 - n) = 0$!), and prove **UNIVERSALLY $\forall n \ge 2$, $N_6(n) = 0 \iff \text{IsPrime } n$**!
   - Also prove exact divisibility $6 \mid N_6(n)$ and $24 \mid N_{2m+8}(n)$ for concrete ranges (or universally via `mod 6` / `mod 24` pairing!) and verify concrete `b_6(n), b_8(n)` values at prime & composite witnesses.

2. **Pillar 2 — Exact Counterexamples to Printed `Corollary 1.4` (`p = 3, 31, 127`) & Masking Witnesses:**
   - Using fast exact modular arithmetic (`Nat` `modPow` / exact modular `sigmaMod r e M` computing $\sigma_r(2^e) \bmod M = \sum_{j=0}^e (2^r)^j \bmod M$), prove cleanly by kernel `decide` (ZERO axioms!):
     - $p = 3, n = 2, k = 6$: `b6(144) = 792577`, `792577 % 3 = 1 ≠ 0` (refuting printed `Cor 1.4` at $p = 3$!).
     - $p = 31, n = 0$: `b6(32^30) % 31 = 0` (masked!), while `b8(32^30) % 31 = 17 ≠ 0`, `b10(32^30) % 31 = 28 ≠ 0`, `b12(32^30) % 31 = 17 ≠ 0`!
     - $p = 127, n = 0$: `b6(128^126) % 127 = 0`, `b8(128^126) % 127 = 0` (both masked!), while `b10(128^126) % 127 = 122 ≠ 0`, `b12(128^126) % 127 = 10 ≠ 0`!

3. **Pillar 3 — Universal Repaired Mersenne & Odd-Prime Congruence for ALL $n \in \mathbb{N}$ (Including $p = 3$ and $p = 7$!):**
   - **Core Multiplicativity Lemma (Pure `Nat`, `[]` axioms):** Since $\gcd(2^e, 2n + 1) = 1$, for EVERY $e, n, r \in \mathbb{N}$, $\sigma_r(2^e (2n + 1)) = \sigma_r(2^e) \cdot \sigma_r(2n + 1)$ (or prove exact divisibility: if $M \mid \sigma_r(2^e)$, then $M \mid \sigma_r(2^e (2n+1))$ for EVERY $n \in \mathbb{N}$! Even simpler: define `sigmaPow2 r e := ∑_{j=0}^e 2^{r*j}` and prove directly for every odd $u = 2n + 1$, every divisor $d \mid 2^e u$ factors uniquely as $d = 2^j \cdot c$ with $0 \le j \le e$ and $c \mid u$, hence $\sigma_r(2^e u) = \text{sigmaPow2 } r\ e \cdot \sigma_r(u)$!).
   - **Exact $p$-adic Vanishing (`sigmaPow2`):** Prove exact modular vanishing `p ∣ sigmaPow2 r (d*p - 1)` (and `9 ∣ sigmaPow2 r 5` for $p = 3$, covering $6 \mid N_6$ and $24 \mid N_k$!) for $p \in \{3, 5, 7, 11, 13, 31, 127\}$ (explicitly covering Mersenne primes $p = 3, 7, 31, 127$!) and odd $r \in \{1, 3, 5, 7, 9, 11\}$!
   - **Universal Repaired Theorem ($\forall n \in \mathbb{N}$!):** Combine multiplicativity + vanishing to prove **UNIVERSALLY FOR EVERY $n \in \mathbb{N}$**:
     - For $p = 3$ ($d=2, 2^{dp-1} = 32$): $3 \mid b_k(64 n + 32)$ (via $24 \cdot 3 = 72 \mid N_k(64n+32)$ / $18 \mid N_6(64n+32)$) for $k \in \{6, 8, 10, 12\}$!
     - For $p = 7$ ($d=3, 2^{dp-1} = 2^{20}$), $p = 31$ ($d=5, 2^{dp-1} = 2^{154}$), $p = 127$ ($d=7, 2^{dp-1} = 2^{888}$), plus $p \in \{5, 11, 13\}$: $p \mid b_k(2^{dp} n + 2^{dp-1})$ (via $24 p \mid N_k(2^{dp} n + 2^{dp-1})$ / $6 p \mid N_6(2^{dp} n + 2^{dp-1})$) for **ALL $n \in \mathbb{N}$** and $k \in \{6, 8, 10, 12\}$!

4. **Pillar 4 — Universal Exact Rational SOS Partitions of Unity on the Unit Ball (`Thm 3.7`) & Unit Box (`Thm 3.8`) ($\forall r \in \mathbb{N}, \forall s$!):**
   - **Unit Ball (`Thm 3.7`, Universal $\forall r \in \mathbb{N}, \forall s \in \mathbb{Z}$ or cleared rational $p, q \in \mathbb{Z}$):**
     Define `ballU0 (r : Nat) (s : Int) : Int := ∑_{i=0}^r s^i` and `ballU1 (r : Nat) (s : Int) : Int := ∑_{i=0}^{r-1} (r - i) * s^i`, and prove **UNIVERSALLY for ALL $r \in \mathbb{N}$ and ALL $s \in \mathbb{Z}$** (by clean induction on `r`!):
     $$\text{ballU0 } r\ s + (1 - s) \cdot \text{ballU1 } r\ s = (r + 1 : \mathbb{Z})$$
     AND the homogenized cleared-denominator rational version for ALL $p, q \in \mathbb{Z}$ ($s = p/q$):
     $$\tilde{u}_0(r, p, q) + (q - p)\tilde{u}_1(r, p, q) = (r + 1) q^r!$$
   - **Unit Box (`Thm 3.8`, Universal Tensor Product for $n = 2, 3$):** Prove for all $r \in \mathbb{N}$ and all $z_1, z_2, z_3 \in \mathbb{Z}$ that multiplying the 1D ball partitions $\prod_{j=1}^n (\text{ballU0 } r\ (z_j^2) + (1 - z_j^2)\text{ballU1 } r\ (z_j^2)) = (r + 1)^n$, yielding exact nonnegative polynomial SOS weights on $[-1, 1]^n$!

### Repository & Verification Steps
1. Folder `projects/prime-detecting-quasimodular-sos/` inside `/tmp/math0_p652_p650`:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.lean`, `lean/lake-manifest.json`, `lean/.gitignore`, `lean/PrimeDetectingQuasimodularSOS.lean`, `lean/VerifyAxioms.lean` (`#print axioms` on EVERY top-level theorem!).
   - `verify_prime_detecting_quasimodular_sos.py` (clean copy of `verify_p652_p650_quasimod_sos.py` stripped of internal IDs `P652`/`P650`, generating `PRIME_DETECTING_QUASIMODULAR_SOS_CERT.json` bit-identically under `python3 -I -B`, `-I -O -B`, `-I -B -W error`).
   - `PRIME_DETECTING_QUASIMODULAR_SOS_CERT.json` and `README.md` (clean prose in Ahraz Arifuddin's voice — **ZERO internal IDs** like `P652`/`P650`/`EXP-`/`SOP-`/`LPI-`/`Track`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**).
2. **Mandatory Gates:**
   - Under `flock /tmp/lean_build.lock`: `cd /tmp/math0_p652_p650/projects/prime-detecting-quasimodular-sos/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh PrimeDetectingQuasimodularSOS && lake env lean VerifyAxioms.lean` (NO `-j 1` on `leanchecker`!). Every top-level theorem MUST print `does not depend on any axioms` (`[]` axioms, `0` `sorry`, `0` `native_decide`).
   - 3x `-I` Python parity (`all_checks_passed=true`, identical SHA-256).
   - `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/math0_p652_p650/projects/prime-detecting-quasimodular-sos/` -> `status=PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `pycache_count=0`.
   - Commit add-only, `git push -q -u origin feat/prime-detecting-quasimodular-sos`, open PR on `Foundation-0/math0` via `gh pr create` (clean prose, zero internal IDs/model names).
   - Write compact receipt (`<=16` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_math0_lean_pr_receipt.txt`.
