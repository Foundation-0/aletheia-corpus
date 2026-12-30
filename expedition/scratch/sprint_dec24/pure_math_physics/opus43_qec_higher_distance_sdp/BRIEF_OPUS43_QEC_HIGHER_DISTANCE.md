ALETHEIA-SCOPE: pure-lean

# OPUS-43 — Exact-Rational Higher-Distance & Non-Binary Quantum Error-Correcting Code Bounds ((n, K, d))_q

## Scientific Mission (Pure Mathematics & Quantum Coding Theory)

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus43_qec_higher_distance_sdp/`
Final report to write: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus43_qec_higher_distance_sdp/OPUS43_QEC_HIGHER_DISTANCE_REPORT.md`

Our completed study in `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra37_quantum_codes_sdp/` (published as `Foundation-0/math0` PR #508) established exact-rational SDP upper bounds for **binary distance-2 quantum error-detecting codes `((n, K, 2))_2`** using the biased-complement operator $R = (1 - r^2) I - T + r V = (1 - r^2)(I - Q_+ - Q_-) \succeq 0$, yielding 14 exact-rational certificates (including 3 provisional `N2` bounds at $n = 21, 23, 25$).

**This study moves from error detection ($d = 2$, $q = 2$) to genuine quantum error correction ($d = 3, 4$, binary $q = 2$) and non-binary qutrit quantum codes ($q = 3$, $d = 2, 3$)** for **general (possibly non-additive / non-stabilizer) quantum codes `((n, K, d))_q`**, producing **exact-rational, zero-float, zero-shared-code verified infeasibility / upper-bound certificates**!

---

## Mathematical Formulation & Frontier Targets

For any general quantum code $\mathcal{C} \subseteq (\mathbb{C}^q)^{\otimes n}$ of dimension $K = \dim(\mathcal{C})$ and projector $P$ ($\operatorname{Tr}(P) = K$, $P^2 = P = P^\dagger$), let $A_j, B_j$ ($j = 0, \dots, n$) be the Shor–Laflamme / Rains quantum weight enumerators:
$$A_j = \frac{1}{K^2} \sum_{\operatorname{wt}(E) = j} |\operatorname{Tr}(E P)|^2, \qquad B_j = \frac{1}{K} \sum_{\operatorname{wt}(E) = j} \operatorname{Tr}(E P E^\dagger P),$$
where $E$ runs over the nice unitary error basis of $(\mathbb{C}^q)^{\otimes n}$ (normalized so $A_0 = B_0 = 1$). Every general `((n, K, d))_q` quantum code satisfies:
1. **Quantum MacWilliams identity:** $B_j = \frac{K}{q^n} \sum_{i=0}^n K_j(i; n, q^2) A_i$, where $K_j(i; n, q^2) = \sum_{s=0}^j (-1)^s (q^2 - 1)^{j-s} \binom{i}{s} \binom{n-i}{j-s}$ are exact integer Krawtchouk polynomials.
2. **Distance-$d$ Knill–Laflamme condition:** $B_j = A_j$ for all $0 \le j \le d - 1$ (and for pure codes, $A_j = B_j = 0$ for $1 \le j \le d - 1$; we treat **ALL general codes, impure/degenerate included!**).
3. **Non-negativity & Monotonicity:** $0 \le A_j \le B_j$ for all $0 \le j \le n$, with $A_0 = B_0 = 1$.
4. **Rains Shadow Enumerator ($q = 2$ and general $q \ge 2$):**
   $$S_j = \frac{K}{q^n} \sum_{i=0}^n \tilde{K}_j(i; n, q) B_i \ge 0 \quad (0 \le j \le n),$$
   (for $q = 2$: $S_j = \frac{1}{2^n} \sum_{i=0}^n (-1)^i K_j(i; n, 4) B_i$ up to the exact parity/scaling convention — **derive and verify the exact sign and normalization on explicit low-$n$ projectors $P$ for BOTH $q = 2$ and $q = 3$!** For general $q$, recall Rains 1999 Theorem 10 / Huber–Grassl 2020: the unitary shadow enumerator $S_j^{(q)}$ uses the swap operator on two copies and exact integer coefficients $R_j(i; n, q) = \sum_{s=0}^j (-1)^s (q-1)^{j-s} \cdots$ — derive rigorously from $\operatorname{Tr}((\bigotimes_{m \in T} \text{SWAP}_m \otimes \bigotimes_{m \notin T} (I - \text{SWAP}_m/q?)) P^{\otimes 2}) \ge 0$ or the exact Rains shadow transform $S(x,y) = \frac{1}{K} B\big(\frac{x+(q^2-1)y}{?}, \dots\big)$ and **VERIFY ON EXPLICIT $q=2$ AND $q=3$ QUANTUM CODE PROJECTORS** before generating any certificate!).
5. **Exact-Operator Semidefinite Strengthening (Beyond Linear Programming!):**
   - Investigate and prove **exact-rational PSD inequalities** that strictly tighten the Shor–Laflamme + Rains LP for general codes:
     - **(a) State-Polynomial / Rains-Shadow & Partial-Transpose / Multi-Copy PSD Inequalities (Huber–Grassl 2020; Munné–Nemec–Huber 2024; Rains 1999/2000):** e.g., quadratic/cubic $S_k$-invariant PSD moment matrices on $P^{\otimes 2}, P^{\otimes 3}$ (3-copy / symmetric-group algebra $\mathbb{C}[S_3]$ invariants!) OR **biased-complement / Terwilliger-algebra block-diagonal PSD inequalities**!
     - **(b) Non-Binary ($q = 3$) Exact Biased-Complement / Shadow-Moment PSD Operator:** Generalize the exact PSD algebra to $q = 3$ (and check if any non-linear / quadratic inequality in $(A, B, S)$ or Terwilliger-algebra triple-point PSD constraint gives strictly tighter exact-rational bounds than pure LP!).
     - **(c) Integer/Combinatorial Cuts & Exact Dual Certificates:** Every upper bound $K \le K_{\max}$ (or exact infeasibility proof that NO general `((n, K_0, d))_q` code exists!) MUST come with a **100% exact-rational dual certificate** (exact `int`/`Fraction` dual multipliers + exact-rational $LDL^T$ decompositions of every PSD block, proving $M = L D L^T$ with strictly $D_{ii} \ge 0$ and exact dual objective $< 0$ or strictly $< K_0$)!

### Concrete Target Families (Exact Controls `N0` + Open Frontier `N1`/`N2`)

Search and certify a curated, high-impact portfolio of **`14` to `24` exact-rational certificates** spanning THREE regimes:

1. **Regime A — Binary Distance-3 General Quantum Error-Correcting Codes `((n, K, 3))_2`:**
   - **Exact `N0` controls (MUST match known tight limits):** `((5, 2, 3))_2` ($K_{\max} = 2$: prove $K \le 2$, i.e., `((5, 3, 3))_2` infeasible!), `((6, 2, 3))_2` ($K_{\max} = 2$: prove `((6, 3, 3))_2` infeasible!), `((7, 2, 3))_2` (wait: check whether `((7, 3, 3))_2` is ruled out — `((7, 2, 3))_2` Steane has $K_{\max}(7,3)_2 = 2$? Verify carefully! Remember Rains/Grassl!), `((8, 9, 3))_2` (remember Yu–Chen–Lai–Oh constructed `((8, 9, 3))_2` non-additive code? NO, `((9, 12, 3))_2` and `((10, 24, 3))_2` and `((8, 8, 3))_2` — check EVERY exact known general-code lower and upper bound carefully, NEVER contradict a known code!!).
   - **Open Frontier (`n = 8..16`):** Check exact general-code upper bounds at **`n = 8, 9, 10, 11, 12, 13, 14, 15, 16`**! Especially probe the famous open non-additive gaps: `((9, 13, 3))_2` (known code $K=12$, LP bound `13` — can 3-copy/SDP/Terwilliger rule out $K=13$ or certify exact bound?), `((10, 25..28, 3))_2`, `((11, K, 3))_2`, `((12, K, 3))_2`, `((13..16, K, 3))_2`!
2. **Regime B — Binary Distance-4 General Quantum Error-Correcting Codes `((n, K, 4))_2`:**
   - **Exact `N0` controls:** `((6, 1, 4))_2` (AME(6,2): prove $K \le 1$, i.e., `((6, 2, 4))_2` infeasible!), `((7, 1, 4))_2` (famous Rains theorem: NO `((7, 1, 4))_2` exists — prove `((7, 1, 4))_2` infeasible with exact-rational certificate!), `((8, 1, 4))_2` (check $K_{\max}(8, 4)_2$), `((9, K, 4))_2`.
   - **Open Frontier (`n = 10..16`):** Probe `((10, K, 4))_2`, `((11, K, 4))_2`, `((12, K, 4))_2`, `((13, K, 4))_2`, `((14, K, 4))_2`, `((15, K, 4))_2`, `((16, K, 4))_2` — check whether exact-rational Rains + state-polynomial / Terwilliger / SDP inequalities tighten or produce the first exact-rational certificates matching/beating known floating-point LP/SDP bounds!
3. **Regime C — Non-Binary Qutrit Quantum Codes `((n, K, 2))_3` & `((n, K, 3))_3`:**
   - **Exact `N0` controls:** `((4, 1, 3))_3` (AME(4,3) qutrit 4-party state: prove $K \le 1$, i.e. `((4, 2, 3))_3` infeasible!), `((4, 9, 2))_3` (exact `K = 9` stabilizer code — prove $K \le 9$!), `((5, 3, 3))_3` (check $K_{\max}(5,3)_3$!).
   - **Open Frontier (`n = 5..12` for $d=2$, `n = 5..10` for $d=3$):** Specifically check **odd-$n$ qutrit `((n, K, 2))_3`** (the qutrit analogue of Rains's odd-$n$ binary bound!) and **qutrit `((n, K, 3))_3`** (`n = 5..10`) — check if exact-rational Rains shadow + SDP/Terwilliger inequalities yield genuine `N2` or `N1` exact-rational certificates!

---

## Mandatory Soundness, Prior-Art Honesty (Law 4), & Verification Engineering

1. **Explicit Matrix Verification of Every Inequality Before Using It:**
   - Write an explicit low-dimension quantum-projector test suite (`verify_inequalities_explicit.py`) that constructs genuine quantum projectors $P$ (including stabilizer codes, non-additive codes like `((5,6,2))_2` / `((4,9,2))_3` / `((4,1,3))_3`, random impure projectors, tensor products, and exact diagonal/entangled states) in `n = 2, 3, 4, 5` (binary) and `n = 2, 3, 4` (qutrit) and checks **EVERY single linear and PSD inequality** used in the certificate framework with exact zero violation!
   - **CRITICAL:** Never assume an inequality holds for impure/degenerate codes if it only holds for pure or stabilizer codes! Prove every single theorem cleanly in `THEORY_DERIVATION.md` from first principles (for ALL general quantum codes, stating any purity/additivity restriction explicitly — and targeting **UNCONDITIONAL GENERAL CODES**!).
2. **Honest Novelty Classification (`N0` / `N1` / `N2`):**
   - Check EVERY single bound against:
     - Grassl's `codetables.de` (remember: `codetables.de` primarily lists **stabilizer** `[[n, k, d]]_q` bounds, which can be tighter than general `((n, K, d))_q` bounds! NEVER confuse stabilizer impossibility with general-code impossibility, and NEVER claim `N2` against a stabilizer bound!).
     - Rains (1998, 1999, 2000), Ashikhmin–Litsyn (1999), Yu–Chen–Lai–Oh (2007/2008), Grassl–Shor (2008), Huber–Grassl (2020, *Quantum* 4:284), Munné–Nemec–Huber (2024, arXiv:2408.10323), and `math0` PR #508.
   - Default to `N0` for known exact bounds (`((5,2,3))_2`, `((7,1,4))_2`, `((4,1,3))_3`, etc.). Tag `N1` when a certificate provides a **first exact-rational zero-float machine-verified proof** matching an established numerical/floating-point LP/SDP bound (or tightening only float-SDP bounds where literature status is subtle). Tag **`N2` (or `N2_provisional`) ONLY** if an exact-rational certificate strictly improves the best published **general (non-stabilizer)** quantum code upper bound AND you explicitly verify it does not contradict any known code construction!
   - If a stronger SDP relaxation turns out NOT to improve over Shor–Laflamme + Rains LP at some `(n, d, q)`, **report that exact sharpness / equivalence finding honestly** (do NOT inflate `N0`/`N1` into `N2`)!
3. **Pure-Stdlib Exact-Rational Verification Suite (`int` / `Fraction` ONLY — ZERO floats!):**
   - Solver scripts may use `$HOME/.venvs/aletheia-gpu/bin/python3` (`numpy`, `scipy`, `sympy`, `mpmath`) to compute floating-point duals and round/project them into exact rationals.
   - **Verification MUST be 100% pure Python standard library (`int`, `fractions.Fraction`, `json`, `hashlib`, `math` integer ops only — ZERO `float` calls or literals in certificate arithmetic, ZERO `numpy`/`scipy`/`sympy`, ZERO bare `assert`s verified via `ast`!):**
     1. `verify_qec_higher_distance.py`: loads all JSON certificates, recomputes every Krawtchouk & Rains shadow coefficient from exact integer binomials, verifies exact rational $LDL^T$ factorization of every PSD block ($D_{ii} \ge 0$ strictly, exact $M - L D L^T = 0$), checks exact dual feasibility inequalities & strict objective gap certifying $K \le K_{\max}$ (or exact infeasibility of `((n, K_0, d))_q`), and prints a deterministic summary + portfolio digest.
     2. `independent_qec_recheck.py`: **zero shared code** with `verify_qec_higher_distance.py`, using an independent exact arithmetic method (e.g., exact Bareiss leading-principal-minor / Sylvester criterion or independent rational Gaussian elimination + direct polynomial generating-function expansion of Krawtchouk/Rains transforms) to re-verify every certificate!
     3. `mutate_qec_higher_distance.py`: comprehensive mutation suite testing `>= 100` distinct semantic, algebraic, PSD-sign, dual-slack, boundary, and manifest attacks — **`100%` kill rate, `0` survivors!**
     4. `check_boundaries.py`: explicit boundary & edge-case tests (non-PSD blocks, slightly infeasible $K_0$, corrupt Krawtchouk/Rains weights, negative dual multipliers, missing fields, positive controls) — `100%` pass, `0` uncontrolled exceptions.
   - **3x R4 Parity:** Run every stdlib verification script under `-I -B`, `-I -O -B`, and `-I -B -W error` (with `CUDA_VISIBLE_DEVICES=""`): exit `0`, `0` stderr bytes, byte-identical stdout across all 3 modes! Record digests in `R4_PARITY.json` and seal every file in `SHA256SUMS` (`LC_ALL=C` sorted, `sha256sum -c` `100%` OK).

---

## Deliverable

Write a clear, complete, publication-grade technical report at **`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus43_qec_higher_distance_sdp/OPUS43_QEC_HIGHER_DISTANCE_REPORT.md`** containing:
- Exact theorems and derivations (referencing `THEORY_DERIVATION.md`), explicit low-$n$ projector verification summary,
- Full master table of all certified `((n, K, d))_q` bounds across Regimes A (`d=3, q=2`), B (`d=4, q=2`), and C (`q=3, d=2,3`) with exact rational dual bounds, integer $K_{\max}$, best known general-code lower bound, best published general-code upper bound (with full citations), stabilizer comparison note, and honest `N0`/`N1`/`N2` tag,
- Exact explanation of where PSD/Terwilliger/state-polynomial inequalities strictly improved over Shor–Laflamme + Rains LP vs where LP was already sharp,
- Complete `3x R4` parity digests, independent recheck results, mutation kill count (`0` survivors), boundary results, and `SHA256SUMS` verification receipt.
