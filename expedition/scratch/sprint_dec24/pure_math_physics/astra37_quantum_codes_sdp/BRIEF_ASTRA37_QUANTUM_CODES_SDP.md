# BRIEF: `ASTRA-37` — Exact-Rational Quantum Error-Correcting Code (`((n, K, d))_q`) & `k`-Uniform / AME State Upper Bounds via Quantum Shadow & State-Polynomial SDP

## Mission & Scientific Standard
You are executing a high-impact pure-mathematics / quantum-information **SOP-28 Tangential Aperture** strike targeting **open integer bounds for Quantum Error-Correcting Codes `((n, K, d))_q` (non-additive and stabilizer codes over qubits $q=2$ and qutrits/ququarts $q=3, 4$) and `k`-Uniform / Absolutely Maximally Entangled (`AME(n, q)`) quantum states** (`Foundation-0/math0` / `physics0` target).

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra37_quantum_codes_sdp/`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). You may use numerical SDP/LP solvers (`scipy`, `cvxpy`, `scs`, `clarabel`, `numpy` via `$HOME/.venvs/aletheia-gpu/bin/python3` or system python) to *search* for dual certificates, **BUT the final verifier `verify_quantum_codes.py` MUST be 100% pure Python stdlib (`int`, `fractions.Fraction`, `json`, `math`, `hashlib`, `ast`) with ZERO floats, ZERO true divisions `/`, ZERO bare `assert`s, and ZERO precomputed tables trusted from disk!**

## Stage 0: Rigorous 2025–2026 Prior-Art Reconnaissance (Before Heavy Compute)
Survey the EXACT current best-known rigorous upper and lower bounds as of 30 December 2026 across:
- Grassl's `codetables.de` (stabilizer and non-additive `((n, K, d))_2`, `((n, K, d))_3`, `((n, K, d))_4` tables)
- Rains (1998, 1999) Quantum Shadow Enumerator & Quantum Weight Enumerator LP bounds (`IEEE Trans. Inf. Theory`)
- Huber–Gühne–Siewert (2017), Huber–Eltschka–Siewert–Gühne (2018) `AME(n, d)` & `k`-uniform tables (`arXiv:1608.06228`, `arXiv:1708.06298`)
- Munné–Nemec–Huber (2024–2026) SDP bounds on quantum codes (`arXiv:2408.10323`, quantum Terwilliger / state-polynomial / Lovász-theta / invariant-ring hierarchies, plus any 2025–2026 arXiv / Zenodo / GitHub / Open-Math-Agents updates!)
- Explicit non-additive constructions (Rains–Hardin–Shor–Sloane `((5, 6, 2))`, Yu–Chen–Lai–Oh `((9, 12, 3))`, `((10, 24, 3))`, Cross–Smith–Smolin–Zeng, Shi et al.).

Identify the **sharpest live open integer gaps** where an **exact-rational** dual certificate (Quantum Rains Shadow + Quantum State-Polynomial / Terwilliger / Complete-Weight-Enumerator / Local-Unitaries Invariant SDP, or exact integer-programming cuts on pure/impure weight enumerators) has a genuine shot at:
1. **Strictly lowering an open integer upper bound $K_{\max}(n, d)_q$ or proving nonexistence of an open `((n, K, d))_q` or `AME(n, q)` / `k`-uniform state (`N2`)**, OR
2. **Proving the first exact-rational zero-float dual certificate for a bound previously supported only by floating-point SDP numerics (`N1`)**,
PLUS **3–4 exact tight classical/quantum controls (`N0`)** (e.g., `((5, 2, 3))_2`, `((6, 1, 4))_2`, `((7, 2, 3))_2` or `AME(4, 2)` impossibility / `AME(7, 2)` impossibility / `((5, 6, 2))_2` optimality / `((8, 9, 3))_2` or `((9, 12, 3))_2`)!

Record EVERY located reference, exact bound, scope (pure vs impure, stabilizer vs general non-additive, exact vs floating-point SDP), date, and URL/DOI in `PRIOR_ART_QUANTUM_CODES.md`. **NEVER inflate an `N0` result to `N1`/`N2`, and NEVER confuse stabilizer-only bounds with general non-additive bounds!**

## Stage 1: Exact-Rational Quantum Dual Certification
Construct exact-rational certificates (zero floats, exact integer/rational `LDL^T` or Gram PSD blocks + exact rational LP/dual multipliers verifying all Quantum MacWilliams, Quantum Shadow, Rains unitary-invariant / Terwilliger / state-polynomial inequalities from first principles):
- For every certificate, clearly state the **exact mathematical theorem proved**:
  - Whether it applies to **ALL general (possibly non-additive, possibly impure) quantum codes `((n, K, d))_q`** (preferred!) or pure/stabilizer codes (explicitly labeled!).
  - Exact rational dual bound $U \in \mathbb{Q}$ and implied integer floor $\lfloor U \rfloor$ (or exact contradiction $0 \le \text{negative rational}$ proving nonexistence of `((n, K, d))_q` or `AME(n, q)` / `k`-uniform state!).
- Remember the lesson of exact dual certification: **every floating-point solver "improvement" MUST survive exact rational dual certification** — any apparent numerical drop that vanishes under exact dual projection is honestly documented and discarded!
- Target a rich, verified portfolio of **8–14 exact-rational certificates** covering genuine `N2` / `N1` breakthroughs (where achievable!) alongside sharp `N0` exact optimality / impossibility controls (`AME(4,2)`, `AME(7,2)`, `((5,2,3))_2`, `((6,1,4))_2`, `((5,6,2))_2`, etc.).

## Stage 2: Day-0 Hardened Zero-Float Pure-Stdlib Verifier & Mutation Audit
Build `verify_quantum_codes.py` to our strictest **Day-0 hardened** standard:
1. **Zero trusted precomputed tables:** Independently compute Krawtchouk polynomials, Quantum MacWilliams transforms, Quantum Shadow transforms, Rains unitary-invariant / Terwilliger / state-polynomial block matrices directly from $(n, q, d)$ in exact `int`/`Fraction` arithmetic, with built-in algebraic self-tests (e.g., MacWilliams involution $M^2 = q^{2n} I$, shadow transform identities on small $n$, exact block multiplicativity).
2. **Day-0 Hardening Guards:**
   - AST self-audit: `floats=0`, `true_div=0`, `assert=0`, `imports=stdlib`.
   - Reject duplicate JSON keys (`object_pairs_hook`), unknown schema keys, `bool` values passed as `int` (`isinstance(x, int) and not isinstance(x, bool)`), non-positive denominators, asymmetric PSD blocks, indefinite pivots (including zero-diagonal nonzero off-diagonal), negative dual multipliers, or mismatched $(n, K, d, q)$ headers.
3. **Exhaustive Mutation Suite (`mutate_quantum_codes.py`):**
   - Mutate every certificate across PSD corruption, dual-multiplier sign flip, bound tightening, duplicate JSON keys, bool indices, parameter mismatch, and schema violation — achieve **`100%` kill rate (`0` survivors)**.
4. **`3x R4` Parity & `SHA256SUMS`:**
   - Run `verify_quantum_codes.py` and `mutate_quantum_codes.py` under all 3 strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming byte-identical stdout and empty stderr, and seal `SHA256SUMS`.

## Required Deliverables
1. `ASTRA37_QUANTUM_CODES_REPORT.md` — Publication-grade report containing:
   - Executive verdict & honest `N2` / `N1` / `N0` tally
   - Full theorem table (parameters `((n, K, d))_q` or `AME(n, q)` / `k`-uniform, scope [general vs pure/stabilizer], exact rational bound $U$, implied integer bound $\lfloor U \rfloor$, best known construction $L$, sharpest located prior bound + citation, honest `N2`/`N1`/`N0` tag)
   - Exact mathematical derivation of every inequality verified by `verify_quantum_codes.py`
   - `3x R4` parity & `100%` mutation kill summary
   - Honest failure/negative-search accounting (including any float-solver phantoms debunked by exact dual certification!).
2. `PRIOR_ART_QUANTUM_CODES.md` — Complete verified literature ledger (up to Dec 30, 2026) with URLs/DOIs.
3. `certificates/*.json`, `verify_quantum_codes.py`, `mutate_quantum_codes.py`, `generate_quantum_codes.py`, `verification.txt`, `mutation_audit.txt`, and `SHA256SUMS`.
