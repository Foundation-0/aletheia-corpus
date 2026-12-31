# Beyond the Scalar Glennie Obstruction: Full-Vector Sharp Bounds & Reusable $F_4$ Invariant Reduction on $J_3(\mathbb{O})$

You are conducting a rigorous pure-mathematics investigation in the current working directory (100% offline, using ONLY files staged under `./sources/` and standard Python 3 exact arithmetic `int`, `fractions.Fraction`, `sympy` if installed).

## Local Offline Sources (`./sources/`, read-only)
Read ALL files in `./sources/` first:
- `./sources/math0_523.md` — exact problem specification (`Foundation-0/math0#523`), including exact octonionic slot conventions and two exact numerical controls
- `./sources/glennie_g8_MANUSCRIPT.md` — pinned manuscript of the scalar $G_8 \le 4/27$ proof (`math0#519`, §§3–6)
- `./sources/verify_glennie_g8.py` — exact octonionic matrix oracle for $J_3(\mathbb{O})$ and $G_8$
- `./sources/j3o_g9_MANUSCRIPT.md` — companion $G_9$ / 13 MUBs study (`math0#521`)
- (If present: `./sources/opus68_g9_supremum_MANUSCRIPT.md` — companion global $\sup \|G_9\|^2$ study)

## Core Mathematical Objectives (Every Part Requires Exact Certificates & Honest Scope Tags `N0`/`N1`/`N2_provisional`)

### Part 1 — Full-Vector Sharp Bound for $\|G_8(A,B,C)\|^2$ on Spin-1 Triples
Using the exact $H_8 / G_8$ conventions of `./sources/glennie_g8_MANUSCRIPT.md` and the trace inner product $\langle X,Y\rangle = \mathrm{Tr}(X\circ Y)$ on spin-1 triples $(A,B,C)$ (each having spectrum $\{1,0,-1\}$):
1. **Independent Control Replay (MANDATORY FIRST CHECK):** Independently recompute from raw octonion multiplication tables (zero-shared-code check against `verify_glennie_g8.py`) BOTH controls in slot notation $(23,31,12)$ with $C=\mathrm{diag}(1,0,-1)$, $A=(0\mid 1,1,e_1)$:
   - Control 1: $B=(0\mid e_2,e_4,e_7) \implies$ unnormalized $Q=-4$, $\|G_8\|^2 = 72$; normalized ($A/\sqrt{3}, B/\sqrt{3}$) $\implies Q=-4/27$, $\|G_8\|^2 = 8/81$.
   - Control 2: $B=(0\mid 1+e_2, 1+e_4, 1+e_6) \implies$ unnormalized $Q=0$, $\|G_8\|^2 = 40$; normalized ($A/\sqrt{3}, B/\sqrt{6}$) $\implies Q=0$, $\|G_8\|^2 = 5/729$.
   Verify whether Control 1 (`8/81`) is the true global maximum of $\|G_8(A,B,C)\|^2$ on spin-1 triples OR whether a strictly larger value exists! Do NOT assume the scalar extremizer maximizes the full vector norm!
2. **Sharp Maximum & Equality Characterization up to $F_4$:** Prove the sharp global upper bound (or if open/partial, certify the sharpest exact rational/algebraic lower + upper bounds and exact critical-set structure) on $\|G_8(A,B,C)\|^2$ over all spin-1 triples in $J_3(\mathbb{O})$, and classify equality cases up to $F_4$ (and sign/slot symmetries). Explicitly separate any exploratory numerical search from certified exact algebraic/SOS proofs!

### Part 2 — Reusable $F_4$ Invariant Reduction ($81\mathrm{D} \to 29\mathrm{D}$)
Construct a general, reusable exact reduction for ANY simultaneous $F_4$-invariant scalar objective $F(A,B,C)$ on $J_3(\mathbb{O})^3$:
1. Diagonalize $C = \mathrm{diag}(\lambda_1,\lambda_2,\lambda_3)$ via $F_4$ (stabilizer $\mathrm{Spin}(8)$ on generic spectrum).
2. Reduce $A$ to real first two off-diagonal slots and complex third slot (recording exact stabilizer transitions on every degenerate stratum where off-diagonal norms or imaginary parts vanish!).
3. Quotient the remaining transverse $B$-components by the residual $SU(3)$ (or stabilizer subgroup on degenerate strata) using the Hermitian Gram matrix $G_B = M_B M_B^*$ and $\det M_B$ subject to the exact syzygy $\det G_B = |\det M_B|^2$ + $G_B \succeq 0$, including diagonal entries and complex slot components cleanly.
4. **Explicitly handle ALL rank-deficient and stabilizer strata** (e.g., coincident eigenvalues of $C$, collinear/real $A$ slots, rank $\le 2$ $M_B$), proving no global extremizer can hide on a collapsed stratum!
5. **Symbolic Complexity & Certificate Benchmark:** Quantify and compare exact polynomial degree, monomial count, variable count, and exact rational SOS / elimination proof complexity in reduced coordinates vs raw 81D coordinates on $\|G_8\|^2$ (and on the transfer objectives below).

### Part 3 — General Spectral-Collision Divisibility Theorem
Generalize the eigenvalue-collision divisibility mechanism of §5 of `./sources/glennie_g8_MANUSCRIPT.md`:
1. For fixed spectral frames, characterize EXACTLY which multilinear / polynomial $F_4$-invariants vanish on collision hyperplanes $\lambda_i = \lambda_j$ (and hence are divisible by $(\lambda_i - \lambda_j)^{m_{ij}}$).
2. Determine when multiplicities $m_{ij} \ge 2$ occur and characterize when the residual quotient factor depends ONLY on the frames (independent of eigenvalues) vs retains genuine eigenvalue dependence.
3. Prove explicit **negative counterexamples** showing: (a) invariants that do NOT vanish at repeated eigenvalues, and (b) cases where fixing spin-1 spectra $\{1,0,-1\}$ is NOT sufficient to deduce arbitrary-spectrum bounds!

### Part 4 — Two Independent Nontrivial Transfer Tests
Apply the reusable $F_4$ reduction and spectral-collision framework to AT LEAST TWO independent nontrivial $F_4$-invariant objectives:
1. **Transfer Test 1 — Glennie Degree-9 Identity ($G_9$):** Test the reduction on a contraction / norm squared $\|G_9(A,B,C)\|^2$ (or scalar contraction of $G_9$) on $J_3(\mathbb{O})$, explicitly documenting exact simplification metrics AND any algebraic obstructions where the $G_8$ determinant-product factorization does NOT transfer!
2. **Transfer Test 2 — Jordan Associator / Commutator Invariant:** Test on a genuinely distinct invariant, e.g., squared trace norm of the Jordan associator $\|[A,B,C]\|^2 = \|(A\circ B)\circ C - A\circ(B\circ C)\|^2$ (or higher associator/commutator norm on spin-1 triples), obtaining an exact sharp bound + equality characterization up to $F_4$ (or certified counterexample/obstruction), AND explicitly documenting at least one regime where the reduction fails to simplify optimization!

## Mandatory Exact Verification Suite & Deliverables
Build a clean, self-contained, reproducible verification package in the current directory:
1. `MANUSCRIPT.md` — full self-contained mathematical paper covering Parts 1–4 with crisp Theorem/Proposition/Counterexample statements, explicit novelty tags (`N0`/`N1`/`N2_provisional`), honest scope/obstruction accounting, and zero internal IDs/home paths/vendor names.
2. `verify_f4_glennie_reduction.py` — 100% exact arithmetic (`int`, `fractions.Fraction`; ZERO `float`, ZERO `complex`, ZERO bare `assert`, ZERO `/` true-division) independently checking:
   - Both `#523` controls (`8/81` and `5/729`) from first-principles octonion Fano multiplication,
   - All exact algebraic identities, Gram/determinant syzygies, stabilizer strata checks, sharp bounds, SOS/Positivstellensatz certificates, spectral-collision divisibility & counterexamples, and both transfer tests!
3. `mutate_f4_glennie_reduction.py` — 100% read-only in-memory mutation harness (stdin execution via `subprocess.run([sys.executable, *flags, "-"], input=...)`, propagating outer `-O` and `-W error`, ZERO temp files written to disk) killing `100%` of substantive mathematical & guard mutations (`0` survivors, `0` misattributed).
4. `run_r4.py` — 3-mode isolated determinism harness (`-I -B`, `-I -O -B`, `-I -B -W error`, AST exact-arithmetic & hygiene gate, `--write` / `--check`, works on a `chmod -R a-w` read-only tree, pins expected mutation inventory, strict CLI exit 2 on invalid flags).
5. `R4_RECEIPT.json` and `SHA256SUMS.txt` (relative paths only, `sha256sum -c SHA256SUMS.txt` RC=0, `0` `__pycache__`).
6. `OPUS69_MATH0_523_REPORT.md` (`<= 80` lines) summarizing every proven theorem, exact extremal constants, complexity benchmarks, obstructions/negative results, exact check/mutation/R4 counts, and file SHA-256s.

## AMENDMENT 2026-12-31 (Savant-12 R-4 normalization audit; receipt: opus64_j3o_g9_octonionic_mubs/NORM_AUDIT_CHECK.md; replay script scratch/sprint_dec24/norm_audit_replay_r4.py, 42/42 exact checks PASS; math0#521 norm-fix landed, see opus64_j3o_g9_octonionic_mubs/MATH0_521_NORM_FIX_RECEIPT.md)
1. VERIFIED: the standard G8 of this issue's controls equals nabla_C Q8 = m63.G8_128/128 = m64.G8x128/128 = m64.grad128/128 (same 27-vector V; m63.G8_128 == m64.G8x128 componentwise). The audit recorded the m64 raw-vector function under its pre-fix name G8x64; the math0#521 norm-fix renamed it to G8x128 to match the 128x standard scale.
2. VERIFIED: math0#521's manuscript G8 (verify_j3o_g9_mubs.py, scal(F(1,64),G8x128)) is exactly 2x this standard G8 (4x in norm^2); its <G8,C>=6Q8 and sup||G8||^2=32/81 are doubled-scale (McCrimmon) headlines.
3. VERIFIED by independent first-principles replay (raw Fano octonions, honest X o Y = (XY+YX)/2, exact Q(sqrt2,sqrt3) arithmetic): Control 1 unnormalized Q=-4, ||G8||^2=72; normalized (A/sqrt3,B/sqrt3) Q=-4/27, ||G8||^2=8/81; Control 2 unnormalized Q=0, ||G8||^2=40 (G8 != 0); normalized (A/sqrt3,B/sqrt6) ||G8||^2=5/729.
4. VERIFIED: G8 has multidegree (3,3,2) (degree 2 in C), consistent with G8 = nabla_C Q8; <G8,C> = 3Q by Euler.
5. RECORDED: math0#521's Banach argument (MANUSCRIPT.md:210) proves ||2 nabla_C Q8||^2 <= 4*36*M^2 = 32/81 with M=(4/27)2^(-3/2), hence ||nabla_C Q8||^2 <= 36*M^2 = 8/81; since the normalized canonical triple attains 8/81, sup||G8_std||^2 = 8/81 is ALREADY PROVED SHARP by the shipped math0#521 argument once rescaled.
6. Therefore Part 1's open question ("is 8/81 the true global maximum?") is answered YES; OPUS-69 must verify-and-record this bound (replay both math0#523 controls and the Banach rescale, confirming 8/81) instead of recomputing from scratch, and focus full depth on Parts 2-4.
7. KILL GATE: any G8/G9 norm, pairing, or contraction quoted from math0#521 without the 2x (vector) / 4x (norm^2) rescale is killed; any claimed standard-G8 bound below 8/81 is killed.
8. DONE: math0#521 has now been clarified/verified. The norm-fix commit on study/j3o-g9-octonionic-mubs declares the doubled normalization in docstrings/MANUSCRIPT.md/README.md, fixes the check-label scale mismatch, reports both scales side by side, and adds a canonical(1) cross-check (Q128=512, ||G8_std||^2=72, <G8_std,C>=12=3Q, G8x128==grad128) as a new verifier part norm_scale; the raw-vector function is now named G8x128 (was G8x64). Proven results (sup|Q8|=4/27, the 13 MUBs, the G9 identities) are unchanged.
9. All replays were read-only (python3 -I -B, PYTHONDONTWRITEBYTECODE=1, zero __pycache__, zero edits to sealed opus63/opus64 files, zero network/git).
10. Provenance: SAVANT_4M_SWEEP_12_REPORT.md R-4/C-2 (SHA-256 b5d9622d73ba03e7633c99ec7bb30aeeecc333b33cbc4e42322959c85dedf69b); this amendment adds to the brief and does not remove or modify any existing requirement above.
