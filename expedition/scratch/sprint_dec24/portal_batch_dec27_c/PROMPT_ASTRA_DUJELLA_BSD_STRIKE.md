# Frontier Mathematical Strike: Dujella 2026 High-Rank Torsion Curves × OpenAI Math Dec 25 BSD / Selmer / Gram-Corner Certificates

You are an independent mathematical & formal-verification researcher operating under strict exact-arithmetic discipline (zero hand-waving, zero bare `assert`s, zero shared-code circularity, CPU-only `CUDA_VISIBLE_DEVICES=""`).

## Primary T0 Inputs (Read Directly From Disk)
1. Dujella lossless harvest:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/raw_t0/dujella/torsquad_parsed.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/raw_t0/dujella/icarm_curve_5641.html`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/raw_t0/dujella/torsquad.html`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/raw_t0/dujella/tors.html`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/raw_t0/dujella/rankhist.html`
2. OpenAI Math Dec 25 Why-Peel deliverables (Papers 1-8):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/WHY_PEEL_PAPERS_5_8.md` (especially Paper 6 `389A1` exact rational Gram-corner `#Sha = 1` bound, Paper 7 & Paper 8 seams)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/WHY_PEEL_PAPERS_1_4.md` (especially Paper 3 rank/tower certificates)
   - Raw `.tex` files if needed under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/`

## Core Research Objectives
Write all final outputs into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/bsd_dujella_strike/deliverable/`.

1. **Exact Arithmetic Audit of ICARM Curve #5641 (Mordell Curve, Rank >= 18):**
   - Parse every exact integer/rational datum and all 18 witness points from `icarm_curve_5641.html` ($y^2 = x^3 + 10214076922742683600412098584941792089884$).
   - Verify with exact `int` / `fractions.Fraction` arithmetic (no floating-point shortcuts) that all 18 points lie strictly on the curve, compute exact group-law sums/differences and naive heights, independently verify linear independence / height-pairing Gram matrix & regulator against the reported `4560850669596653123947.28...`, and analyze its exact discriminant, prime factorization of $k$ / bad-reduction primes, Tamagawa factors, and real period.
   - Stress-test the Paper 6 exact rational Gram-corner certification operator (`#Sha = 1` via exact rational upper bound `< 9` on an odd square) against rank-18 high-regulator Mordell curves: quantify the exact scaling wall (height-pairing conditioning, precision bits needed for $\det H$ and $L^{(18)}(E,1)/18!$, torsion vs Tamagawa denominator cancellation) and prove a sharp structural obstruction OR concrete repair/upgrade!

2. **Exact Audit of Dujella 2026 Quadratic-Field Torsion Records & Parity-Conditional Rank Gaps:**
   - Analyze all 26 Kenku-Momose-Kamienny torsion structures in `torsquad_parsed.json`, focusing sharply on the 2026 records (`Adzaga Z/12Z rank>=8 cond 9`, `Benamara Z/3ZxZ/3Z rank>=10 over Q(sqrt(-3))`, `Costa-Lozano-Robledo rank>=34 root number -1`, `Helm Z/2ZxZ/10Z`) and the 4 parity-conditional rank-gap structures (`Z/8Z`, `Z/12Z`, `Z/2ZxZ/2Z`, `Z/2ZxZ/6Z`).
   - Build exact rational / quadratic-field (`Q(sqrt(d))`) algebraic tests for torsion order, Mazur/Kenku-Momose-Kamienny invariants, base-change / quadratic-twist decomposition $E(K) \otimes \mathbb{Q} \cong E(\mathbb{Q})\otimes\mathbb{Q} \oplus E^d(\mathbb{Q})\otimes\mathbb{Q}$, and explicit 2-isogeny / 2-Selmer parity-obstruction toys demonstrating exactly what an unconditional rank certificate requires to close each conditional gap (`10->11`, `8->9`, `22->23`, `10->11`).

3. **SOP-27 Recursive Why-Peel + Exact Operator Transfer / Obstruction Certificate:**
   - Strip domain vocabulary to bare algebraic operators (Mordell-Weil height Gram matrix, torsion-scaled BSD quotient, Selmer parity defect, exact rational Gram-corner bound).
   - Peel layer by layer to certified algebraic bedrock (apply T1-T4 false-bedrock sieve; stop at provable bounds; zero metaphysics).
   - If Lean 4 (`lake` / `lean` in PATH or `$HOME/.elan/bin`) is practical for a self-contained algebraic lemma (e.g., quadratic-twist rank additivity, torsion-denominator scaling bound, or exact rational Gram-corner inequality), formalize and check with `leanchecker --fresh` (ONLY if clean and fast; never leave broken Lean files!).

4. **Strict R4 Verification & Clean Deliverables:**
   - Write:
     - `deliverable/verify_dujella_bsd.py` (primary verifier, exact `int`/`Fraction`/`math.isqrt` + independent high-precision `mpmath`/`decimal` cross-check where analytic heights/periods are needed, ZERO bare `assert`s — use explicit `if not cond: raise RuntimeError(...)`).
     - `deliverable/independent_crosscheck.py` (zero-shared-code second verifier checking exact curve points, torsion/twist invariants, Gram-corner inequalities, and negative/tampered controls!).
     - `deliverable/DUJELLA_BSD_STRESS_TEST.md` (full mathematical derivation, Why-Peel, exact tables, scaling walls, honest `VERIFIED` / `PARTIAL` / `OBSTRUCTION` verdict).
     - `deliverable/README.md` (clean external-ready summary: zero internal track/SOP/round IDs, zero `/home/` paths, zero em-dashes U+2014).
     - `deliverable/VERIFICATION_RECEIPT.json` (deterministic JSON output).
     - `deliverable/FINDINGS.md` (`<=30` lines: exact claims, verbatim numbers/equations, falsifiers, `file:line`, verdict).
     - `deliverable/SHA256SUMS` (covering every deliverable file; verify `sha256sum -c SHA256SUMS`).
   - Run 3-flag R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH Python scripts and verify byte-identical JSON receipts + 0 warnings + 100% tampered-control rejection.
   - Use CPU-only (`CUDA_VISIBLE_DEVICES=""`) and cap any multiprocessing at `<= 4` workers.
