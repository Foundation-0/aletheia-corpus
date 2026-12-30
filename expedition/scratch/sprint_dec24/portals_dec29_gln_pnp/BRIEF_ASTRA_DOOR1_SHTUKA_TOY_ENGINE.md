# Codex Astra Frontier Strike — Door 1: Standalone Exact-Q Toy Engine & Minimal Lean 4 Blueprint for `World L` + `ShtukaTheory` Modifications at Legs

**Objective:** Don't wait passively on 18.2M lines of Lean — **extract, reverse-engineer, and independently verify on finite models** the core mathematical engine inside `constantterm/gln` (`World L` disjoint-support tensoring + `Maass.Legs` + `ShtukaTheory` modifications at legs + `Cube.hasVolumes` 2-stage extreme-point submodular→modular saturation + `CatZeroCone` / `WeilBound` positivity)!

**Strict Scientific Discipline (Laws 2, 3, 4, 5):**
- Work strictly in CPU exact arithmetic (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `fractions.Fraction`, `int`, exact linear algebra — zero floating-point fudging!).
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door1_shtuka_engine/` (create it).
- Do NOT clone the 18.2M-line `constantterm/gln` repo onto disk (`/home` has only ~24 GB free!). Read local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_challenge.lean` (`Maass.Legs` L13673–14150, `ShtukaTheory` L27598–28350, `Cube.hasVolumes`, `World`, `Theta`, `WeilBound`) and `NEON_ROUND1B_GLN_WHYPEEL_REPORT.md` / `OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md`, plus targeted `gh api` / raw GitHub fetches of individual small `.lean` files from `constantterm/gln` if needed!
- Do NOT run `lake build` while GPU is busy (check `nvidia-smi` first; pure Python exact-Q R4 3/3 verification runs cleanly on CPU right now, and write a clean, self-contained `.lean` blueprint ready for our next idle-GPU Lean window!).

## Required Deliverables
1. **Exact Mathematical Extraction (`World L` + `Maass.Legs` + `ShtukaTheory` + `Cube.hasVolumes`):**
   - Extract the verbatim axioms/fields of `World L`, `Maass.Legs`, `ShtukaTheory.Fibre`, leg modifications, and `Cube.hasVolumes` (2-stage extreme-point submodular→modular saturation $\delta(Z) + \delta(Z^c) = \delta(\mathrm{univ})$) from `raw/mit_gln_challenge.lean`.
   - Identify the **minimal finite-dimensional / finite-site combinatorial model** that realizes every axiom without ultraproducts!
2. **Executable Exact-$\mathbb{Q}$ Oracle (`verify_shtuka_legs_toy_engine.py`, R4 3/3):**
   - Build a clean, zero-bare-`assert`, exact-`Fraction` Python verification suite testing:
     - **(a) Disjoint-Support Monoidal Tensoring (`On S`, `On S^c`):** Verify exact algebraic laws on a finite sited modular category/lattice (where commutative ring tensor fails, yet disjoint-support monoidal tensor succeeds!).
     - **(b) Extreme-Point Submodular→Modular Saturation (`Cube.hasVolumes`):** Implement the exact 2-stage extreme-point saturation on finite submodular functions (on $2^{[n]}$ for $n=3,4,5$) and prove/test exact modularization $\delta(Z)+\delta(Z^c)=\delta(\mathrm{univ})$ + exact sharp counterexamples where dropping submodularity or monotonicity breaks saturation!
     - **(c) Modifications at Legs (`ShtukaTheory` / `Maass.Legs`) & Weil/Castelnuovo Positivity:** Construct finite cover graphs / finite function-field $\mathbb{F}_q$ covers with modifications at finite leg sets $L = \{x_1, \dots, x_r\}$, compute the exact Frobenius-graph intersection pairing / `slack f C z >= 0` (`WeilBound` analogue) in exact `Fraction` arithmetic, AND construct **planted-fault counterexamples** (violating leg-modification balance, degree conservation, or Frobenius-twist compatibility) that strictly FAIL positivity (`slack < 0`) — proving non-vacuity!
     - **(d) Moving-Leg Obstruction Kill Test (Cross-Weave with `jihaoliu 2612.0205` §10–12):** Test a finite toy model of moving a Hecke modification leg to a general point $x_0$ and checking whether the obstruction class vanishes across regular vs irregular loci!
   - Run R4 3/3 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify bit-for-bit identical output + SHA-256!
3. **Minimal Self-Contained Lean 4 Blueprint (`ShtukaLegsToy.lean`):**
   - Write a clean, idiomatic, zero-`sorry` Lean 4.24/Mathlib-compatible formalization (or pure `Init` if zero-dependency!) capturing the finite algebraic core of:
     - Disjoint-support sited modular structure (`WorldToy`),
     - Leg-modification operator & balance invariant (`LegMod`),
     - Finite extreme-point modular saturation lemma (`submodular_extreme_modular_step`),
     - Non-vacuity concrete witness + planted-fault counterexample!
   - (Do NOT run `lake build` unless GPU is idle and memory > 12 GiB; if you check syntax via existing Lean/Python parser, record exact status honestly as `uncompiled_source` or `verified_lean`!)
4. **Honest Report (`DOOR1_SHTUKA_TOY_ENGINE_REPORT.md`):**
   - Exact verbatim formulas & `Challenge.lean` line numbers,
   - Full exact-$\mathbb{Q}$ oracle results + planted-fault counterexamples + R4 3/3 parity hashes,
   - What breaks when you drop ultraproducts (exact finite vs continuous-rank obstruction — Law 5!),
   - Next standalone theorem targets we can push to `Foundation-0/math0` PRs immediately!
   - End with `# VERDICT: DOOR1_SHTUKA_TOY_ENGINE_VERIFIED` (or `# VERDICT: DOOR1_PARTIAL_WITH_OBSTRUCTION`).
