You are executing Wave 2B of LPI-144 (Mistral-5 Flash PRIMARY): Deep Human-Readable Mathematical Reverse-Engineering + Law-3 Adversarial Gap-Hunt + SOP-27 Why-Peel + U-1..U-5 Neighbor Excavation of `lsernau/abc-lean`'s core proof engine in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/New/` and `src/Lib/Circuit/Shellsort.lean`.

CRITICAL CONSTRAINTS:
- READ-ONLY against `repo/` (a parallel `lake build` is running in `repo/.lake/` — NEVER write to `repo/` or invoke `lake`/`lean`!).
- Strictly follow Laws 2, 3, 4, 5 & SOP-27 (exact file:line citations, verbatim Lean definitions/theorems, zero hand-waving, zero vocabulary smuggling).

Your mission:
1. **Dissect the Heart of the Engine (`Seed → Geodesic → Gaussian → Adelic → ModP → Lift → FractionHeight → CastelnuovoSeveri → WittVanishing → Vojta.Abc`):**
   - Inspect the top-level / `Main.lean` / key theorem files in each stage of `src/New/` AND `src/Lib/Circuit/Shellsort.lean`.
   - Answer with crystal-clear mathematical precision (verbatim formulas & exact Lean signatures):
     * **Q1 (The Shocking Engine):** HOW EXACTLY does `Seed` use planar tensor networks + Pratt's Shellsort (`Lib.Circuit.Shellsort`) + a diagonal argument? What exact object does `Seed` construct (is it a filtration/Hilbert/Banach/abelian/combinatorial space, or a finite-dimensional auxiliary function/section space)?
     * **Q2 (The Multiplicity Bypass):** How does `ModP → Lift → FractionHeight → CastelnuovoSeveri` prove a **Castelnuovo–Severi inequality for primes** and force `Theorems.riemannHypothesis` (`New.Zeta.RiemannHypothesis.Main`)? How does this relate to `remark.pdf`'s "$\sqrt{X}$ chain of theta lifts mimicking Stepanov multiplicity"?
     * **Q3 (Witt Vanishing → ABC):** How does `WittVanishing` (including `JetDuality`) lift Liouville's inequality mod $p$ to prove `Abc.le_exp_mul_radical_rpow` with $K = \exp(2^{2^{12n+89}})$? WHERE does each exponent layer in `12n + 89` (`2^(2^(12n+89))`) come from?
     * **Q4 (Adversarial Law-3 Check — Is there ANY subtle hidden bug, vacuity, or suspicious step?):** Check the exact interface between `New.Zeta.RiemannHypothesis.Main` → `Theorems.Bridge.CyclotomicZeta` → `Theorems.Riemann` AND `New.Vojta.Abc.Rational` → `Theorems.Abc`. Since the Lean kernel checks the proof, a bug can ONLY hide in the statement/definition — verify that EVERY intermediate definition used in `Abc.lean` and `Riemann.lean` resolves to standard Mathlib definitions with ZERO subtle typeclass/coercion/totalization trap!
2. **SOP-27 Recursive "Why?" Peeling (4+ Concrete Layers to Bedrock) & Future-Back Inversion:**
   - Peel why the proof needs (a) `Seed`/circuit diagonalization, (b) double-exponential `exp(2^(2^(12n+89)))`, (c) Witt coordinates / jet duality, and (d) `BDivisor`/Arakelov height. Stop at concrete buildable bedrock (zero metaphysics).
   - **Future-Back Inversion:** Standing in a world where this engine is standard, what **3 concrete bottlenecks** in the proof are immediately obvious targets for dramatic simplification or sharpening (e.g., cutting `exp(2^(2^(12n+89)))` to single-exponential or Baker-type, or extracting a tiny standalone 500-line `WittVanishing` lemma)?
3. **U-1..U-5 Neighbor Excavation & Exact-Operator Cross-Pollination (`Law 5 Stage A -> B`):**
   - Strip all labels to bare mathematical operators and check genuine exact-operator transfers (ZERO smuggling!) to:
     * `Foundation-0/math0` (`WeierstrassPadic` $p^2$ congruence, Morita $\Gamma_p$, Faulhaber Newton wall, open Erdős problems)
     * `Foundation-0/incentre-lattices` / `continuum` (GeometryOfNumbers `ReducedBasis`, Hermitian/Arakelov positivity)
     * `Moissanite-Labs` (planar tensor network / circuit diagonalization / spectral bounds!)
     * `LPI-145` Google Cogentic (`Cohen-Lenstra 5-torsion`, proven `L_N[1/3]` factoring, `Erdős-Hajnal`)
   - Rank the **Top 5 Concrete Frontier Strikes for GPT-6.3-Astra (`xhigh`/`ultra`)** with exact file targets and falsifiable kill-gates!

Deliverables:
- Full deep mathematical dissection: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ENGINE_DISSECTION_AND_SOP27.md`
- Compact executive summary (`<=38` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ENGINE_FINDINGS.md` with verbatim key mathematical mechanisms (`Seed`/Shellsort, `CastelnuovoSeveri`, `WittVanishing`, `12n+89` origin), Law-3 statement/coercion audit verdict, SOP-27 peel summary, and Top 5 Astra-6.3 frontier strikes.
