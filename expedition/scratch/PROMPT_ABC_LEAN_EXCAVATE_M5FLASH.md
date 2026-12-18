# Task: Deep Mathematical, Lean 4 Axiom/Vacuity Audit & Turn-0 Interposition of `lsernau/abc-lean` (`LPI-144`)

**STRICT `H4` COMPLIANCE:** Zero Claude. Use `vibe/mistral-5-0-flash` rigor: **Law 2 (Steelman before falsifying), Law 3 (Adversarial Multi-Basis Verification), Law 4 (Honest N0/N1/N2 & exact scope/axiom accounting), Law 5 (Stage A -> B exact-operator cross-pollination, zero vocabulary smuggling)!**

## Step 1: Clone & Full Codebase Inventory
Clone `https://github.com/lsernau/abc-lean` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (also fetch all remote branches `git fetch --all` and check non-default branches!).
- List EVERY `.lean` file with line count, `theorem`/`lemma`/`def`/`structure`/`axiom`/`sorry`/`admit`/`opaque`/`native_decide`/`implemented_by`/`unsafe` counts!
- Read `README.md`, `lakefile.lean`/`lakefile.toml`, `lean-toolchain`, and ALL key `.lean` files (especially main theorem files, definitions, and any axiom/blueprint/paper files!).

## Step 2: Adversarial Law-3 & Law-4 Mathematical Audit (CRITICAL!)
Answer with **100% verbatim Lean code precision**:
1. **What EXACT theorem(s) are stated and proved?** Quote the EXACT verbatim Lean 4 statement(s) of the headline theorem(s) (with file:line!).
2. **What EXACT axioms / `sorry`s / hypotheses are used?**
   - Check EVERY `axiom`, `sorry`, `admit`, `sorryAx`, `opaque`, `partial`, `unsafe`, `implemented_by`, `native_decide` across the ENTIRE repo!
   - Check EVERY custom definition (`rad`, `radical`, `abc`, `height`, `quality`, `EllipticCurve`, `Frey`, `Szpiro`, `IUT`, etc.) for subtle mathematical mismatches, missing hypotheses, or vacuity traps (e.g., does `rad 0` or `Coprime` or `Real.rpow` or existential quantifier `∃ C` behave as in standard mathematics? Is the constant `C(ε)` dependent on the right parameters? Is it unconditional, conditional on a conjecture/IUT/Mochizuki/Vojta/Szpiro, or a specific case/weakened version/effective bound/function-field/polynomial Mason-Stothers?).
3. **What is the ACTUAL mathematical proof strategy / engine inside the repo?**
   - Strip labels (`Stage A -> B`): what core operators, inequalities, analytic/algebraic/arithmetic-geometric mechanisms, heights, $p$-adic valuations, Baker/linear forms in logs, modular forms, elliptic curves, sieve/combinatorics, or Lean 4 formalization techniques drive the proof?
4. **Can we build / verify locally right now?**
   - Check `lean-toolchain` vs installed `elan` toolchains (`elan toolchain list`), and check whether `lakefile` has Mathlib prebuilt cache (`lake exe cache get`) — DO NOT download multi-GB cache blindly if toolchain is missing; report exact buildability status and exact `lean-toolchain` + Mathlib rev so Wave 2 can run `lake build` + `leanchecker --fresh` cleanly!

## Step 3: Turn-0 Domain-Stripped Interposition (`SOP-19`) & Concrete Unlock Discovery
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "lsernau/abc-lean" --text "<stripped operator description>" --json` and save output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/sop19_interpose.json`.
2. Explicitly check exact-operator convergences (Law 5 — typed maps/obstructions ONLY, zero word-matching!) with our active work:
   - `Foundation-0/math0` (Fuss-Catalan / Weierstrass $p^2$ supercongruences, Morita $\Gamma_p$, binomial supercongruences mod $p^{3r}$, Erdős problems tracker — e.g., Erdős–Woods, Erdős–Selfridge, Pillai, powerful/squarefree/radical problems, `teorth/optimizationproblems`!),
   - `Foundation-0/incentre-lattices` / `point-charges` / `fractals` / `bayt-al-hikma`,
   - `google-deepmind/formal-conjectures` & `facebookresearch/atlas-lean` & `1337isnot1337/solved-conjectures`!
3. Identify the **TOP 5 CONCRETE FRONTIER UNLOCKS** (ranked by `EV/cost`, falsifiable, buildable — e.g., closing `sorry`s, eliminating/weakening axioms, sharpening explicit constants, deriving new Lean-verified corollaries for open Erdős / Diophantine / `formal-conjectures` / `math0` problems, or upstream PRs to `lsernau/abc-lean`!).

## Required Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/REPORT_FULL_EXCAVATION.md` (comprehensive audit, verbatim statements, file-by-file breakdown, proof architecture, RAG interposition, top 5 ranked unlock strikes).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/FINDINGS.md` (**STRICTLY `<= 38` lines**, crisp executive summary: exact claim vs reality, exact axiom/sorry/vacuity verdict, exact proof mechanism, exact build status, and top 5 ranked frontier unlocks for Mistral-5 + Astra-6.3!).
