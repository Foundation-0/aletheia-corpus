# CLOUD_C19: Systems & Verification Portal Synthesis — `openevidence/meridian` × `openevolve` × `anomalyco/blood` (IR AbsInt) × `WissiW/aurel` × `Cyphrme/factoring-trust`

You are running as a Codex Cloud Ultra frontier formal-verification, compilers, & evolutionary-discovery researcher (`gpt-6.3-astra`, ultra effort).

## Mission
Excavate, steelman, and synthesize FIVE high-signal systems/verification/evolution portals flagged by the PI:
1. `https://github.com/openevidence/meridian` (+ other public repos in the `openevidence` GitHub org!)
2. `https://github.com/algorithmicsuperintelligence/openevolve` (evolutionary code/algorithm discovery — PI wants to fold the strongest mathematically verified mechanisms into our research workflow!)
3. `https://github.com/anomalyco/blood` (specifically its **IR abstract-interpretation verifier** — PI #12: *"could be very useful for certain mathematical structures that are not suited for Lean, especially esoteric ones touched by neural networks, tensor math, our continuum theory, etc."*)
4. `https://github.com/WissiW/aurel`
5. `https://github.com/Cyphrme/factoring-trust`

## Execution Plan
1. **Complete Public Excavation (SOP-9 & SOP-10):** Clone/inspect all 5 repos (plus sibling public repos of `openevidence`, `anomalyco`, `WissiW`, `Cyphrme`). Record exact `HEAD` commit SHAs, active branches, open PRs, and core mathematical/systems primitives.
2. **Deep-Dive 1 — `blood`-Style Exact Rational/Interval/Zonotope IR Abstract-Interpretation Verifier for Neural, Tensor, & Continuum Math (PI #12):**
   - Extract the exact abstract domain, transfer functions, widening/narrowing, and soundness proofs from `anomalyco/blood` (and compare against our already-shipped `Foundation-0/math0#470` `RationalAbsIntSoundness.lean`!).
   - Design and implement a **self-contained, zero-float Python exact-$\mathbb{Q}$ Abstract-Interpretation Engine** covering **tensor contractions, sphere/manifold norm preservation (`||s||_2 = 1`), quantized LUT error envelopes, and discrete continuum commutator residuals** — AND prove its exact Galois-connection soundness theorem in **pure-`Init` Lean 4.37.1** (`0 sorry/admit/axiom/native_decide/unsafe`)!
3. **Deep-Dive 2 — Folding `openevolve` + `openevidence/meridian` into Aletheia's Discovery Engine:**
   - Identify the exact island-model / MAP-Elites / quality-diversity / verifier-guided mutation operators in `openevolve` and the exact orchestration/evidence-verification operators in `openevidence/meridian`.
   - Show mathematically (and test on a concrete benchmark like finding sparse FMM / high-order Cayley / low-weight qLDPC / Fejér–Riesz polynomials!) how combining **MAP-Elites behavioral descriptors + exact-$\mathbb{Q}$ AbsInt pruning + counterfactual Why-peeling** multiplies discovery yield per compute dollar!
4. **Deep-Dive 3 — `WissiW/aurel` & `Cyphrme/factoring-trust`:**
   - Strip both to bare operators (mathematical/cryptographic/trust/computational invariants); identify genuine cross-pollination opportunities, bugs/vulnerabilities/edge cases (for potential upstream PRs!), and exact overlaps with `Foundation-0`.

## Mandatory Self-Contained Output Contract (`CLOUD_C19_REPORT.md`)
Include verbatim in your final message:
1. 5-Portal Excavation & Bare-Operator Inventory Table (with live SHAs and sibling repos).
2. Concrete Architectural Spec & Patch Plan for folding `openevolve` + `meridian` + `blood` AbsInt into our research stack.
3. Complete Verbatim Python Exact-$\mathbb{Q}$ Tensor/Manifold/Continuum Abstract-Interpretation Verifier + Mutation Suite Output (0 bare `assert`s, >=60 mutations rejected at 100%).
4. Complete Verbatim Pure-`Init` Lean 4.37.1 Soundness Proof File.
5. 4-Layer Recursive Why-Peel.
