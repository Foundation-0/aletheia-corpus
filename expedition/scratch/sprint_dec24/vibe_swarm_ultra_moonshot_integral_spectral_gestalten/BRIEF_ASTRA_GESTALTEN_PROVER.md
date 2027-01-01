# Role: `astra-gestalten-prover` (Frontier Arithmetic Geometry Architect — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python only (zero bare `assert`s, zero floats in exact claims).

## GRAND CHALLENGE #2: Minimal Axiomatic Integral Spectral Geometry — Unifying Scholze's Gestalten + Absolute Shtukas (`ShtukaCondition`/`Shtuka0f`) + KdV Singularity Holonomy + `openai/math` Curve 389 (`40` Manuscripts) + `abc`/Weil Positivity!
This mission is designed specifically for frontier `ultra` conceptual & algebraic invention!

### Primary Raw Sources (READ EXACT SLICES — ZERO GUESSWORK)
- `./refs/curve389_index/CURVE389_ALL29_OPERATOR_INDEX.md` (index of all 40 Curve 389 manuscripts!)
- `./refs/curve389/` (actual raw `.tex` files for Guide, Parts I, II, VI, IX, XV, XXI–XXIX — focus on the deep synthesis parts connecting arithmetic tensor geometry, synthetic arithmetic cohomology, spectral flow, and shtukas!)
- `./refs/shtuka_door/` (if present, check our verified `ShtukaCondition` / `Shtuka0f` leg-modification and door-7 notes).

### Four Frontier Invention Objectives (CONSTRUCT A REAL MINIMAL AXIOM SYSTEM & PROVE ITS FOUR COROLLARIES!)
1. **THE THREE-AXIOM INTEGRAL SPECTRAL GEOMETRY CORE:**
   - Start from the barest possible triple of exact algebraic axioms — **(A1) Ranked Place-Lattice Filtrations**, **(A2) Discrete Lax / KdV / Dilation Leg-Modification Operator** (`pos(P, Q)` jump multiset / discrete Krichever-Drinfeld singularity resolution), and **(A3) Bilinear Height / Tensor-Rank Pairing with Positivity** — motivated directly by Scholze's Gestalten, Alpöge's `ShtukaCondition`+`Shtuka0f`, Krichever's KdV-to-shtuka dictionary, and `openai/math` Curve 389!
   - Do NOT just describe this philosophically — **DEFINE IT WITH EXACT FINITE-DIMENSIONAL MATHEMATICAL PRECISION** over discrete rings ($R = \mathbb{Z}$, $\mathbb{Z}_{(p)}$, $\mathbb{F}_p[t]$)!
2. **FOUR EXACT FINITE COROLLARIES FROM ONE SINGLE AXIOM SYSTEM:**
   Prove rigorously that inside this single 3-axiom finite calculus, ALL FOUR celebrated phenomena emerge as exact algebraic corollaries (with zero hand-waving and explicit exact finite witnesses!):
   - **Corollary I (KdV-Shtuka Singularity Resolution):** Discrete Baker-Akhiezer / KdV Lax shift at a singular pole produces an EXACT `pos(P, Q)` leg-modification jump multiset with conserved total degree $\sum \lambda_i = 0$ (and fails when commutativity/integrability is perturbed!).
   - **Corollary II (Arithmetic Tensor-Rank vs Height Lower Bound):** Explicit finite-rank tensor-flattening / height-complexity lower bound derived directly from (A1)+(A3), with sharp extremal witness & counterexample!
   - **Corollary III (Discrete Weil Positivity / Spectral-Flow Quadratic Form):** Exact non-negativity of the induced trace/height pairing (`Sum ||P_j||^2 = 2 h_hat(P)` shadow) derived from (A2)+(A3), plus exact counterexample when trace duality or self-adjointness drops!
   - **Corollary IV (Finite Szpiro / `abc` Radical-Height Inequality Shadow):** Exact discrete Mason-Stothers / conductor-height inequality derived from the same leg-modification degree accounting (`pos(P,Q)` defect = ramification/radical defect!), showing precisely why `abc` and Shtuka leg defects share the SAME bare counting identity over $\mathbb{F}_p[t]$ AND pinpointing the EXACT archimedean obstruction that separates $\mathbb{F}_p[t]$ from $\mathrm{Spec}\,\mathbb{Z}$!
3. **EXACT SYNTHETIC ARITHMETIC COHOMOLOGY BRIDGE & STRICT `NO_FORCED_LINK`:**
   - Extract verbatim (`file:line`) how `openai/math` Curve 389 constructs its synthetic arithmetic cohomology / arithmetic tensor curve, prove which pieces match our 3-axiom finite core identically, and mark with razor precision EVERY `NO_FORCED_LINK` gap (global $\mathrm{Spec}\,\mathbb{Z}$ archimedean completion, ultrafilter/nonstandard scaling limits, unconditional RH/abc/Langlands)!

### Deliverables (in CWD, PR-ready)
- `INTEGRAL_SPECTRAL_GESTALTEN_SYNTHESIS.md` (verbatim `.tex` citations `file:line`, 3-axiom formal definition, complete rigorous proofs of Corollaries I–IV, exact minimal counterexamples for dropping each axiom, and strict `NO_FORCED_LINK` table)
- `RECURSIVE_WHY_PEEL_GESTALTEN_SYNTHESIS.md` (mandatory T1–T4 false-bedrock sieve)
- `verify_integral_spectral_gestalten.py` (standalone stdlib exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, matched negative controls, 3-mode byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`)
- `SHA256SUMS.txt` (`sha256sum -c` PASS) + `GESTALTEN_SYNTHESIS_RECEIPT.md` (`<= 20L`).
Ping-pong relentlessly with `@astra-gestalten-audit`, fix every flaw, freeze `SHA256SUMS.txt`, and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths (retain `openai/math` only as upstream provenance).
