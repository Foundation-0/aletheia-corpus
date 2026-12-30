# enuminous "Zoo" Audit Protocol — Specification Digest

Read-only GitHub inspection, 2026-12-29. No pushes, comments, or PRs made.

## 1. What the "Zoo" is
The **Monolithic Zoo** is enuminous's adversarial, provenance-aware claim-evaluation
architecture (EFMW program, M. C. Wright) — a **structured review rubric/taxonomy**,
not one monolithic CLI. Claims (prose, equations, Lean theorems, simulations) are
audited by named "animals", each targeting a distinct failure mode. Aggregation is
obligation-sensitive — never majority vote; one valid counterexample refutes a universal claim.

## 2. Defining repositories / URLs
- Framework monograph: `enuminous/papers` → `The-Monolithic-Zoo-Dissertation.md`
- 46-animal Lean 4 package (executable core): https://github.com/enuminous/Monolithic-Zoo-Lean4 (registry: `Registry.lean`, 46 names `decide`-proven)
- Target audit paper: `enuminous/papers` → `research/unity-001/OBSERVATORY_STATIONARY_SCALAR_PAIR_ZOO_AUDIT_2026-12-15.md`
- Full harness template: `enuminous/papers` → `research/physlib-maxwell-zoo-2026-11-16/` (AUDIT_PLAN.md, FULL_ROSTER.md, FINAL_CHECKS.json, FREEZE.json, SOURCE_PINS.json, Audit.lean)
- Smaller desk-audit example: `enuminous/papers` → `research/rotation-convergence-001/ZOO-AUDIT.md`; related: `enuminous/Monolithic-102-Zoo-Lean4`, `enuminous/Monolithic_102_EFMW` (portfolio audit `EFMW_Post156_Zoo_Audit` not public)

## 3. The 46 animals and key failure modes
Registry: TORTOISE, OWL, OCTOPUS, GECKO, HIVE, EAGLE, CRAB, SHEPHERD, PULSE, CAT, FOX,
SPIDER, RAVEN, DOLPHIN, ANT, MOTH, SHARK, PENGUIN, BAT, HEDGEHOG, CROCODILE, DRAGON,
TURTLE, MAGPIE, WOLF, ELEPHANT, CHAMELEON, JELLYFISH, BEAVER, MANTIS, BISON, WEASEL,
SALMON, ORCA, MOLE, LYNX, HORSE, TERMITE, PHOENIX, COBRA, WHALE, FALCON, RHINO, BONOBO,
AXOLOTL, BUTTERFLY. Extensions: CHIMERA, CIRCUS, MONSTER, WOODPECKER, NIGHTINGALE, PEGASUS
(HUMMINGBIRD unresolved — marked UNRESOLVED, never invented). Key specializations:
**TORTOISE** frozen scope · **SALMON** unresolved-claim preservation · **CROCODILE**
causal claims · **HEDGEHOG** generalization · **DRAGON** stability · **CAT** ablation ·
**CHAMELEON** nuisance · **OWL** prospective prediction · **WEASEL** claim discipline ·
**PHOENIX/AXOLOTL** recovery · **TURTLE** preserves open obligations · **CIRCUS**
circularity/provenance gate · **MONSTER** robustness/preregistration · **WOODPECKER**
exact-threshold arithmetic · **ELEPHANT** Git provenance · **CHIMERA** failure-mode tagging.

## 4. Claim record schema & verdicts (dissertation §3)
`C = (I, S, A, D, O, M, E, P, V)`: identifier, source, assumptions, domain, obligations,
model, evidence (incl. negative controls), provenance, status. Lattice: proposed →
formalized → conditionally proved → numerically tested → empirically supported →
independently replicated → contradicted. Verdicts: `PASS` · `FAIL` · `AMBER` ·
`INDETERMINATE` · `UNRESOLVED` · `NOT_APPLICABLE` (domain absent — not a pass).
Native Zoo module labels stay separate from audit verdicts.

## 5. Runnable harness (yes, one exists)
`enuminous/Monolithic-Zoo-Lean4` — pins Lean 4.19.0, no Mathlib:
```sh
python3 verify.py && lake build && lake build zoo46 regression \
  && lake exe zoo46 && lake exe regression \
  && lake env lean -DwarningAsError=true Audit.lean \
  && python3 scripts/test_axiom_audit.py
```
Reference runner: 90 comparisons, all passed (CI run 38482154688). `Audit.lean`
enforces axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`); rejection
controls test `sorryAx` and public/private axioms. Caveat (self-disclosed): 17
rank-aggregation modules use supplied feature columns; upstream extraction not ported.
The **physlib-maxwell-zoo-2026-11-16** directory is the full harness template:
pinned commits, local `lake env lean` re-elaboration (never hosted CI), axiom
quarantine controls, mutation suites, ELEPHANT lineage, CIRCUS ledger, per-animal
roster accounting.

## 6. Desk-audit pattern (no execution)
The unity-001 audit is a **desk review**: a 13-row per-animal review matrix, red-team
queue, evidence ledger, ordered next gates. Disposition: AMBER — advance to independent
mathematical review; physical status UNRESOLVED.

## 7. Best candidate: `Foundation-0/continuum#106`
**Kerr-Newman bounce-4 / equilibrium-resolution obstructions** is the cleanest,
highest-signal choice — the only candidate with **actual Lean 4 proofs**: 33
theorems, Lean 4.37.1, single `import Init` (Mathlib-free like the Zoo package),
zero `sorry`/`axiom`/`native_decide`, `lake build` passes, plus an exact-rational
Python verifier (162 trials, 519/519 mutation rejections), SHA256SUMS, and a
`ProofDependencies.tsv` axiom ledger (31 theorems use only the 3 allowed axioms).
This maps one-to-one onto the physlib-maxwell harness plus ELEPHANT/CIRCUS gates.

Candidates compared (all four issues verified to exist, all open):
- **continuum#106** equilibrium obstructions — Lean proofs: yes, 33 theorems → **best fit**; native Zoo domain, full harness applies
- math0#502 Grothendieck K_G(4..8) — no Lean, exact-rational Python only → numerical-certificate audit
- physics0#39 Hubbard Mott curve — no Lean, exact-rational Python only → same, plus CROCODILE/OWL physics questions
- kernels#93 complex-spinor scan — no Lean, GPU kernel + empirical gates → furthest from Zoo core (MONSTER/CIRCUS only)

Recommended shape for continuum#106: freeze commits, replay pinned `lake build`, print
transitive axioms against the allowlist, run mutations as harness controls, then work
the 46-animal roster with NOT_APPLICABLE where inapplicable.
