# RECEIPT NANO — audit of `1337isnot1337/bsd-further` (vibe/mistral-5-0-nano)

- **Clone:** `scratch/portals/bsd_further_1337/repo_nano`, HEAD `c6d510e4`; 14,083 `.lean` files, ~1.93M lines.
- **Toolchain:** Lean `v4.34.1`; **Mathlib REQUIRED** (pinned `d13f23b7`) — no local multi-GB cache; build off-host.
- **Branches:** `main`, `shared-costs`. **PRs:** #3 merged; **#4 DRAFT open** (`shared-costs`, 267 files, +1,925/−13,128 lines).
- **Open issues:** #1 `SmallPolynomial.mass` simplify (good first issue); #2 `Triple.tri` limit argument.
- **sorry scan (code):** exactly **1** — `ComparatorChallenges/BSD.lean:57`, the intentional comparator challenge. The real `weakBSD` in `OAI/NumberTheory/BSD/WeakBSD.lean` is **fully proved**.
- **`admit`/custom `axiom`/`native_decide`/top-level `unsafe`: 0.** 203 `partial def`, all meta/tactic code (RankCircuits XTrop/XL, Dusk Buy parsers) — soundness-neutral.
- **Axiom gate:** `checks/Proof.lean` + `checks/Density.lean` fail unless only `[propext, Classical.choice, Quot.sound]` are used.
- **Statement fidelity:** `WeakBSD` = meromorphic continuation agreeing on Re s > 3/2, `meromorphicOrderAt L 1 = Module.finrank ℤ E.Point` (= MW rank; torsion-safe). `a = 0` edge case split explicitly in `rank_lower`.
- **Caveat:** STATUS.md admits verification incomplete — several rewrites are static import-graph checks only; full replay pending.
- **Cross-check:** local Strong BSD (`lpi180`, Pure-Init, 54 thms) targets the `c_r` refinement weak BSD leaves open; local Sym² E (`lpi178`, 122 thms: `b_p = a_p²−p`, local factors) supplies ready-made test vectors for bsd-further's `AtlasEuler`/localPolynomial work.
- **Top-3 actionable:** (1) **Issue #1** `C15/SmallPolynomial.lean:32-60` `mass` — self-contained, Mathlib-only imports, greedy L²-stop replaces contradiction proof; best first PR. (2) **Issue #2** `TensorRate/Triangle.lean` `Triple.tri` — isolate Behrend-bound usage in the limit step. (3) **Review PR #4** `shared-costs` — biggest line reduction; require caller elaboration + axiom-gate replay before merging (still DRAFT).
- **Do NOT close:** the comparator `sorry` (full replay, not a quick win).
- **Full audit:** `NANO_AUDIT_MAP.md` (same directory).
