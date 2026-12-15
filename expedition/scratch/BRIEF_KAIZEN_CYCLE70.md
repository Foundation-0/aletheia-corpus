# Kaizen Cycle 70 Brief — `LPI-95` Neighbor Excavation SOP Codification & Milestone Sync

## 1. Record `LPI-95` (SOP-12 Zero-Drop)
Record PI directive `LPI-95` (`2026-12-15T14:14Z`) in `cartography/PI_IDEAS_LEDGER.md` and append to `cartography/PI_INBOX.jsonl`:
- (a) Trigger Breakthrough Cascade (`SOP-29` `B3`) on `task-54068` (`U-E6-P11`: exact $p^2$ Legendre-carry wall breakdown at `p=5, K=23, d=25 -> order 19, 292 vs 293` + `p=11, 13` $K=p-1$ universality + genus-1 CM $s \in \{3,4,6\}$ $K=p-1$ universality), with full `SOP-27` layer peel, 5-lens nearby hidden discovery sweep, Pure-`Init` Lean 4 formalization, and direct `V0` capture to `Foundation-0/math0` (dispatched to subagent `EXP-B3-TASK54068-P2-WALL-PEEL-1`).
- (b) Permanently codify **Nearby Hidden Discovery Excavation (`U-1..U-5`)** into Aletheia SOPs (PI noted hunting nearby hidden discoveries was the single most fruitful part of the `LPI-93` process!).

## 2. Codify `NEIGHBOR_EXCAVATION_PROTOCOL.md` (Aletheia SOP Upgrade)
Create `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/NEIGHBOR_EXCAVATION_PROTOCOL.md`:
- Formalize the **5-Lens Nearby Hidden Discovery Sweep (`U-1..U-5`)** as a standard `B2+` breakthrough step (`SOP-22`/`SOP-27`/`SOP-29`) after any proved theorem, sharp wall, or unexpected discrepancy:
  1. **`U-1` Resonance-Threshold Probe Stencil:** Never stop in the characteristic-$0$ mirage (small fixed $K$). Always sweep relative to the natural arithmetic/spectral period (e.g. $K \in \{p-2, p-1, p, p+2, 2p-1, p^2-2, p^2-1, p^k\}$ or spectral resonant multiples).
  2. **`U-2` Log / Dual-Transform Microscope:** On every `-1` valuation drop or cliff, compare $\mathrm{NP}(\log T)$ vs $\mathrm{NP}(T)$ (or primal vs Legendre–Fenchel/tropical dual) to separate primitive poles from exponential echoes.
  3. **`U-3` Eigen-Mode / Factored-Basis Dissection:** Decompose operators into eigen-modes (e.g. Teichmüller/Kummer modes) before declaring global bounds broken — test whether a single orphaned mode ($m=1$) is the sole culprit and construct its exact cure (`Cure 1b`/`Cure 2`, Wieferich dissolution).
  4. **`U-4` Blemishes-as-Portals (`Law 1 × SOP-25`):** Treat every isolated `-1` miss (`11 vs 12`), accidental `+1` boost (`p=11, d=9`), or lone remark (`p=23`) as a mandatory portal into a deeper structural theorem rather than an exception to patch around.
  5. **`U-5` Twin-Axis Antipode Screening + Strict `Law 5` Audit:** Pair every downward pole/obstruction wall with its upward zero/irregular-prime mirror image (`p=5 -> 11` vs `p=37 -> 13`), verify in exact arithmetic (`3× -I`, `0` floats, `0` bare asserts), and classify cross-track hits strictly into `EXACT_ISOMORPHISM`, `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`, or `REJECTED_VOCAB_SMUGGLING`.
- Also update `references/BREAKTHROUGH_CASCADE_PROTOCOL.md` (`B2`/`B3` checklist) and `QUICK_REFERENCE.md` to reference `references/NEIGHBOR_EXCAVATION_PROTOCOL.md`.
- Add a tight 1-line pointer in `AGENTS.md` (under `SOP-29`) and `SKILL.md` — **CRITICAL:** `AGENTS.md` currently has `66 B` headroom (`23,934 B / 24,000 B`) and `SKILL.md` has `100 B` headroom (`23,900 B / 24,000 B`). Trim ~120 B of non-load-bearing prose elsewhere in `AGENTS.md` and `SKILL.md` (preserving ALL 29 SOPs and ALL hard rules verbatim!) so BOTH stay strictly `< 23,950 B`.

## 3. Sync Recent Milestones & Crystals (WIP <= 25)
Update `cartography/EXPERIMENTATION_QUEUE.md` (keep `<=25` open WIP — close completed rows!), `verification/AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, and `cartography/crystals/{kaizen-core,coordinator_crystal}.md`:
- AlphaXiv Paper #3 v1.1 LIVE: `https://www.alphaxiv.org/abs/2612.all-r-fuss-catalan-quasimodular-weierstrass-p2`
- `LPI-93` Faulhaber wall `SOP-27` peel & `N1..N6` (`FAULHABER_WALL_WHY_PEEL_AND_NEIGHBORS.md`, `probe_faulhaber_wall_neighbors.py` `3× -I PASS`)
- `U-E6-P11` (`task-54068`, `229` exact jobs, `p=11/13`, `p=5 K=23 p^2` wall, genus-1 CM)
- `TropicalValuationCone.lean` (`104` thms `[]` axioms, `leanchecker --fresh RC=0`) & `KarpBellmanFordDual.lean` (`21` thms `[]` axioms, `leanchecker --fresh RC=0`)
- Live PRs: `Foundation-0/math0#115`, `Foundation-0/continuum#68` (`21` Pure-Init Lean `v4.36.0` thms `[]` axioms, `leanchecker --fresh RC=0`), `1337isnot1337/alpoge-lean-deobfuscated#{176,187,194}`
- Keep `kaizen-core.md < 28 KiB` and `coordinator_crystal.md` concise with 100% verbatim formulae.

## 4. Verification Gates (ALL MANDATORY)
- `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (`RC=0`)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (`HEALTHY`, `0` alerts, `0` warns)
- `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (`RC=0`)
- `aletheia audit-check --safety-scan` on modified plugin/reference files (`PASS`)
- Confirm `wc -c AGENTS.md SKILL.md` both strictly `< 24000`.
- Post `<=8L` `[done]` summary on the swarm board and park on `swarm_wait`.
