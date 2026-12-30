# Mission: SOP-29 B3 Breakthrough Cascade for `Foundation-0/math0#498` + `#499` (Clifford+T Arithmetic Frontier + Pure-Init Lean 4.37.1) & Palomar Spec Sheet for `math0#496` (Unblocking `formal-conjectures#11887`)

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Do NOT push to GitHub or publish to Palomar/AlphaXiv — produce clean, publication-ready, `apros 0/0`-verified artifacts on disk and update `cartography/UPSTREAM_PR_QUEUE.md`.

## Mandatory External Writing Gate (`apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- Every external-facing prose deliverable (`PALOMAR_SPEC_SHEET.md`, `ALPHAXIV_DRAFT.md`, `PALOMAR_OQP6_SPEC_SHEET.md`) MUST pass:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` failures and `0` warnings!
- ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `B3`, `Door *`), ZERO em dashes (`—` or `–` as prose dashes), ZERO `@`-mentions, ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!

## Part 1 — B3 Breakthrough Cascade for `Foundation-0/math0#498` & `#499` (Clifford+T Arithmetic + Lean 4.37.1)
Read targeted slices of the verified receipts (NEVER invent numbers!):
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra05_quantum_tcount_frontier/MATH0_ASTRA05_PR_RECEIPT.md` (`Foundation-0/math0#498`, commit `62cd1a3ae10004af5fb1dab90e8a8c47a6707f7e`, 141 files, 639 verified schedules across 19 benchmarks, 73 Pareto QASM circuits: `qcla_adder_10` 36w `79/20/208`, `qcla_com_7` 24w `67/16/120`, `adder_8` 24w `79/27/146`, `gf2^8_mult` `99/5/712` `-24 T`, `gf2^10_mult` `139/5/1157` `-18 T`; honest `FRONTIER_OPEN` on `mod_red_21` and `gf2^5_mult`; `102/102` mutations rejected, `3x R4` byte-identical `069d484e...`).
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean/MATH0_CLIFFORD_T_LEAN_PR_RECEIPT.md` and `OPUS13_CLIFFORD_T_LEAN_REPORT.md` (`Foundation-0/math0#499`, commit `e15f901b4b0854b6278a8710b258288081872fee`, 49 files: pure-`Init` Lean 4.37.1 proofs of all 5 literal gate-list unitary amplitude equivalences including global phase via discrete-derivative mod-8 phase-polynomial certification `check8_sound` + `Matrix.lean`, clean `lake build CliffordT` `39.85s` / 73 jobs / 0 warnings, `lake env leanchecker --fresh CliffordT` `129.63s` RC=0 on staging and fresh clone, `13/13` standard axioms only, `24/24` Lean negative controls rejected, `27/27` regenerated files identical).

Create `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean/b3_cascade/` containing:
1. **`FORENSIC_TIMELINE.md`**: Complete verified audit trail linking `math0#454` -> `math0#498` -> `math0#499`, exact commit SHAs, file SHAs, build/checker timings, mutation counts, and honest scope disclosures (`FRONTIER_OPEN` on `mod_red_21` / `gf2^5_mult`; fixed literal gate lists, not optimality proofs).
2. **`PALOMAR_SPEC_SHEET.md`**: Ready-to-submit Palomar specification sheet (`apros 0/0`).
3. **`ALPHAXIV_DRAFT.md`**: Publication-ready short paper / AlphaXiv manuscript draft in Raz's voice (`apros 0/0`) highlighting BOTH the 19-benchmark fixed-width Clifford+T Pareto frontier AND the discrete-derivative phase-polynomial Lean 4.37.1 verification engine (`39.85s` build / `129.63s` fresh kernel check on a 36-qubit 307-gate unitary with zero Mathlib).
4. **`NEIGHBOR_EXCAVATION_U1_U5.md`**: 5-Lens (`U-1..U-5`) Neighbor Excavation map (extending discrete-derivative mod-8 certification to `gf2^6..10_mult`, `adder_8`, `ham15`, `qcla_mod_7`; closing `mod_red_21` and `gf2^5_mult`; porting to Reed-Muller / T-count lower bounds & fault-tolerant magic-state factory layouts; 3 falsifiable depth-2 proposals with sharp kill gates).
5. **`SHA256SUMS`**: Verified via `sha256sum -c SHA256SUMS`.

## Part 2 — Palomar Spec Sheet for `Foundation-0/math0#496` (OQP Problem #6) & `UPSTREAM_PR_QUEUE.md` Update
Read targeted slices of:
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/MATH0_OQP6_PR_RECEIPT.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/BLINDED_UPSTREAM_PREFLIGHT_AUDIT.md`
1. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/PALOMAR_OQP6_SPEC_SHEET.md` (`apros 0/0` PASS!) specifically structured to support a Palomar registry submission referencing `Foundation-0/math0#496` (`432feb98de737ce7744cfa7e1dce9b2c63489000`) and the Lean 4.36.0 Mathlib bridge to `google-deepmind/formal-conjectures/FormalConjectures/OpenQuantumProblems/6.lean` (attributing Klappenecker–Rötteler 2003/2005 honestly as `N0` math / `N1` independent formalization).
2. Update `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with a clean entry for `google-deepmind/formal-conjectures#11887` (`6.lean`) recording status `READY_PENDING_GOOGLE_CLA_AND_PALOMAR_ID`, referencing `BLINDED_UPSTREAM_PREFLIGHT_AUDIT.md` and `PALOMAR_OQP6_SPEC_SHEET.md`.

## Part 3 — Verification & Receipt
- Run `verify_apros_gate.py --dupes --strict` (`0/0` REQUIRED!) on `PALOMAR_SPEC_SHEET.md`, `ALPHAXIV_DRAFT.md`, and `PALOMAR_OQP6_SPEC_SHEET.md`.
- Run forbidden grep (`/home/`, internal IDs, em dashes, `@`, vendor names) on all 3 gated files (must return zero matches).
- Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus13_clifford_t_lean/B3_CLIFFORD_T_AND_OQP6_RECEIPT.md` (`<= 35` lines) summarizing all SHA-256s, `apros 0/0` checks, and `UPSTREAM_PR_QUEUE.md` line number.
