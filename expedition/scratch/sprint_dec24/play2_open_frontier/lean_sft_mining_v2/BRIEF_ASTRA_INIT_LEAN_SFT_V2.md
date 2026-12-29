# Build, Verify & Stage `init-lean-437-sft-v2` (Multi-Domain `Init`-Only Lean 4.37.1 Proof Exercise Corpus)

## Goal
Extend our verified `Init`-only Lean 4.37.1 proof-exercise miner (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/`) to mine, kernel-verify, negative-mutation-test, and locally stage **`[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`** across all qualifying `Init`-only Lean 4.37.1 libraries built in this campaign (scaling up from `v1`'s 2 libraries / 553 theorems / 2,721 exercises to a multi-domain corpus of up to 13 libraries / ~3,800 theorems / ~15,000+ verified exercises).

**DO NOT upload to Hugging Face.** Stop after local staging, full verification, `SHA256SUMS`, R4 tests, and `apros` checks, and write the summary report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ASTRA_INIT_LEAN_SFT_V2_REPORT.md`. A separate cross-family blinded audit will run before upload.

## Hard Constraints & Safety
1. **Copy, do NOT mutate `v1`:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/` and generalize it there. Leave `lean_sft_mining/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` completely untouched.
2. **Host Guard on EVERY Lean build/check (`K-06`):** Another Lean worker is running concurrently on this 31 GiB host. Wrap EVERY `lake build`, `leanchecker`, and heavy `Probe.lean` / `lean` batch command through:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 -- <cmd>`
   (Notice `--exec` MUST precede `--pool lean`!)
3. **Zero GPU needed:** Pure CPU/Lean workload. Do NOT touch CUDA or PyTorch. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) for `pyarrow` / Parquet generation and verification.
4. **Strict Axiom & Toolchain Boundary (ZERO Exceptions):**
   Every included library MUST satisfy ALL of:
   - `lean-toolchain` pinned to `leanprover/lean4:v4.37.1`
   - Zero Mathlib or external Lake dependencies (`Init`-only)
   - `lake build --wfail` RC=0 and `lake env "$HOME/.local/bin/leanchecker" --fresh <Root>` RC=0
   - Independent `Audit.lean` confirms ONLY axioms in `{propext, Quot.sound}` — ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
   - If any individual library (or specific theorem/module) fails ANY of these checks, exclude it cleanly and document the exact failure reason in `verification_receipt.json` and the report (zero silent dropping, zero smuggling).
5. **Zero Bloat / Zero Secrets / Zero Internal IDs:**
   - NO `.lake/`, `__pycache__/`, `*.pyc`, or dataset parquet/jsonl blobs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (stage dataset artifacts ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`).
   - ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO secrets, ZERO em dashes (`—`), ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`) in any public file (`README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `verification_receipt.json`, `RUN.md`, dataset rows).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> `0/0` on `README.md`, `RUN.md`, and the final report.

## Candidate `Init`-Only Lean 4.37.1 Libraries (13 Candidates)
Inspect, verify provenance (public `Foundation-0/math0` / `[REDACTED_SECRET:private_org_ref]` commit/PR where shipped vs sealed local contribution, Apache-2.0), build, `leanchecker --fresh`, and `Audit.lean` all 13 candidates:

### Shipped `Foundation-0/math0` Studies (7)
1. `Eim1Cert`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean` (`Foundation-0/math0` PR `#442`, commit `81d87427`)
2. `LubellRigidity`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable` (`Foundation-0/math0` PR `#439`, commit `f8dc5e40`)
3. `FmmRigidity`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/deliverable` (`Foundation-0/math0` PR `#438`, commit `24b9b605`)
4. `TcoreRank`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable` (`Foundation-0/math0` PR `#440`, commit `deda5efc`)
5. `QldpcKunneth`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/deliverable` (`Foundation-0/math0` PR `#441`, commit `12a8ae84`)
6. `A380592Congruence`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable` (`Foundation-0/math0` PR `#443`, commit `bab59689`)
7. `CycleWilf`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/deliverable` (`Foundation-0/math0` PR `#445`, commit `8b332764`)

### Standalone `Init`-Only Pure Math Libraries (6)
Check each of these 6 for `[REDACTED_SECRET:private_org_ref]` / `Foundation-0/math0` PR provenance (check sibling `SHIP_*` or report files inside each folder), `v4.37.1` pin, `lake build --wfail`, `leanchecker --fresh`, and zero `Classical.choice`/`native_decide`/`sorry`:
8. `SimplicialTopology` (`v40`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/lean`
9. `OrderLattices` (`v41`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/deliverable`
10. `FiniteGroups` (`v42`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/deliverable`
11. `ExtremalCombinatorics` (`v43`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/deliverable`
12. `FiniteFieldsCyclotomy` (`v44`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v44_finite_fields_cyclotomy/deliverable`
13. `DiscreteGeometry` (`v45`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v45_discrete_geometry_convexity/deliverable`

## Split Policy (STRICT Study-Level Disjoint Splits — Zero Cross-Split Leakage!)
Every included library lives 100% inside ONE split (no shared study or cross-split import edges):
- **`test`:** `LubellRigidity` (exact `v1` test study preserved for apples-to-apples continuity!) + `CycleWilf` (unseen permutation avoidance domain).
- **`validation`:** `QldpcKunneth` (quantum LDPC homology & Smith Normal Form) + `DiscreteGeometry` (if passing all gates; otherwise `TcoreRank`).
- **`train`:** All other passing libraries (`Eim1Cert`, `FmmRigidity`, `TcoreRank` [if not in val], `A380592Congruence`, and all passing libraries from `v40..v44`).
- Also tag every row with `study`, `domain`, `split`, `lean_version` (`v4.37.1`), `axioms`, `source_sha256`, and `in_v1` (boolean, or clear `study` field so users can directly compare v1 vs v2!).

## Verification Gates (Must ALL Pass Before Staging Completes)
- **K-1 (Scale & Task Coverage):** Every split contains all 5 task types (`full_proof`, `proof_continuation`, `hinted_proof`, `intermediate_lemma`, `proof_repair`). Report exact theorem counts, module counts, row counts, and per-study breakdown.
- **K-2 (100% Byte-Exact Restoration & Zero Leakage):** 100% of rows restore exact original `.lean` source bytes; 0 forbidden axioms; 0 shared theorem IDs across splits; 0 cross-split study overlap.
- **K-3 (100% Negative Mutation Rejection & Independent Replay):**
  - 100% of repair mutations fail Lean typechecking via `Probe.lean` (every study checked!).
  - 100% of restored modules compile cleanly.
  - Independent whole-file `lean` CLI replay trials spanning EVERY split AND EVERY included study verify both positive compilation and negative mutation rejection with matching diagnostic classes.
- **K-4 (Packaging, Parquet, R4 & Hygiene):**
  - Stage clean `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` with `data/{train,validation,test}.parquet`, `sources/` (clean `.lean` + `lakefile` + `lean-toolchain`, ZERO `.lake/`), `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `verification_receipt.json`, `README.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
  - Verify `pyarrow.parquet.read_table` / `datasets` schema integrity on all 3 Parquet splits (exact row count match vs JSONL / receipt, 0 nulls in required columns).
  - Run miner test suite in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> RC=0.
  - Run `verify_apros_gate.py --dupes --strict` -> `0/0` on `README.md`, `RUN.md`, and `ASTRA_INIT_LEAN_SFT_V2_REPORT.md`.
  - Verify `SHA256SUMS` on `lean_sft_mining_v2/deliverable/` as well (clean, no `.lake/`, no `__pycache__/`).

## Deliverables
1. Staged HF dataset directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (ready for blinded audit & `SOP-13` upload; do NOT upload yet).
2. Clean generalized miner deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/` (0 dataset blobs, 0 `.lake/`, 0 `__pycache__/`).
3. Concise executive report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ASTRA_INIT_LEAN_SFT_V2_REPORT.md` (<= 80 lines: K-1..K-4 verdict table, per-study census table with included/excluded reasons, split counts, comparison vs `v1`, SHA-256 of staged `SHA256SUMS`, exact `apros 0/0` & R4 receipts).
