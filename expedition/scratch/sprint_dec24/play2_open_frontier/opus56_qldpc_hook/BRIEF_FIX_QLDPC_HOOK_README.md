# Surgical README-Only Fix for QldpcHook (`BLINDED_AUDIT_QLDPC_HOOK.md` Gate 3)

Six of seven gates PASSED in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_AUDIT_QLDPC_HOOK.md` (Lean build, AxiomAudit 1,105 constants / 629 theorems / 394 fresh outside Base, `leanchecker --fresh`, independent Python oracle, 0 leaks, `apros 0/0`, 31/31 SHA256SUMS).

ONLY Gate 3 failed due to omitted theorem hypotheses and one attribution precision point in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/README.md`.

## Strict Rules
- Edit **ONLY** `deliverable/README.md`, then refresh `deliverable/SHA256SUMS`.
- Leave ALL 30 other files (`*.lean`, `search/hook_oracle.py`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`) **100% byte-identical** (verify pre/post SHA-256 of all 30 files!).
- Do NOT leave `.lake/` or `__pycache__/` or any temp files behind.

## Exact 9 Items to Fix in `deliverable/README.md` (Check Each Corresponding `.lean` Line First!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_AUDIT_QLDPC_HOOK.md` and inspect each referenced `.lean` line to ensure 100% verbatim alignment:
1. `README.md:24`, `:86`, `:87` vs `QldpcHook/Averaging.lean:452` & `QldpcHook/Bicycle.lean:90`: explicitly state the square-pairing / square-freeness and properness hypotheses (noting why the proper commuting depth-6 `Z_4` repeated-product schedule does not contradict it).
2. `README.md:97` vs `QldpcHook/Bicycle.lean:137`: explicitly state square-freeness, properness, and commutation.
3. `README.md:12`, `:14`, `:63`, `:70` vs `QldpcHook/Hook.lean:24,:60` & `QldpcHook/Base/Tanner.lean:30,:47`: state simple-graph (`T.Simple`) vs multigraph parity / gate-path multiplicity accurately (no false generalization of exact hook support to multigraphs with parallel edges).
4. `README.md:68` vs `QldpcHook/Circuit.lean:297`: state zero final transfer (not absence of intermediate transfers that cancel); `README.md:69` vs `QldpcHook/Circuit.lean:305`: state properness and the parity test for each X/Z check pair.
5. `README.md:72` vs `QldpcHook/Hook.lean:249,:286`: state CSS orthogonality and that the bound is in terms of incident gate count (which equals Pauli check weight on simple graphs, and can exceed it with parallel edges).
6. `README.md:18`, `:75`, `:83`, `:84` vs `QldpcHook/Averaging.lean:355,:382`: explicitly state the positive row-count hypotheses (`0 < r_A`, `0 < r_B` / non-empty rows).
7. `README.md:80`, `:81`, `:82` vs `QldpcHook/LiftedProduct.lean:362` & `QldpcHook/Averaging.lean:276,:318`: explicitly state `LabProper` (no collision among labels), regularity, pairing, and properness.
8. `README.md:88` vs `QldpcHook/Bicycle.lean:57`: explicitly state the abelian group and distinct-product hypotheses.
9. `README.md:102`: accurately state that Li et al. (arXiv:2509.26494) cover abelian two-block 3+3 codes (beyond bivariate bicycle codes), including the gross code, repeated-product depth-6 examples, and an odd-component obstruction.

## Verification Gates (ALL MUST PASS)
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/README.md` -> MUST return **`0 failure(s), 0 warning(s), RC=0`**!
2. Verify `0` host paths (`/home/`, `shahid`), `0` internal IDs, `0` em dashes (`—`), `0` broken relative links in `deliverable/README.md`.
3. Verify all 30 non-README files in `deliverable/` have identical SHA-256 to the previous `SHA256SUMS`.
4. Regenerate sorted `deliverable/SHA256SUMS` (excluding itself), run `sha256sum -c SHA256SUMS` (`31/31 OK`, `0` strays).
5. Write a concise 15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/FIX_QLDPC_HOOK_README_RECEIPT.md`.
