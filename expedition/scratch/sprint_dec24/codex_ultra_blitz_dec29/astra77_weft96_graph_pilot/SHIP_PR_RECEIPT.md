# SHIP PR RECEIPT — weft-loom graph wiring vs MoE pilot (ASTRA-77 / weft-loom#96)

Date: 2026-12-30. Source dir: astra77_weft96_graph_pilot (unmodified).

## Published artifacts

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/97
  Title: "Add graph-wiring vs fixed-interconnect MoE pilot study"
  Branch: study/graph-wiring-vs-moe-pilot off main, references #96 in body.
- Commit SHA: 3c614ae4ddfc6eab5000a0e2c5b8337b84ce901d (15 files under studies/graph-wiring-vs-moe-pilot/)
- Comment on weft-loom#96: https://github.com/Moissanite-Labs/weft-loom/issues/96#issuecomment-8243712652
- Comment on kernels#103: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8243712975

## Public-hygiene renames (staged clone only; source dir untouched)

- ASTRA77_WEFT96_REPORT.md -> REPORT.md (ASTRA-77/ASTRA-76/KG-1..4 labels replaced with
  Integrity gate / OOD generalization gate / Attribution gate / Adaptation gate /
  "companion 512K context-calibration run").
- PREREGISTRATION_ASTRA77.json -> PREREGISTRATION.json; content scrubbed (study field,
  input_sha256 keys, gates keys KG-1..4 -> integrity/ood_generalization/attribution/adaptation).
  New seal: 57fe364c72a6ffa45b0623e35603051f59f5c681323281d6e3565388b716b6cd
  (old seal 0d4781... pinned in source run_weft96_pilot.py; staged pilot SEAL constant and
  PREREGISTRATION.sha256 updated to match; arms/counts/batch_sizes/seeds untouched).
- PREREGISTRATION_ASTRA77.sha256 -> PREREGISTRATION.sha256.
- run_r4.py: REPORT/SOURCES filename constants updated; README.md added to manifest payload.
- Unhyphenated KG1..KG4 keys in .py/generated JSON left as-is: they match neither the banned
  token list (KG- hyphenated) nor the mandated leak-scan regex; hyphenated forms were scrubbed.

## Verification results (staged clone, then fresh clone of pushed branch)

- run_r4.py --write: RC=0, "R4 identical | 14 hashes | NO PROMOTION".
- run_r4.py --check: RC=0 both in staging and in fresh clone (3 modes byte-identical, 0 stderr).
- verify_weft96_theory.py: RC=0, 0 stderr (both).
- mutate_weft96.py: RC=0, killed 70, survivors 0, misattributed 0 (both) -> 70/70.
- sha256sum -c SHA256SUMS.txt: RC=0, 14/14 OK (staging and fresh clone); relative paths only.
- sha256sum -c PREREGISTRATION.sha256: RC=0.
- Numerical identity vs source: PILOT_RESULTS.json identical except seal/audit_sha256 fields;
  DISJOINTNESS_AUDIT.json identical except seal; MUTATIONS.json and THEORY_LEDGER.json
  byte-identical. Scores: 111/MoE/Oracle 512/512, Fixed 0, Retrieval 0, Plan 2, Random 1;
  cue fast-weight +510/512 (= +255/256), operator -510/512 (= -255/256); winning-refit
  retention 0/128; conflicts 0; oracle gap 0; decision KG2/KG3/KG4 PARTIAL; overall NO PROMOTION.

## Leak scan (staged + fresh clone)

- Regex OPUS|opus|ASTRA|astra|codex|openai|claude|anthropic|gemini|mistral|vibe|qwen|/home/|
  aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|PREREG- plus MGC3/ASTRA77/ASTRA76: 0 hits.
- 0 __pycache__, 0 *.pyc. No BRIEF_* or *.log copied. No @-mentions, no em/en dashes in
  drafted README/PR body/comments.

## apros gate (verify_apros_gate.py --dupes --strict), all 0 failure(s), 0 warning(s)

- Staged README.md: 0/0. Live README.md (fetched from branch): 0/0, byte-identical.
- Staged PR body: 0/0. Live PR body (re-fetched): 0/0.
- Staged #96 comment: 0/0. Live #96 comment (re-fetched): 0/0.
- Staged kernels#103 comment: 0/0. Live kernels#103 comment (re-fetched): 0/0.
- Exact footer on PR body and both comments: "Posted via an automated research workflow on
  behalf of ahrazzle."

## Cleanup

- Deleted $HOME/.cache/pr_stage/weft_loom_graph_wiring_pilot and ..._verify plus all /tmp
  drafts. STAGING_DELETED_OK.
