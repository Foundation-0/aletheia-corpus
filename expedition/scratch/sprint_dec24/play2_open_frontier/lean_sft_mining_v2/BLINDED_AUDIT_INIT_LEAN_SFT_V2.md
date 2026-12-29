# Blinded Independent 7-Gate Pre-Publication Audit — `init-lean-437-sft-v2`

Independent adversarial audit, 2026-12-28. Zero code shared with the miner; all scripts ran from a temporary audit cache (deleted in Gate 7). No file in the release or `deliverable/` was edited; the one test-run rewrite (`receipts/R4.log`, timing digits only) was restored to its pre-audit bytes.

| Gate | Scope | Result |
| --- | --- | --- |
| 1 | Integrity, license, provenance, zero-leak scan | **FAIL** (deliverable-side leaks; release dir clean) |
| 2 | JSONL schema, dedup, split disjointness, counts | PASS (117 independent checks, 0 failures) |
| 3 | Reconstruction + live Lean 4.37.1 compile/axiom spot-check | PASS |
| 4 | Claim-by-claim reconciliation vs receipt/disk/v1 | PASS (one ASTRA prose claim false — see Gate 1) |
| 5 | Miner tests, all 3 R4 modes | PASS (27/27, zero `__pycache__`) |
| 6 | `apros --dupes --strict` on both READMEs | PASS (0 failures, 0 warnings) |
| 7 | Teardown + post-audit integrity | PASS (zero mutation) |

## Gate 1 — integrity and leaks
- `sha256sum -c SHA256SUMS`: release **123/123 OK**; deliverable **26/26 OK**, `WEIGHTS=0`. Disk trees equal manifest lists plus `SHA256SUMS` itself — zero unlisted strays, zero hidden/build dirs (`.lake`, `__pycache__`, `.git`), zero `.pyc`.
- `LICENSE` is standard Apache-2.0 in both trees (byte-identical). `NOTICE_UPSTREAM_LICENSE.txt` lists exactly the 7 included studies with Foundation-0/math0 PR #438–#443/#445 + commit SHAs; all match `verification_receipt.json` provenance, incl. the FmmRigidity `gsidebottom/mat_mul` @ `a39a5b6c…` attribution.
- Leak scan, release dir: **0 hits** — raw text, decoded JSON (all `\uXXXX` escapes resolved), and fully decompressed Parquet cell scans. Two raw greps inside Parquet were compressed-byte coincidences (adjudicated by cell-level scan).
- Leak scan, deliverable: **3 hit classes**, so Gate 1 fails as specified:
  1. `miner/verify.py:15` and `tests/test_corpus.py:23`: `Path.home() / '.gemini/config/plugins/ale' 'theia-research/scripts/host_resource_guard.py'` — `.gemini` (Gemini CLI vendor name) is contiguous; `aletheia-research` is assembled at runtime from adjacent string literals, evading grep.
  2. `miner/pins.json`: 9 of 13 `directory` values contain `opus56` (Opus model-derived internal codename), hidden in raw bytes as `\u006fpus56`.
  3. Minor: `miner/seal.py:9,11` embeds `~/.agents/skills/apros/...` internal tooling paths.
- Root cause: the deliverable's own `seal.py` scanner reads only `.md/.log/.json` files and its pattern list omits `aletheia` and all model/vendor/CLI names, so the `.py`/`.json` leaks pass self-check.

## Gate 2 — independent JSONL audit (all 6054 rows, both formats)
- Rows: train 3171 / validation 1689 / test 1194 = **6054**; theorems **1288** (678/372/238); studies 7; theorems with all five tasks 628. Task types: full_proof 1288, proof_continuation 952, hinted_proof 1201, intermediate_lemma 1325, proof_repair 1288 — global and per-split cells all equal README + receipt.
- Splits are **study-grouped** (train: Eim1Cert+FmmRigidity+A380592Congruence; validation: QldpcKunneth+TcoreRank; test: LubellRigidity+CycleWilf), exactly as README states. Leakage = **0**: no shared `(study,module,theorem)`, no identical `(prompt,completion)` pair, no shared `statement_sha256` across splits; the 15 deduped statements are absent from later splits; per-study `filtered` sums to README's 12.
- Zero empty/null required fields (incl. per-type `hints`/`broken_proof`/`diagnostic`/`mutation`/`bridge`/`downstream`); ids unique; `lean_version` all v4.37.1; every row's `axioms` ⊆ {propext, Quot.sound}; `in_v1` ⇔ study ∈ {LubellRigidity, Eim1Cert} (2721 = v1 size; test-LubellRigidity = 817).
- Anti-vacuity: 0 `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`Classical`/`Mathlib` in any completion; 0 in the code of all 97 proof modules after comment stripping (15 benign comment/doc mentions documenting deliberate avoidance).
- Reconstruction: `sha256(prompt_prefix+completion+prompt_suffix) == source_sha256` for **6054/6054**; every module's rows reconstruct its `sources/` file byte-for-byte; receipt per-module hashes match disk; all imports own-study (Init-only).
- Parquet == JSONL row-for-row, zero nulls; card YAML matches disk/receipt exactly (download_size 2491000 = Σ parquet bytes; dataset_size 94819248; split `num_bytes` = `table.nbytes`; configs → the 3 parquet files; 23 features = row schema).

## Gate 3 — reconstruction + live Lean 4.37.1 compile (anti-vacuity)
- 15 exercises (≥2 per study across the splits, covering all 5 task types incl. 7 `proof_repair`) reconstructed byte-for-byte vs `sources/` (e.g. `Block.lean` 15241 B, `Bijection.lean` 11629 B, `Algebra.lean` 18699 B).
- Cold `lake build --wfail` of a fresh copy of **A380592Congruence** (chosen because only it and QldpcKunneth carry `AxiomAudit.lean`; CycleWilf/LubellRigidity do not): **RC=0**, 25 jobs. `lake env lean AxiomAudit.lean`: **RC=0** — 50 theorems: 38 `[propext, Quot.sound]`, 10 `[propext]`, 2 no axioms; **zero `Classical.choice`**.
- Stronger all-constants machine audit (miner `Audit.lean`, ROOT-substituted): **RC=0**, 558 constants (316 theorem-kind), 0 violations, axiom union exactly {propext, Quot.sound} — matches receipt (558/316).
- Bonus: CycleWilf cold build **RC=0** (17 jobs, 1.4 s); all-constants audit RC=0, 317 constants/159 theorems, 0 violations — matches receipt (317/159).

## Gate 4 — claim reconciliation (0 numeric mismatches)
Every README/ASTRA number, table cell, PR/SHA, witness, split count and byte count reconciles against `verification_receipt.json`, deliverable receipts, and disk: 13 candidates (7 included / 6 excluded with `Classical.choice` witnesses + repos math0 #436/#437, [REDACTED_SECRET:private_org_ref] #65/#66, 2 local snapshots); 26 CLI trials (fail_rc=1/repair_rc=0, matched_full_diagnostic); 1597 written declarations; 20431 source lines; manifest hashes `b370a673…`/`6f1a25b3…`; temp workspace `lean437v2.*` absent; v1 table (2 studies / 47 modules / 553 theorems / 2721 exercises / 287 all-five / 553 repairs) verified against the v1 files on disk. The single contradicted claim is ASTRA's "Forbidden-string leak scan: 0 hits across … 27 deliverable files" — false per Gate 1.

## Gates 5 & 6 — miner tests and prose gate
- `bash miner/test.sh` (modes `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`): **9/9 OK per mode, 27/27 runs, RC=0×3**, deterministic check hash `01a4f2c4…` identical to the sealed log; **zero `__pycache__`/`.pyc`**; `receipts/R4.log` rewritten with timing-only diffs and restored byte-identical.
- `verify_apros_gate.py --dupes --strict`: release README and deliverable README both **PASS, 0 failure(s), 0 warning(s)**.

## Gate 7 — teardown and post-audit integrity
Audit cache `~/.cache/aletheia-snaps/init_lean_sft_v2_audit/` removed (`chmod -R u+w` + `rm -rf` + `rmdir`) and confirmed absent. Re-ran `sha256sum -c` in both trees: **123/123 OK** and **26/26 OK** — zero mutation, zero stray bytecode.

## Verdict
**VERDICT: FAIL** — Gate 1's zero-leak requirement is violated by the companion deliverable: an obfuscated `opus56` model-derived codename in sealed `miner/pins.json`, and `.gemini` + runtime-constructed `aletheia` guard paths in `miner/verify.py` and `tests/test_corpus.py`; the ASTRA "0 hits" statement is falsified. The dataset release directory itself passed every gate cleanly (integrity, provenance, zero leaks, schema, split disjointness, byte-exact reconstruction, live Lean 4.37.1 builds, axiom policy ⊆ {propext, Quot.sound}, counts, prose) and is publish-ready once the deliverable leaks are fixed, the seal scanner extended to `.py`/decoded-JSON and model/vendor names, and the tree re-sealed.
