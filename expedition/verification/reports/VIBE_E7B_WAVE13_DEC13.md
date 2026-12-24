# VIBE-E7b Blinded European RO Audit Digest — Wave-13 PRs (2026-12-13)

- **Auditor:** `vibe/mistral-large-4-0` via `ext_worker_run.py --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, 0 bash tools, 0 model/vendor/CLI names in prompts).
- **Run Receipts (4 RO batches, all `cli=vibe rc=0`):** `b1` (`ti13`+`math102`: `109.2s`, 35 reads, 27/27 files), `b2` (`sq162`: `93.1s`, 25 reads, 13/13 files), `b3a` (`sq161_c` core: `96.2s`, 16 reads, 9/9 files), `b3b` (`sq161_c` Stage 1&2: `55.4s`, 15 reads, 5/5 files); **`51/51` unique snapshot files read 100% end-to-end (`91` reads, `0` skipped lines)**.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/w13_e7b_audit/` unlocked (`chmod -R u+w`), purged, and removed (`rmdir`).

## Verdicts & Raw Auditor Digest

### 1. `Moissanite-Labs/siliquant#161` (`feat/qwen4-35b-a3b-live-control-plane-tomography` @ `8a03a989e048`, Strike C) — **MINOR_POLISH**
- **Coverage:** `11/11` Strike C addendum files (`strikeC_stage_1.json` 5186L, `strikeC_stage_2.json` 5102L, `run_strikeC_qwen4_genjutsu.py` 3709L, `strikeC_stage_3.json` 2105L, `verify_gpu_receipts.py` 1741L, all in complete slices).
- **Empirical / Verifier (`PASS`):** `STUDY.md`, `prereg_strikeC.json`, `strikeC_summary.json`, and `strikeC_stage_{0..3}.json` reconcile field-for-field (NVML, C1a–C1f, D0/D1/D9a–D9e, C3b 0/3, `vctrl_grad_norm=0.0` disclosed, 0 `NaN`/`Inf`). Stdlib-only RO verifier, 0 bare `assert`s (AST-checked), 55/55 mutations enforced, `SHA256SUMS` covers all 23 files; `strikeC_stage_{1,2}.json` hygiene clean.
- **Finding (`MINOR_POLISH`; auditor notes strict-P3 `BLOCKER` risk):** `python/verify_gpu_receipts.py` `RAW_H200_INVERSE_SPECS` embeds un-scrubbed literals verbatim for raw-H200 inverse hashing: `"/mnt/lpi58_gpu/strikeB_receipts/"` (`:97`, auditor cited `:96`), `"EXP-LPI58-GPU"` (`:104,:119`, cited `:101,:117`), `"PREREG-LPI58-GPU-STRIKEB-DEC13"` (`:109`, cited `:105`), `"PREREG-LPI58-GPU-STRIKEC-DEC13"` (`:124`, cited `:121`). NOTE: `prereg_strikeC.json:23` caps `max_wall_mins_script_guard: 50.0` vs runner default `52.0` (`run_strikeC_qwen4_genjutsu.py:2366`); actual run `46.2m`.

### 2. `Moissanite-Labs/siliquant#162` (`feat/nanbeige43-dual-loop-pcwsc-drq-dmo` @ `00e44e9202b1`) — **MINOR_POLISH**
- **Coverage:** `13/13` files (`stage_D1.json` 3775L, `run_nanbeige43_dual_loop.py` 2570L, `verify_dual_loop_receipts.py` 1844L, all complete).
- **Empirical / Verifier (`PASS`):** `11/11` gates, BF16/D1/D2/D3 metrics, NVML energy (`146,116.50 J`), zero weight drift (`f013136a...`), and `SHA256SUMS` reconcile exactly; 0 bare `assert`s (AST-checked), 60 genuine re-sealed mutations, honest 3-bit non-rescue caveat; no `/home` or `/mnt` paths, weights, or secrets.
- **Finding (`MINOR_POLISH`):** Internal `striked_` codename & private bucket URI in committed files (note: SHA-256 pinned to immutable GPU receipts): `prereg/prereg_nanbeige43_dual_loop.json:9` (`hf://buckets/ahrazzle/jobs-artifacts/striked_nanbeige43_receipts/`), `:42` (`run_striked_nanbeige43.py`), `:105,:110,:140,:144`; `receipts/part2_summary.json:259-260` (`striked_part2_stageD2_3b`/`D3`); `scripts/run_nanbeige43_dual_loop.py:2163-2164` (`--out-dir /tmp/striked_receipts`, `--work-dir /tmp/striked_work`), `:1583,:1819,:2309,:2449,:2558`. NOTE: Part-2 `script_sha256` (`c09402ba...`) pinned in `verify_dual_loop_receipts.py:55` (disclosed at `STUDY.md:14`); `STUDY.md:13` explains `2,396s` ceiling vs `2,313.32s` D2 flush.

### 3. `Moissanite-Labs/transverse-interp#13` (`feat/spectral-phase-obstruction` @ `f6a7d1fa4d42`) — **PASS**
- **Coverage:** `16/16` files (`certificate.json` 1914L, `verify.c` 1797L, `verify.py` 1620L, `IntArith.lean` 1214L, all complete).
- **Lean / Oracle / C11 / Hygiene:** `197/197` `#print axioms` (`VerifyAxioms.lean`: 100+48+30+19) matching `certificate.json` & `README.md`; 0 `sorry`/`axiom`/`native_decide`/escapes/tautologies; `"packages": []`; exact `int`/`Fraction` Python + overflow-checked `int64_t`/U128 C11 (`double` strictly in `--bench` at `verify.c:1641`); 0 bare `assert`s (AST-checked); 91/91 mutants; 3-mode/C11 parity; 0 internal IDs, host paths, AI names, or secrets. NOTE: generic `/tmp/lean_build.lock` (`check.sh:111`).

### 4. `Foundation-0/math0#102` (`feat/circulant-butson-hadamard-obstructions` @ `302d0b008d49`) — **PASS**
- **Coverage:** `11/11` files (`CirculantButsonHadamard.lean` 2600L in 3 slices, `circulant_bh_cert.c` 398L, `verify_circulant_bh.py` 234L, all complete).
- **Lean / Oracle / C11 / Hygiene:** `264/264` `#print axioms` matching `README.md`; `Init`-only + kernel-checked `decide`; 0 escapes/tautologies; order-36 Turyn cyclotomic step honestly disclosed as externally cited (`README.md:44-47`); exact `int`/`isqrt` Python + C11; 0 bare `assert`s; 168 mutations (`test_mutations.py`); 0 internal IDs, host paths, AI names, or secrets. NOTE: generic `/tmp/lean_build.lock` (`check.sh:39,:69`).

| PR | Commit | Files | Verdict | Blockers / Polish / Non-Blocking Notes |
|---|---|---|---|---|
| `Moissanite-Labs/siliquant#161` (Strike C) | `8a03a989e048` | 11/11 | **MINOR_POLISH** | `verify_gpu_receipts.py:97,104,109,119,124` raw `/mnt/lpi58_gpu/...` & `EXP/PREREG-LPI58-GPU-*` in `RAW_H200_INVERSE_SPECS` (strict-P3 BLOCKER risk); `50.0` vs `52.0` default (`prereg:23`, `run:2366`) |
| `Moissanite-Labs/siliquant#162` | `00e44e9202b1` | 13/13 | **MINOR_POLISH** | `striked_*` codename & private `hf://buckets/ahrazzle/...` (`prereg:9,42,105..144`, `part2_summary:259-260`, `run:1583..2558`, `/tmp/striked_*` `run:2163-2164`; SHA-pinned); NOTE Part-2 wrapper hash pinned |
| `Moissanite-Labs/transverse-interp#13` | `f6a7d1fa4d42` | 16/16 | **PASS** | 0 blockers, 0 polish; NOTE: generic `/tmp/lean_build.lock` (`check.sh:111`), `double` in `--bench` (`verify.c:1641`) |
| `Foundation-0/math0#102` | `302d0b008d49` | 11/11 | **PASS** | 0 blockers, 0 polish; NOTE: generic `/tmp/lean_build.lock` (`check.sh:39,:69`) |
