# AUDIT-206-STAGE-EXT — Independent External-CLI Delta Sign-Off of Staged `Track S106` Phase 2+3 (`Foundation-0/aletheia`)

- **Report ID:** `AUDIT-206-STAGE-EXT`
- **Date:** 2026-11-25
- **Target:** `publish/aletheia-s106-sphere-gpu-phase2-3/` (`feat/evidence-track-s106-sphere-gpu-phase2-3 @ 8d781cacde715c95defff7cb2356f3517ba44de4` atop `origin/main @ 214cff65489092695eaa1d1ddb2f4b7d1944e244`)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a21330-bc4d-72b3-ad41-8f7965cdd7ff`, strict read-only `--disallowed-tools search_replace`, resumed via `--disallowed-tools read_file,grep,list_dir,search_replace`, CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED`** (`0` defects in delta) — `git status --porcelain` empty pre/post (`0` `__pycache__`, `0` weights), `DCO=1`, `REV_LIST=0 1`, `23` strictly additive files (`+5268/-0`), **`diff -rq` confirms `10/10` Phase-2 & `11/11` Phase-3 frozen files byte-identical (`0`-byte diff)** to source tracks, top-level `README.md` (`dc_max = 44.3` accurately pinned to `model.layers.1.mlp.gate_proj.weight` per `gpu_eval/REPORT_GPU_EVAL.md`; literal kill-gate scorecard matches `arms=117` & `arms=74`; `0` `AUDIT-*`/`/home/`/bare asserts), `test_s106_gpu_phase2_3_r5.py` **`11/11 OK ×3 -I`**, child verifiers `×3 -I` `rc=0`, **`tests/run_all.py 173/173 OK ×3 -I` (`test_28 ok`, bit-identical SHA `ce0585068bc72d47349f584b181d7a86b679fd2cf88c5e0fb090a6210a56e603`)**, `twin-check` `aletheia.cites_known_audits` `unknown=0`, `audit-check` **`PASS`** on both bundle (`23` files, `r4=5/5`, `safety=0, leaks=0, ancestors=0`) and CI repo (`456` files, `r4=2/2`, `safety=0`), and `git merge-tree --write-tree RC=0` vs `origin/main`, `#97`, `#98`, `#100`, `#101`.

---

## 1. Git Provenance, Frozen Byte-Identity & Mergeability — `PASS`

| Check | Result | Receipt |
|---|---|---|
| Working tree, caches & weights pre/post | Clean | `git status --porcelain` empty pre/post; `0` `__pycache__`/`*.pyc`, `0` `*.safetensors`/`*.bin`/`*.pt` |
| DCO & diff shape | **`DCO=1`**, `0 1`, `23` files `+5268/-0` | `Signed-off-by: shahid arifuddin`; strictly under `evidence/track-s106-sphere-denom-pi-forces-gpu/` |
| Frozen Phase-2 parity (`diff -rq`) | **`10/10` `0`-byte diff** | vs `track-s106-sphere-denom-pi-forces/gpu_eval/` (`rc=0`) |
| Frozen Phase-3 parity (`diff -rq`) | **`11/11` `0`-byte diff** | vs `track-s106-sphere-denom-pi-forces/gpu_eval_phase3_h5_h6/` (`rc=0`) |
| `git merge-tree --write-tree` (`5` targets) | **`RC=0` across all `5`** | `origin/main` (`074cc6f5...`), PR `#97` (`594b42ce...`), `#98` (`f44e53f8...`), `#100` (`acd4c683...`), `#101` (`358945e0...`) |

## 2. Top-Level `README.md` & `test_s106_gpu_phase2_3_r5.py` Audit — `PASS`

- **Hygiene (`23`-file bundle):** `AUDIT-* = 0`, `/home/ = 0`, bare `assert = 0` (`test_s106_gpu_phase2_3_r5.py` uses pure stdlib `unittest`).
- **Literal Kill-Gate Scorecard Parity:** Matches verifiers across Phase 2 (`arms=117`: `H1 FALSIFIED, H2a FALSIFIED, H3a PARTIAL, H3b FALSIFIED, H3c FALSIFIED, H4 FALSIFIED`) and Phase 3 (`arms=74`: `H5a..H6b_part2 FALSIFIED`, `H6c CONFIRMED`).
- **`dc_max = 44.3` Check:** `README.md` attributes `dc ∈ [1.19e-2, 4.43e+1]` and `dc_max = 44.3` specifically to `model.layers.1.mlp.gate_proj.weight` on `Qwen2.5-3B`, matching `gpu_eval/REPORT_GPU_EVAL.md` directly (`61.9` occurs once elsewhere in the bundle, not in that sentence; `"Layers 1–5"` names the early-layer band in that paragraph — accurate as written).

## 3. Isolated Suites, `twin-check` & `audit-check` — `PASS`

| Gate | Result | Receipt |
|---|---|---|
| `test_s106_gpu_phase2_3_r5.py` (`×3 -I`) | **`11/11 OK ×3`** | `-I -B`, `-I -O -B`, `-I -B -W error` |
| Child verifiers (`verify_s106_gpu_eval.py`, `verify_s106_phase3.py`) | **`rc=0 ×3 -I`** | `S106_GPU_EVAL_OK`, `S106_PHASE3_OK` |
| Repo `tests/run_all.py` (`×3 -I`) | **`173/173 OK ×3`** | Bit-identical stdout SHA `ce0585068bc72d47349f584b181d7a86b679fd2cf88c5e0fb090a6210a56e603`; `test_28_r4_is_three_modes_everywhere_it_is_stated` `ok`; `13/13` R5 mutants killed; bare asserts `0` |
| `python3 -B -m aletheia twin-check` | **`unknown=0`** | `aletheia.cites_known_audits` `OK`, `unknown=0`, contract `0901635b…f047` (default sibling `cave-expedition` carries pre-existing `DRIFT=5`) |
| `audit-check evidence/track-s106-sphere-denom-pi-forces-gpu --strict-ancestors --safety-scan --scripts ...` | **`PASS, exit 0`** | With nested relative script paths (`gpu_eval/...`, `gpu_eval_phase3_h5_h6/...`, `test_s106_gpu_phase2_3_r5.py`): `23` files, `r4=5/5`, `leaks=0, bare_assert=0, safety=0, ancestors=0` |
| Repo CI `python3 -O -B -W error -m aletheia audit-check . --strict-ancestors --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py` | **`PASS, exit 0`** | `456` files, `r4=2/2`, `bare_assert=0, leaks=0, safety=0` |
