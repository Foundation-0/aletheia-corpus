# Brief: `@fix-q129-3d` — Close R1 `P1-1..2` & `P2-1..8` in `Track S261 / EXP-Q129 Arm 3D` (**SOLE GPU WORKER!**)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `AGENTS.md` Rules 3, 11, 20 / `K-06`).

## Target & R1 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3d_whitened_platos_key/`
- Blinded R1 Report (`opencode / opencode-go/glm-5.3`, `NEEDS-FIX`: `P0=0 | P1=2 | P2=8`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3D_R1.md` (`sha256:d031fc4c4347f000d7537a19989d53ff0349e5f7b5edd13bd05ff555dece8f5d`).
- **CRITICAL SEALED-ANCHOR GUARD:** NEVER touch parent `../PREREG_Q129.md` (`6bde60c6`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`), or `arm1..3c` / `arm4*`!

## Required Remediations (Read `AUDIT_S261_Q129_ARM3D_R1.md` in `<=120L` slices and close ALL 10 findings!)
1. **`P1-1` (Blocking — `arm3d_verify.py:1945-2065,2097-2122`):** Enforce strict global disjointness across ALL subsets **including `general_prose`** (ZERO Test targets, ZERO Test subjects, ZERO IOI places, and ZERO leaked content words across Train / Val / Test — add dedicated R5 negative test proving leaked `general_prose` tokens/targets fail closed!).
2. **`P1-2` (Blocking — `arm3d_verify.py:3508-3532`):** Fix `compute_inkling_unembed_gram_f64` to explicitly union ALL active corpus-token rows with the strided vocabulary sample (per `PREREG:92`, or full chunked unembedding Gram if fast in fp64!) and add an R5 test confirming active corpus rows are never omitted!
3. **All `8` `P2` Findings (`P2-1`..`P2-8`):** Close every P2 in `AUDIT_S261_Q129_ARM3D_R1.md` (`PREREG:55` Inkling note, `fstat+fsync`, NVML bits/mem, Inkling graft methods, `cca_reg`, `KG4` flags, `1a` prose, `7,251` comment).
4. **Live Guarded GPU Re-Run (`K-06` — You Are the SOLE GPU Worker!):**
   - Run `--cpu-selftest` & `--torch-selftest` FIRST (`1-Pass GPU` discipline).
   - Keep RSS `<2.3 GiB`/proc (pre-encoded staging + lazy imports + 2-chunk Inkling), `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `nvidia-smi < 50 MiB` post-exit, `memory_allocated() == 0`, 20 Hz NVML, `0700` staging cleaned.
   - Re-run live GPU extraction & causal grafts under the 100% leak-free corpus (including `general_prose`) + fixed `compute_inkling_unembed_gram_f64`!

## Hard Verification Gates
1. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + ALL R5 controls PASS (including new R5 for `P1-1` & `P1-2`).
2. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3d_whitened_platos_key --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST PASS (`0` findings).
3. Zero weights/`.npy`/`.pt`/`__pycache__`/`/tmp` leftovers; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, append `verification/AUDIT_LOG.md`.
4. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with exact post-fix `KG_3D_1..4` numbers, all `10/10` findings closed, `3x -I` hash, `nvidia-smi` post-exit, `audit-check PASS`, key SHAs) + `swarm_wait` in the same final turn.
