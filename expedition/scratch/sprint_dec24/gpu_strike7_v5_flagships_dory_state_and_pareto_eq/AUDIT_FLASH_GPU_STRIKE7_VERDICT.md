# AUDIT FLASH — 7-Gate Blinded Verification Verdict

Target: weight-free RTX 3080 Laptop (SM 86) ML/CUDA deliverable (Dory-2.0-4B, Nemotron-3.5-Decision-8B).
Mode: CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`); GPU never touched; deliverable treated read-only (all replay/compile ran on /tmp copies).
Audit window: 2026-12-27 ~22:00-22:25 CST. Final tree stable; tree-hash `625b989bbae508d01a9b1ac7989b7d20367ae99687fbb0b3fc5c273d06b98077`.

| Gate | Result | Independent evidence (exact counts) |
| --- | --- | --- |
| 1 Manifest & hygiene | PASS | `sha256sum -c`: 87/87 OK (88 files incl. manifest); 0 weights, 0 ELF, 0 `__pycache__`/`.pyc`, 0 `/home/` paths, 0 internal IDs, 0 vendor/agent names — including inside all 15 `.csv.gz`, all `.json`, all 15 `.mib` |
| 2 Strict CUDA compile | PASS | 1 `.cu` file; `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c`: exit 0, 0 stderr/warning lines; `/tmp` objects deleted |
| 3 AST / bash / 3-mode replay | PASS | 13 `.py` files, 0 bare `assert`; `bash -n` OK on 3 `.sh`; replay `-I -B` / `-I -O -B` / `-I -B -W error`: exit 0 x3, byte-identical output, 0 `__pycache__`; output SHA-256 `46bef3e9...f9` matches receipt |
| 4 Number reconciliation | PASS | 60+ headline values recomputed from raw JSON/CSV with zero shared code — all exact: Dory follow-up KL 0.08163->0.07806, release 0.06278, Top-1 88.13%, 19.500 tok/s (median of raw runs), NF4 24.883; Nemotron alpha=0.75 (argmin of recorded sweep), KL 0.03243 vs 0.04042/0.03846, Top-1 926/1024, 22.039 tok/s, trails v3 1.09%; early-exit 384/170/170/67 live, 19.417/17.541 tok/s, Replay 384/379/368/380, ExitErrors 0/0/8/0, ring 6/64, short-read 16/64, transfer KL 0.03244 vs frozen 0.10522; loops shallow 52/53/47 vs 1024/1024 all deep arms x3 seeds, fused b2048 1.31267-1.31856x speed / 1.31309-1.32193x tok/J, 0/6144 flips, mean depth 3.0000, batch-1 1.20964-1.21464x, Arm A K=8 drift 0.029-0.054%; NVML 14 completed stages, peak 5391.19 MiB, Live B=0, Exit MiB=2, disclaimer on all 15, interrupted attempt disclosed (success=false); CSV cross-check: in-window samples, peaks, time-weighted W, Wh all reconcile; receipt SHA claims (`46bef3e9...`, `fb44d675...`) verified |
| 5 Static security | FAIL (1 finding) | 0 `shell=True`, 0 pickle, 0 builtin eval/exec, 0 `yaml.load`, 0 bare `except`, 0 implicit narrowing (proven by `-Wconversion -Werror`); BUT 1 shadowed nested loop var: `src/bridge.py:414` outer `for i, t in enumerate(seq)` rebound by same-scope inner loops at `:441` and `:444` (functionally benign — `t` is rebound each iteration before use — but violates the strict no-shadow criterion) |
| 6 apros gate | PASS | `verify_apros_gate.py --dupes --strict` on both `.md` files (README.md, RESULTS.md, final paths): 0 failure(s), 0 warning(s) each, exit 0 |
| 7 SOP-27 Why-Peel | PASS | `SOP27_WHY_PEEL_GPU_STRIKE7.md` written (<= 80 lines): all 3 findings peeled to T1-T4 bedrock, 2 false-bedrock rejections each, 2 concrete next-wave experiments proposed |

Blockers:
- R1 (Gate 5, low materiality): rename the inner loop variables at `src/bridge.py:441`/`:444` (e.g. `tensor, backup`) so they no longer shadow the enclosing loop var `t` from `:414`, or document a waiver. No functional impact observed; replay output is byte-identical either way.
- R2 (audit-process disclosure, not a deliverable defect): the target tree mutated during the audit window (22:11-22:12:40 CST: `RESULTS.md` relocated `results/` -> root, manifest/regenerated receipt and several src/telemetry files rewritten). All seven gates were re-run against the final stable tree (hash above); pre- and post-mutation replay outputs are byte-identical. Verdict applies to the final tree only — re-verify if the tree hash changes.

Notes: Gate 4 CSV "sample-count" deltas vs `.nvml.json` are explained exactly (CSV holds 2 pre-window guard samples; in-window rows equal `sample_count`); W is time-weighted, not arithmetic-mean. The 512-token calibration failure and the interrupted conditional-graph attempt are honestly disclosed in the deliverable itself and reproduce from raw data.

VERDICT: CONDITIONAL_PASS
