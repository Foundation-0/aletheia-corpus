# ASTRA-3 PR Receipt

Date: 2026-12-30 (UTC). Workspace: `astra3_multilane_spinor_graph_gpu/`.

## PR

- URL: https://github.com/Moissanite-Labs/weft-loom/pull/89 (state: OPEN)
- Repo: `Moissanite-Labs/weft-loom` (chosen over `kernels`: experimentation hub fits architecture/coprocessor/memory studies)
- Branch: `study/multilane-spinor-graph-coprocessor` -> `main`
- Commit SHA: `7662d10905da6381c92e0059eee528dbb1bbabc9`
- Path: `studies/multilane-spinor-graph-coprocessor/` (zero collisions with existing `studies/` and `experiments/` entries)
- 12 files, WEIGHTS=0 (no .pt/.pth/.ckpt/.safetensors), zero `__pycache__`

## Verification receipts

- R4 exact verifier in the fresh staged clone, 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): all rc=0, byte-identical stdout SHA-256 `d0c9f1ab761d764072a6282b2a92cf950ecb61ddb22e362352347e51f90188ab` (matches workspace receipt `R4.txt`). Zero bare `assert` in the verifier.
- `sha256sum -c SHA256SUMS` in the staged clone: 11/11 OK. `PREREGISTRATION.json` hash `cc8c1b9e1d71bd8a29b354923694aa4f096052f2282abba12f3f6eae54f77985` matches the preregistered value.
- `results/summary.json` SHA-256 verified identical before/after every post-hoc run (untouched).
- apros gate `verify_apros_gate.py --dupes --strict`: README.md PASS 0/0; staged PR body PASS 0/0; re-fetched live PR body PASS 0/0. Live body ends with `Posted via an automated research workflow on behalf of ahrazzle.`

## NVML telemetry (RTX 3080 Laptop GPU, 8192 MiB)

| Run | Elapsed | Avg power | Energy | Peak VRAM (torch) |
|---|---|---|---|---|
| Preregistered (`train_astra3.py`) | 44.035 s | 20.865 W (single end-sample, labeled "avg" in the harness) | 0.2552 Wh, 501.5 tok/J | 63.7 MiB allocated |
| Post-hoc (`posthoc_ablation.py`, guarded) | 7.973 s | 28.151 W (31 samples @ 0.25 s; min 13.527, max 52.281) | 0.0623 Wh, 5760.5 tok/J | 266.38 MiB allocated / 326.0 MiB reserved |

Post-hoc run: host guard `--exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300`, `pgrep -x lake; pgrep -x leanchecker` empty (guard refused one attempt on a lean conflict; K-06 enforced). GPU after exit: 2 MiB, zero compute apps. Caveat: laptop board-level power, short runs, indicative only.

## Hygiene scan of the staged clone (honest disclosure)

- Zero literal `/home/` or `/Users/` paths; zero secrets; zero `@`-mentions. Confirmed by grep over all 12 files.
- Authored prose (README.md, PR body): zero em dashes, zero internal IDs, zero model/vendor/CLI names (gate-verified 0/0).
- Verbatim artifacts (required unmodified by the strict-preregistration-integrity rule): code docstrings and `PREREGISTRATION.json` contain the project name `ASTRA-3`, host tag `K-06`, `SOP-25` (one comment + one rigor line), and one em dash in the preregistration title; `posthoc_ablation.py`/`run_guarded.sh` docstrings contain the host-guard path under `$HOME/.gemini/...`. These hits are confined to verbatim artifacts whose modification is forbidden by integrity rule 1; they are disclosed here rather than silently claimed as zero. Results JSONs are clean of all patterns.
- Post-hoc attempt log (full transparency): 2 early attempts crashed on script bugs before writing JSON; 1 refused by the guard (lean conflict); 2 wrote JSON with a wrong null-check threshold and a 32-bit NVML struct (both fixed); final attempt is the artifact of record. No results were selected across attempts.

## Key honest findings (details in `ASTRA3_MULTILANE_GPU_REPORT.md`)

- Coprocessor exact (1.0) on all 5 tasks at L=20/40/80; neural cores ~0 on DAG/S5/S4xZ2; copy is a tie; reach is label-saturated (majority-class artifact).
- Router 0.485 sits at its measured 0.50 ceiling (copy/DAG byte-identical inputs + permutation-invariant pooling); typed features raise the ceiling to 0.80 but the protocol reaches only 0.48-0.49.
- `lambda' = 2*lambda + 1` keeps `df_eff` exactly invariant (Fraction + empirical) but does NOT preserve generalization (~20x worse MSE at high SNR); wins only at low SNR + large width. SNR-conditional, not a cure.
- Path-targeted edge-rewiring null drops reach balanced agreement to 0.504-0.506 (chance); order-permutation and distribution-preserving nulls are vacuous at the majority rate.
