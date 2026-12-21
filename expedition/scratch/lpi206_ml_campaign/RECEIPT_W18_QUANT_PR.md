# RECEIPT — W18 QUANT PR: verified circuit-aware quantization suite packaged into Moissanite-Labs/quant
PR: https://github.com/Moissanite-Labs/quant/pull/205 (DRAFT, OPEN) | branch `circuit-aware-swiglu-l27-clipping`
commit_sha: cde130c86c00e170c1b3a73561d3a24b1503285b (author = committer = Ahraz Arifuddin <ahraz.arifuddin@gmail.com>)
files added: `experiments/circuit-aware-swiglu-l27-clipping-2026-12-20/{README.md, run.py, results_complete.json, verify_results.py}` + one row in `experiments/README.md` index
py_compile: PASS (run.py, verify_results.py) | AST bare asserts: 0 | internal IDs: 0 | host paths (/home/): 0 | secrets: 0 | WEIGHTS=0 (no weight/binary files committed)
archived 3x R4 receipts re-verified against scratch artifacts: B runs 9d20e3acdd80... (r1=r2=r3 identical), I runs 7ff0720a025a... (r1=r2=r3 identical), archived merged file 9bc77e74fc76... — all match
committed `results_complete.json`: label-sanitized copy (suite + script name fields only; every measurement and SHA-256 receipt unchanged), sha256 48ab95c0f1b623add09c3106979125112004e0a56db4560f9ae63a2c9d5f313a
3x R4 verifier: `verify_results.py` -> ALL CHECKS PASSED (17 checks) in 0.03 s; byte-identical stdout across `-I -B` / `-I -O -B` / `-I -B -W error`
2^-2b barrier recomputed from committed JSON: ratios 2.352 / 5.703 (B gate/value), 3.098 / 4.850 (I gate/value), all > 2.125 — PASS; 24 in-suite verification diffs all exactly 0.0
repo tests: `make test-3mode` -> R4_3X_ISOLATED_PARITY_PASS=1; `perm/test_permlib.py` -> 43 tests OK; `checks/plan_before_data.py`, `number_trace.py`, `claim_ledger.py` -> all exit 0
self-contained `run.py`: zero scratch imports (passages, 142-prompt arithmetic panel and all helpers inlined); reproduce: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B run.py --model {B,I} --out results_X.json`
PR title + body: 0 internal IDs, 0 host paths — clean
