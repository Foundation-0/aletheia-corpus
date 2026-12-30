# STATUS: SHIPPED

- PR: https://github.com/Moissanite-Labs/kernels/pull/83 (OPEN, MERGEABLE)
- Commit: 8fbc4cd12c50cf695c621f8eb2514efd2983a41b (branch `fix/lut4-decode-fiber-invariance`)
- Author/Committer: shahid arifuddin <shahid@askaconsult.com>, zero `Co-Authored-By`
- Files (4): `.github/workflows/ci.yml`, `lut4_decode/gemma4_lut4.py`, `lut4_decode/runtime.py`, `tests/test_decode_fiber_invariance.py`
- CI: 27/27 checks pass (`lut4-decode-cpu`, `cpu-build-and-hygiene`, CodeQL, Analyze actions/python, all verify jobs)
- Blinded audits: CPU Gates 1/2/5/6 PASS, 30/30 CPU; host-GPU `# VERDICT: PASS`, 58/58 pytest (30 CPU + 28 CUDA, `max_abs_diff == 0.0`, `nvidia-smi 2 MiB`)
- Input SHA-256 verified: `patch.diff` `1c6d2be8f014e44265237a4d080827cdaf0e36dbf750757003827110d1c5bec9`, `pr_body.md` `22d3095fcc1fdbaaae4d080e0e0cf482c5635c73c6bfcb78fb767bd73f730c6e`
- `apros --dupes --strict`: supplied PR body `0/0`, live PR body `0/0`, ping-pong draft `0/0`, live comment `0/0`
- M1 Max ping-pong comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8173642008 (14 lines, verified open issue #52)
- Cleanup: `ship_work/` deleted; `cartography/UPSTREAM_PR_QUEUE.md` updated (section K)
