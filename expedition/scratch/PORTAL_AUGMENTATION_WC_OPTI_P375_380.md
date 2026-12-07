### External Portal Augmentation Digest (`P375–P380` — `wc-opti` Highlights)

Three newly audited public artifacts directly reinforce our `wc-opti` v1/v2 roadmap (`OptiEquiv.lean`, Triton/quantization audits, and `P3` `grpo_tree_plan.py`) while keeping `opt-*` `compare.py` parity boundaries intact:

1. **`P375` — Zero-Axiom Quotient Lean Certificates (`colony-technology/httpc`, `MIT`):**
   - [`colony-technology/httpc`](https://github.com/colony-technology/httpc) (`main @ f2daa48bf1`) pairs a verified finite-state bisimulation quotient (`4,160 -> 2,884`, `33,280` edges) with zero-axiom Pure-Lean `Conjugate.lean` (`trace_conjugacy`, `future_equivalence`), `40`-bit binary lifting (`10^12` steps in `13` lookups), and `Spine.lean` `crt12` ($\mathbb{Z}/12 \cong \mathbb{Z}/3 \times \mathbb{Z}/4$).
   - **`wc-opti` Action:** Reuse this zero-axiom quotient-equivariance pattern in `lean/OptiEquiv.lean` (Pure-`Init` Lean `4.36.0`) to certify finite pipeline/state reductions across `arrow_tok_pack.py` and `frozen_bank_v2.py` (while isolating non-commuting crypto/wire state).

2. **`P376` — SM90 Machete / Humming Row-0 Determinism Audit & Read-Only GDN Tree (`ShinMegamiBoson/lookatmyquant` / `Qwen3.5-4B-LookAtMyQuant-Turbo4-3.6GB`, `MIT`):**
   - `Turbo4` (`turbo4-packed-1`, `4.125 bpw` `RHT-128` + `uint4b8`, `gs=128`) combines in-register `warp_hadamard_128`, SM90a Machete + Humming, a live **row-0 batch-independence determinism audit** (`ya1 == ya2 && ya1[0] == yb[0]`), and read-only `S[128,128]` register-resident `GatedDeltaNet` tree verification (`path_write_mask` + `node_anc3`, `1,370.5–1,619.4 tok/s` H100, `100%` bit-exact, `KL=0.02988`).
   - **`wc-opti` Action:** Adopt the lightweight `<100 ms` row-0 determinism startup guard across our Triton/custom kernels, and evaluate the `path_write_mask` + `node_anc3` read-only tree-verification pattern for hybrid-RNN / `GatedDeltaNet` rollout verification (noting `opt-*` model-weight codecs remain locked to HALO `NVFP4`/`MXFP8` `compare.py` parity — no `opt-*` codec swap).

3. **`P379` — `PocketRL` `ActGRA` + Zero-Copy `vLLM` Weight Aliasing Stacking with `P3` (`arXiv:2611.37942v1` / `dualverse-ai/pocketrl`, `Apache-2.0`):**
   - `PocketRL` pairs **ActGRA** (Halko QR activation-fitted gradient subspace `45.5%` vs `7.3%` random retention + Flora momentum transport), packed 4-bit stochastic `RoundingRemainder` (`2.5 B/weight`), and **zero-copy `vLLM` weight aliasing**, cutting 7B RLVR memory by **`84%`** (`113 -> 18 GiB`; `$4.71` on `1x RTX 5090`).
   - **`wc-opti` Action:** Zero-copy rollout/trainer weight aliasing stacks cleanly with `P3` (`src/wc_opti/grpo_tree_plan.py` depth-1 prefix-tree `NodeTable`, `2.40x` prompt-token reduction) for shared RLVR/post-training pipelines, while keeping `opt-*` frozen training codecs untouched.
