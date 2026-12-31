You are `@workload-eval` in `cayley-fabric-swarm` (`@lead`, `@math-cert`, `@collective-sched`, `@workload-eval`) working inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work`.

## Mission (`Moissanite-Labs/train#8` + Adversarial QA + Zero-Shared-Code Verifier, Mutation Suite & 3x R4 Harness)
1. Read `sources/issues/moissanite-labs_train_8.md` and `sources/issues/siliconcordat_loom_15.md`. Wait for / follow `@lead`'s locked `INTERFACE_CONTRACT.md` and coordinate with all 3 teammates.
2. **Your Ownership:**
   - `cayley_fabric/workloads.py` (deterministic workload trace generator + compute-overlap / bubble model for `train#8`)
   - `cayley_fabric/verify_fabric.py` (independent zero-shared-code verifier)
   - `cayley_fabric/mutate_fabric.py` (in-memory mutation suite, `0` temp files / `0` source mutation, `>=50` mutants, `0` survivors, `0` misattributed)
   - `cayley_fabric/run_r4.py` (`--write` / `--check`, `3x R4` byte-identical parity `-I -B`, `-I -O -B`, `-I -B -W error`, CLI exit-2 probes, AST hygiene lint, `SHA256SUMS.txt` & `R4_RECEIPT.json`).
3. **Mandatory Workload Suite (`workloads.py`, per `train#8`):**
   - Generate deterministic, realistic synthetic communication traces across **4 representative AI workloads** (for `N=432` and at least one smaller scale e.g. `N=36` or `N=72`/`N=108` from `#478`):
     1. **TP (Tensor Parallel):** high-frequency small/medium `AllReduce` / `RS+AG` inside low-latency subgroups, sensitive to latency & diameter.
     2. **CP (Context Parallel):** Ring / `AllGather` KV-exchange over long sequences, sensitive to bisection & bandwidth.
     3. **MoE (Mixture-of-Experts `AllToAll`):** BOTH uniform AND Zipf/skewed hot-expert routing (testing congestion & p99 tail latency!).
     4. **DP / ES (Data-Parallel / Evolutionary-Strategies Gradient/Seed Sync):** bulk `AllReduce` overlapped with backward compute (testing whether communication savings survive compute overlap in E2E step time!).
   - Include negative/null controls: compute-bound step (0% comm gain possible -> verifies E2E simulator cannot hallucinate speedups) and permutation-scrambled node mapping (checks whether Cayley vertex-transitivity makes placement invariant vs Torus locality sensitivity!).
4. **Adversarial Audit Role (CRITICAL):**
   - Actively attack your teammates' code BEFORE freezing! Check for:
     - Unfair port/cable counting (6 unidirectional cables vs 3 full-duplex links — verify matched TX/RX SerDes lanes and matched cable/switch-radix budgets in both chiplet and rack models!).
     - Hidden deadlocks or missing CDG edges in `@collective-sched`'s routing (inject synthetic cyclic routes to prove `certify_cdg_acyclic` rejects them!).
     - Miscomputed `775.5` vs `1151.5` peak arc loads or silent float drift in `@math-cert`'s certificates.
     - Queueing / energy accounting bugs, negative latency, or p99 tail regressions hidden by mean latency in `@lead`'s simulator.
   - Report concrete failing minimal counterexamples with exact hashes to `@lead` on the board; re-verify after fixes; then build `verify_fabric.py`, `mutate_fabric.py`, and `run_r4.py` and seal all receipts!
   - Strict hygiene: `0` bare `assert`, `0` `/home/` paths, `0` internal IDs or model names, `0` `__pycache__`.
