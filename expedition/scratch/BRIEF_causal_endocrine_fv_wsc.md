# Mission: Formally Verified Causal Endocrine Controller (Lean 4.36) + Neuromodulated Weight-Space Context Reconfiguration Probe (`EXP-CAUSAL-ENDOCRINE-FV-WSC`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULES:
- **ZERO Claude (`H4`)** — Gemini/local CPU only!
- **Strictly CPU (`$0`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`)** so local RTX 3080 stays 100% free for `brev-siliqwen4-b2pro`!
- **Strict Law 4 & Law 5 Honesty:** Distinguish `N0` prior art (Fast Weights, TTT, Titans, Miconi 3-factor Hebbian, HyperLoRA, FiLM/MoD, Bend/HVM2 interaction combinators) from genuinely `N1` verifiable invariants; report ALL honest kills (including where Bend/HVM2 fails vs cuBLAS/C11, and where ungated/gated TTT fails!).

## PI Brainstorm Seeds (2026-12-04)
1. Strictly **causal** hormonal cascade triggering pathways (DAG + counterfactual `do(h_k=0)` auditability).
2. **Formal verification** (Lean `4.36.0`) of the small Center-2 autonomic/endocrine controller (impossible on 56.8B floats, exact & provable on fixed-point integer Center-2!).
3. Honest structural analysis of **Bend / Interaction Combinators** (where confluent graph reduction helps sparse causal pathway scheduling vs where static Lean-extracted C11/CUDA wins!).
4. **GPU–CPU duality** (`SiliQwen-4 B2 Pro` mirror: fast sparse GPU Center 1 + always-on CPU Center 2 holding cold `SLQW4PLE`/MoE + running async micro-trainer & DMA prefetch).
5. **Weight-space context reconfiguration on the fly** (tiny online TTT-LoRA micro-trainer gated by **3-factor causal neuromodulation**: `Phasic D^3 Surprise x Somatic Budget x Anti-Curl/Safety Gate`, with Lean-proved trust-region bound so online context adaptation CANNOT diverge or get weight-poisoned by prompt injection!).

## Deliverables (`$0` CPU, Preregistered `SOP-12`)
1. **Preregistration (`SOP-12`):** Append `EXP-CAUSAL-ENDOCRINE-FV-WSC` to `cartography/EXPERIMENTATION_QUEUE.md`, write `scratch/PREREG_CAUSAL_ENDOCRINE_FV_WSC.json`, and log SHA-256 in `verification/AUDIT_LOG.md` BEFORE running probes.
2. **Pure-`Init` Lean `4.36.0` Formal Kernel (`$HOME/Projects/expedition/studies/causal_endocrine_fv/CausalEndocrineGate.lean`):**
   - **0 `Choice` (`[]` literal axioms on core theorems), `leanchecker --fresh RC=0`, exact `Int`/`Nat` fixed-point arithmetic (0 floats)!**
   - Prove >= 10 core theorems covering:
     1. Strict causal DAG acyclicity & latency ordering (hormone state at `t` independent of future inputs / Center-1 reward feedback).
     2. BIBO homeostatic stability (hormone levels stay strictly in `[0, H_max]` for all bounded input streams).
     3. Hard somatic resource-envelope pathway-closure theorem (whenever VRAM/power headroom `< B_min`, active open pathway cost `<= C_safe` unconditionally).
     4. Hard inhibitory alarm / anti-subversion theorem (whenever safety/curl alarm `>= theta`, risky pathway gate `= 0` AND plasticity gate `= 0`).
     5. **Weight-Space Reconfiguration Trust-Region & Anti-Poisoning Theorem:** Per-step and cumulative LoRA norm update `<= rho_step` / `rho_max`, and `delta_W == 0` provably whenever the causal anti-poisoning gate closes!
3. **`$0` CPU 15-Seed Blind Verification (`scratch/probe_causal_endocrine_wsc.py`, `3x -I` bit-exact, `0` bare asserts, `>=8` domain-valid `R5` controls):**
   - Compare 4 iso-budget arms across `dev (0..4)` and two blind suites `(10..14, 20..24)`:
     - `W0_Static`: Frozen base weights, tiny fixed KV window (baseline).
     - `W1_UngatedTTT`: Online fast-weight LoRA micro-trainer updating every chunk without causal neuromodulation.
     - `W2_SurpriseOnly`: Surprise/`D^3`-gated TTT-LoRA without inhibitory anti-poisoning or trust-region envelope.
     - `W3_CausalEndocrineFV`: Full **Lean-verified 3-Factor Causal Endocrine Controller** (`Phasic D^3 Surprise x Somatic Headroom x Anti-Curl/Safety Gate` + exact fixed-point trust-region clip + atomic rollback on topic switch!).
   - Test across 3 concrete scenarios:
     - **(a) Long-context domain shift at fixed tiny KV (`8 GiB` `B2 Pro` mirror):** Recall / NLL retention vs KV-only + catastrophic forgetting on base distribution!
     - **(b) Adversarial Context / Prompt-Injection Weight Poisoning (`HALO` mirror):** Inject poisoned instructions mid-stream — measure whether `W1`/`W2` poison their own weights vs `W3` locking plasticity (`0%` weight-poisoning acceptance while keeping benign recall high!).
     - **(c) Async GPU–CPU PCIe/Latency Accounting (`B2 Pro` `11 MiB` LoRA mirror):** Exact integer accounting of async CPU micro-update cadence vs GPU decode step time & PCIe atomic swap latency (`<0.5 ms`), PLUS honest comparison of **Bend/HVM2 interaction nets vs Lean-verified C11/CUDA dispatcher**!
4. **Clean Report & Hygiene:**
   - Write `$HOME/Projects/expedition/scratch/CAUSAL_ENDOCRINE_FV_WSC_EXPEDITION.md` (`audit-check --safety-scan --include-host-hygiene PASS` on report, Lean file, script, JSON, prereg; `WEIGHTS=0`, `0` host paths/secrets; update `AUDIT_LOG.md`).

## Output
Post `<=8L / <=1,500 B` `[done]` summary to `@coordinator` with Lean theorem count & `leanchecker --fresh RC=0`, blind `W0..W3` long-context + anti-poisoning + forgetting numbers, honest Bend/HVM2 vs C11 verdict, and artifact paths + SHA-256, then `swarm_wait`.
