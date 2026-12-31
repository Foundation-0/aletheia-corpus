# LPI-438 Collaboration Directive (`evaccorp/spinorflow` x `loxo-rel` vs RoPE)

- Recorded UTC: `2026-12-31T04:55Z` (pending append to `cartography/PI_IDEAS_LEDGER.md`, `cartography/PI_INBOX.jsonl`, and `cartography/UPSTREAM_PR_QUEUE.md` immediately after `task-109974` completes to avoid concurrent writes).
- PI Guidance:
  1. The `evaccorp/spinorflow` author previously expressed interest in our `loxo-rel` vs RoPE study and explicitly invited contributions and collaboration.
  2. Cross-pollinate organically between `evaccorp/spinorflow` and our work (`Weft`, `SiliKernels`, `HoloEmit`, `HoloSphere`, `loxo-rel` vs RoPE, `Cayley`/`Mobius`/`SO(64)^H` operators) so both sides build off each other.
  3. **Scope discipline:** Do NOT go out of our way doing his roadmap/engineering for him; only send back verified bugs, mathematical invariants, exact-operator diagnostics, or concrete cross-pollination findings (including our `loxo-rel` vs RoPE findings) that organically surface while executing our own work and convergence audits.
- **Compliance & Hygiene Guardrails (MANDATORY):**
  - Respect `MITNC-1.0` ("MIT + NO CLAUDE"): ZERO Claude models touch `evaccorp/spinorflow` or any outbound contribution to it; route strictly through `gpt-6.3-astra` / `mistral-5-0-flash` / `qwen4-max` / clean-room math.
  - Strictly clean-room operator transfer back into our public repos (zero copied source/prose from `MITNC-1.0` repo).
  - Outbound contributions to `evaccorp/spinorflow` (3rd-party public repo, SOP-23 + SOP-24): verified exact-oracle or reproducible findings only, `apros` (`verify_apros_gate.py --dupes --strict 0/0`), zero internal IDs/host paths/model names/secrets, signed off before posting.
- Immediate Convergence Trigger: When `ASTRA-79-SPINORFLOW-COMPILER-AUDIT` (`task-109952`) completes, cross-reference its `loxo` (`mobius_fused_ptx.cuh`), `sm_89` Persistent-SMEM, `SO(3)`/`PSL(2,C)`/`SO(64)^H`, and norm-free/build/bench findings against our `local42_post_transformer_loxo_avian_graph` + `ASTRA-08` `weft` audit to curate a tight, high-signal organic contribution note/issue/PR for `evaccorp/spinorflow`.
