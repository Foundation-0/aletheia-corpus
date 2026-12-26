# Task: Ledger Sync (`LPI-325c`, `LPI-325d`, `LPI-327`) + Collaborator Share to `mpai17/ankhdjet#1`

Execute both deliverables cleanly, verify fail-closed, and write a compact `<=25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_ANKHDJET_SHARE_AND_LEDGERS.md`

---

## Deliverable 1: Disk-Backed Ledger & Claim-Ledger Updates
Read the compact receipts first (do NOT read huge logs):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI325C_GPU_V3.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI325D_GPU_V4.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI327_DIFFUSION_CONVERGENCE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V3.md`

1. **Claim Ledger (`cartography/claim_ledger.sqlite`):**
   Use `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/claim_ledger.py` (inspect `--help` first) to upsert honest entries for:
   - `LPI-325c` (GPU V3 Real Qwen2.5-1.5B + Synthetic `4096^2`: synthetic `9.633x / 7.924x / 4.787x` & EDP `13.962x` PASS; real Qwen `0/100` anti-null inversion `DECOY_FAILED` caused by uncalibrated `z_max` on dead L6 + unfused small matrices; `24/24` faults PASS; peel verified `T*` inversion).
   - `LPI-325d` (GPU V4 Real 196-matrix Qwen2.5-1.5B `W4A16_g128` + SwiGLU `down_proj`: `17.94` Full, `20.29` Normal / `23.64` Cool vs `3,152.68` / `7,661.72` Shuffled Null `100/100` raw+KL+T* wins, `p_Holm=0.059406=6/101` power-floor; real projection speed `1.871x / 1.250x / 1.122x` & EDP `3.576x / 1.590x / 1.297x`; `B=1` core `2.035x` -> `0.638x` incl. routing; batch union `90.84%` at `B=8` / `99.77%` at `B=32`; PTQ ternary `10,561.77` PPL collapse; `33/33` faults PASS; overall locked gate verdict `FAIL` -> record honestly).
   - `LPI-327` (`Moissanite-Labs/diffusion` exact-operator convergence: `PARTIAL / SHARP SEPARATION`; `32761/20736` D4 Gaussian Schur + `136/136` DDPM + `1/2` sharp PSD repair + `D7 TV=1/2` PASS; `open-dcoder-0.5B` L0 exact cache `0.0` drift vs L12 deep KV reuse FALSIFIED; `11/11` faults caught; 4x R4 byte-identical `18e1aa6db0fd`).
   Run `claim_ledger.py summary` and capture exact counts.

2. **Living PI Ledgers (`cartography/PI_IDEAS_LEDGER.md`, `cartography/PI_INBOX.jsonl`, `cartography/EXPERIMENTATION_QUEUE.md`):**
   - Update `LPI-325c`, `LPI-325d`, and `LPI-327` statuses/results cleanly (keep `EXPERIMENTATION_QUEUE.md` `<=25` open WIP; archive/close completed rows if needed so cap stays `<=25`).
   - Append concise JSONL event lines to `cartography/PI_INBOX.jsonl` (valid single-line JSON, preserve existing entries).
   - Do NOT touch `AGENTS.md`, `SKILL.md`, or `publish/aletheia-corpus`.

---

## Deliverable 2: Collaborator Update Comment on `mpai17/ankhdjet#1`
Raz explicitly authorized sharing our verified findings back to collaborator repo `mpai17/ankhdjet`.

1. **MANDATORY `apros` Skill Load:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting the comment.
2. Read the existing thread on `mpai17/ankhdjet#1` (`gh issue view 1 --repo mpai17/ankhdjet --comments`) so our follow-up builds naturally on what was already posted, with zero repetition and zero spam.
3. Draft a concise, deeply technical collaborator update saved to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ankhdjet_comment_draft.md` covering our new verified RTX 3080 (`sm_86`) real-LLM results directly relevant to a passive-bulk + active-context-layer architecture:
   - **Real 28-layer, 196-matrix `Qwen2.5-1.5B` (`W4A16_g128` + sparse SwiGLU `down_proj`):** Dense FP16 `15.30` PPL -> `W4` Full `17.94` -> `35%` Active Normal `20.29` (`KL 0.1115`, `T* 20.26` vs `3,152.68` shuffled-null mean, `100/100` sweeps) -> `25%` Active Cool `23.64` (`T* 23.58` vs `7,661.72` shuffled-null mean, `100/100` sweeps). End-to-end projection speedups across all 196 matrices hit `1.871x / 1.250x / 1.122x` (`B=1/8/32`) with estimated EDP gains `3.58x / 1.59x / 1.30x` (synthetic `4096^2` kernel reached `9.63x` / `13.96x` EDP).
   - **PTQ Ternary Boundary:** Post-training Hadamard diagonal-Hessian `1.58`-bit ternarization of the same FP16 weights collapsed to `10,561.77` PPL (`KL 6.53`), confirming that passive ternary bulk hardware needs QAT/BitNet-native weights (or `W4A16` fallback for standard pretrained checkpoints) rather than zero-QAT PTQ.
   - **Two Hardware-Architecture Bottlenecks Measured Live on `sm_86`:**
     1. *Routing tax vs fused epilogue:* at `B=1`, the sparse `down_proj` core ran `2.035x` faster in isolation, but fell to `0.638x` when unfused top-k routing was included. Dynamic gating has to be fused into the upstream activation epilogue (or driven via an asynchronous telemetry path; our Schmitt-hysteresis telemetry controller gave zero single-tick chatter and `<0.041%` read overhead).
     2. *Batch-union saturation:* across tokens in a batch, active-neuron union hit `90.84%` at `B=8` and `99.77%` at `B=32`, squeezing dynamic per-token sparsity mainly into `B=1` decode unless routing is shared at block/expert granularity.
   - **Paired-RoPE Hermitian lift (`Moissanite-Labs/weft#529`):** verified `100%` exact XOR parity with RoPE active (`160/160` live GPU parity, `2.22e-16` max float drift) for any future rotational positional encoding tests.
   - Ask briefly whether `ankhdjet`'s current layout/flow targets `B=1` decode first and whether QAT-trained ternary weights are already in the pipeline (noting we have not installed `ngspice`/`openroad` locally yet for transistor-level corner checks).
4. **STRICT `apros` GATE (FAIL-CLOSED):**
   - ZERO internal IDs (`LPI-*`, `KG-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `#82xx`).
   - ZERO `/home/` host paths, ZERO model/vendor/CLI names, ZERO em dashes (`—`) or en dashes (`–`), ZERO `@`-mentions, ZERO hype/fluff.
   - Run `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ankhdjet_comment_draft.md` and fix until `exit 0`.
5. Post via `gh issue comment 1 --repo mpai17/ankhdjet --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ankhdjet_comment_draft.md`, capture live URL, re-fetch the posted comment body via `gh api`, and re-run `verify_apros_gate.py --dupes` on the fetched live text (`exit 0`).

Write the compact receipt (`<=25L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_ANKHDJET_SHARE_AND_LEDGERS.md` with exact comment URL, gate exit codes, claim ledger counts, and open queue count.
