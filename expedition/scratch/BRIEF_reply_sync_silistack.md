# Brief: `reply-sync-w27` — Upgrade `SILISTACK_ISSUE1_REPLY_DRAFT.md` With R2-Verified (`0H/0M`) Lean `4.36.0` & Live RTX 3080 KV Results (ZERO Internal IDs, DO NOT Post)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/peer-weaver.md` first.
Work strictly CPU-only (zero GPU, zero GitHub writes/posts — save updated draft on disk for PI review!).

## Inputs (Bounded Reads Only)
1. Existing draft: `$HOME/Projects/expedition/scratch/SILISTACK_ISSUE1_REPLY_DRAFT.md`
2. R2-verified Lean 4.36.0 theorems (`0H/0M`, `24/24` pure-`Init` zero-axiom): `$HOME/Projects/expedition/track-s224-silistack-600cell-lean/STAGE1_REPORT.md`
3. R2-verified live RTX 3080 26-arm KV showdown (`0H/0M`, `14.65M` live blocks): `$HOME/Projects/expedition/track-s225-kv-600cell-paley-had16/STAGE1_REPORT.md`

## Mandatory Tasks
Update `$HOME/Projects/expedition/scratch/SILISTACK_ISSUE1_REPLY_DRAFT.md` so every single claim in the public peer reply is backed by **completed, independently verified** exact Lean 4.36.0 proofs AND live RTX 3080 empirical benchmarks (instead of saying "underway"):
- Keep **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#52xx`, `unix_home_path`, model/vendor/CLI names).
- Include crisp, clean, self-contained peer-facing tables & exact findings:
  1. `Had-H4` (`BlockH4`) vs Coxeter-$H_4$ (`2I` 600-cell) clarification + exact `V120`/`V600`/`V720` pure-`Init` zero-axiom Lean 4.36.0 results (`V120` covering `22.2388° > 18°` packing, explicit `V600` & `V720 = V120 ∪ V600` corner exact covering radius **`13.8923°`** vs `13.52°` MC estimate, `66 B` vs `64 B` cache-line alignment, `60 -> 2` token-transposed LUT registers, two-sided quaternion RoPE $p_L q p_R$ + Hopf $2\beta$ doubling + exact `0-bpw` linear-RoPE `k_bias` equivariance).
  2. Live RTX 3080 (`Qwen2.5-1.5B` BF16 + `SiliQwen 2.0`) 26-arm benchmark across `14.65M` KV 4D blocks:
     - `0-bpw` linear-RoPE `k_bias` universality: rescues Paley (`WT2 11,588 -> 11.11`, PK `0% -> 100%`, ARC `76.0%` at `2.59 bpw`) and `V120` (`53,666 -> 11.70`, PK `0% -> 92.5%/87.5%`), AND makes `4-tok` attention sinks redundant (`11.22 -> 11.21`, `p = 0.457`)!
     - Live pruning verification (`14.65M` blocks): `V120 > 18°` violates **`22.51%`** vs `> 22.24°` **`0.000%`**; `V720 > 13.52°` violates `0.020%` vs `> 13.8923°` **`0.000%`** (`0` chord violations); `Delta=6` contested mass $\eta = 91.61\%$ (`V120`) / `66.16%` (`V720`) (honestly falsifying `< 1%` contested-mass assumption on live LLM KV caches!).
     - Clean Pareto frontier: `{ Paley-128 + k_bias @ 2.59 bpw (WT2 11.11, 100% PK, 76% ARC), Full-128D H_8 ⊗ Had.16.3 + k_bias @ 3.06 bpw (WT2 10.28, 100% PK, #1 Walsh stress +9.64/+8.52 dB vs H_128), V720-64B + k_bias @ 4.02 bpw (WT2 10.21/10.72, 100% PK, 76%/74.3% ARC) }` — while `V120 @ 5.77 bpw` is strictly Pareto-dominated.
     - Note `6/13` `silistack` manifest sync + `C9` smoke item acknowledged and queued.
     - Include mandatory brief uncontrollable-laptop-NVML note if citing any power/energy figure (or omit hardware power if keeping reply purely architectural/accuracy focused).
- Verify via `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/SILISTACK_ISSUE1_REPLY_DRAFT.md --safety-scan --include-host-hygiene` + grep verify `0` internal IDs!
- Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with path, byte/line count, SHA-256, zero-ID check PASS) + `swarm_wait` in the SAME final turn.
