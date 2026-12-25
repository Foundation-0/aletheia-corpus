# Task: Wave-2 Cutting-Edge Laptop Model Feasibility Scout + Breakthrough Tracker Update (`LPI-339b`)

CPU-only task. Do NOT touch the GPU, `heavy_model_loader.lock`, or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/`.

## Mandatory Pre-Read
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` before writing ANY GitHub comment. Every GitHub comment MUST pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`), contain zero internal tracking IDs (`LPI-*`, `KG-*`, `SOP-*`, `CS-*`, `Track S*`, `#8xxx`), zero `/home/<user>` paths, zero secrets, and end with `> Automated posting by agentic team with human oversight.`.

## Part 1 — Exact Open-Weight & `8 GiB` Laptop Fit Audit for Wave 2 (`$0.00`)
Using `hf` CLI / public HF API (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `curl` against `https://huggingface.co/api/...` — public endpoints only, NO downloading weight files!), inspect the EXACT live Hugging Face availability, license, parameter count, architecture (attention/MoE/loop/MLP activation/sparsity/KV cache size), and `8 GiB` RTX 3080 Laptop + `31 GiB` RAM fit (W4A16 / mixed W4+W8 / sub-2-bit SiliQuant / CPU+GPU hybrid) for Raz's exact Wave-2 candidates:
1. **Gemma 4** (all open official variants: e.g. `google/gemma-4-*` — E2B, E4B, 26B-A4B, 31B, etc.)
2. **Inkling-2-Mini** (e.g. `thinkingmachines/*` or official HF repo — exact param count, MoE/loop structure, license)
3. **Mistral 5 Nano** (check `mistralai/*` on HF — does an open-weight Mistral 5 Nano exist yet, exact license & params, or API-only?)
4. **Muse Glimmer** (check `meta-llama/*` or `facebook/*` or `meta/*` on HF — does open-weight Muse Glimmer exist yet, exact license & params, or API-only?)
5. Any OTHER truly bleeding-edge open-weight <=30B model released in late 2026 (`Nov-Dec 2026`) with permissive license & novel architecture (SSM/hybrid/looped/sparse/MoE) that fits on an `8 GiB` laptop GPU (`<= 6 GiB` quantized or hybrid RAM+VRAM). Keep it tight: max 2 bonus candidates if genuinely frontier!

For every candidate that HAS open weights, read ONLY its `config.json` and `model.safetensors.index.json` (metadata ONLY — ZERO `.safetensors` downloads!) and compute:
- Exact parameter count, active params/tok, layer map, KV bytes/tok at 8K context, estimated W4A16 & sub-2-bit SiliQuant VRAM footprint, and which Dory 2.0 / `CrystalSpec v7` operators port directly (`sm_86` W4/W8 GEMV, exact `relu^2` / sparse activation skipping, SuffixAutomaton / self-spec, `uniq_top6` outlier pinning).
- Rank Wave-2 candidates by `(frontier capability x laptop native fit x technique synergy x permissive license)`.

Write this structured report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WAVE2_LAPTOP_CANDIDATES_AUDIT.md`

## Part 2 — Update Open Breakthrough Tracker Issues (`SOP-15`)
1. Check open Breakthrough Tracker issues on `Foundation-0/f0` and `Moissanite-Labs` repos (`gh issue list -R Foundation-0/f0 --state open --limit 10` and `gh issue list -R Moissanite-Labs/quant --state open --limit 5` / `gh issue list -R Moissanite-Labs/kernels --state open --limit 5`).
2. Post ONE concise, clean `apros`-verified update comment on the active `Foundation-0/f0` Breakthrough Tracker (if open) covering:
   - `Foundation-0/math0#326` (EIM-1 & Daughter mathematical patterns post + 39 Lean 4 theorems + 23 inline interactive diagrams across all 5 posts)
   - `Moissanite-Labs/kernels#42` (clean-room `sm_86` W4A16 GEMV at `369.2 GB/s` / `96.1%` peak + `13.98 ms` 124L CUDA Graph + `10.1 us` lossless SuffixAutomaton draft)
   - `Moissanite-Labs/quant#213` (Dory 2.0 4B standalone `auto_map` `<=1.43e-5` parity + `2.84 GiB` streaming W4A16/W8A16 native on `8 GiB` RTX 3080 at `k=4` WT2 `1.0130x`, C4 `1.0005x`, Math `0.9986x`, `90.04%` `relu^2` zeros, `L10.down_proj` `2,838.7x` outlier uniqueness, plus honest negative results on zero-train linear KV maps and 1-bit sign exit).
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on the comment text BEFORE posting (`exit 0` required!).

## Receipt
Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WAVE2_SCOUT_AND_TRACKER_RECEIPT.md` with exact ranked Wave-2 table, checked HF repos/licenses, and exact Breakthrough Tracker comment URL(s) + `verify_apros_gate.py` result.
