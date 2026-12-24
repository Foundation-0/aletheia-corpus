# W19-INTELLECT4-FINISH: Complete Exact-Q Verification & Law-5 Architecture Report for Prime Intellect INTELLECT-4 (LPI-229)

## Context
A prior excavation worker already fetched and staged ALL primary artifacts for Prime Intellect **INTELLECT-4** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/` and drafted `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_intellect4_operators.py` (15 KiB) before hitting a wall-clock timeout right at the finish line.

## Pre-Staged Primary Inputs (All Local, Zero Network Calls Needed!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/config.json`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/ds_v4_flash_base_config.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/README.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/blog.txt`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/intellect4_tech_report.txt` (211 KiB; search/slice cleanly)
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/ds4.cpp` (64 KiB; architecture / kernel reference)
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/intellect4_artifacts/tensor_shapes.json` & `index.json` (inspect via Python script, never dump whole JSON!)
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_intellect4_operators.py` (15 KiB existing draft)
9. Original task requirements: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/PROMPT_W19_INTELLECT4_ARCH.md`

## Mission
1. **Verify & Finalize `scripts/verify_intellect4_operators.py`:**
   - Read and run `scripts/verify_intellect4_operators.py`. Fix any syntax/logic bugs, ensure **0 floats**, **0 bare `assert`s**, pure stdlib `fractions.Fraction`/`int` exact verification of INTELLECT-4's key bare architectural operators (plus exact parameter/byte footprint computed from `tensor_shapes.json` / `config.json` if included, or in a clean check).
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) saving to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w19intellect4_r4/out_{A,B,C}.txt` and verifying identical SHA-256!
2. **Exact Sizing & Quantization Feasibility Verdict:**
   - Compute exact total parameters, active parameters, native checkpoint size, and exact realistic compressed sizes at `4.0 bpw`, `2.5 bpw`, `2.0 bpw`, `1.5 bpw` + KV cache + runtime overhead against:
     - **RTX 3080 (`8 GB VRAM`)**
     - **Apple Silicon M1 Max (`32 GB` and `64 GB` unified memory)**
   - Give an unambiguous GO / NO-GO quant feasibility verdict per hardware target (no hand-waving!).
3. **Law-5 Bare-Operator Extraction & SOP-27 Recursive "Why?" Peel:**
   - Extract EVERY genuinely distinctive architectural innovation in INTELLECT-4 / its DeepSeek-v4 base (`config.json`, `ds4.cpp`, `intellect4_tech_report.txt`, `blog.txt`), such as MoE routing/expert structure, attention variant (MLA / sparse / DSA / indexer / RoPE / QK-norm / gating), residual/hyper-connection/mHC/Manifold-Constrained routing, RL/post-training architecture implications, quantization sensitivity of each block.
   - Strip all branding to exact bare operators (`Law 5 Stage A -> B`), cross-pollinate against our active pillars (`Moissanite-Labs/{quant,interp,train}`, Paper 2 v2 Value-Brake / RMSNorm radial killer, Diffusion Synchronous Scan Cycle + Flow-PLC + `hone`/`verge`), and peel via `SOP-27` (`T1-T4` `CERTIFIED_BEDROCK` vs `FALSE_BEDROCK_SUSPECT`).
4. **Write Deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_INTELLECT4_ARCHITECTURE.md` (zero em dashes `\u2014`!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_INTELLECT4_ARCH.md` (strictly `<= 16` lines: exact parameter count, exact 3080/M1 Max 32G/64G quant verdict, `verify_intellect4_operators.py` PASS/FAIL + 3x SHA-256, top 3-5 bare architectural lessons transferable to our models/diffusion work, and exact artifact paths).

## Hard Constraints
- Zero em dashes (`\u2014`) in any file you write.
- Zero writes to `/tmp`.
- Zero network calls or weight downloads (everything is already in `intellect4_artifacts/`).
- Keep your final stdout reply concise (`<= 10` lines).
