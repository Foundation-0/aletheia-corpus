Execute Track 5 of `LPI-206`: **Live `$0.00` Cloud Credits & White Circle Hackathon Compute Audit + Prior HF Flagship Baseline Table + Dollar-Exact Flagship Launch Plan + `SOP-26` Ledger Update!**

STRICT RULES:
- **ZERO paid spend (`$0.00` read-only checks ONLY!)** and **NEVER print, copy, or log ANY API key, token, secret, or credential file contents from `chabi/*` or `.env`!**
- ZERO Claude models!

Steps:
1. **Live `$0.00` Credit & White Circle Hackathon Inventory:**
   - Read `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (scan all sections, especially any White Circle hackathon credits, Baseten, Hugging Face Jobs, Nebius AI Cloud B300 + Token Factory, NVIDIA Brev, Daytona, Modal, RunPod, Lambda, etc.!) AND grep `cartography/` and `scratch/` for `"white circle"|"whitecircle"|"hackathon"|"credit"` (`rg -i`) to make sure we haven't missed ANY hackathon compute grant!
   - Run `$0.00` read-only CLI checks where available (e.g., `hf whoami`, `hf jobs ps` / `modal billing report` if configured, checking ONLY active job status / remaining balances — NEVER launch any job or spend `$0.01`, NEVER dump secrets!).
   - Produce an exact **Remaining Compute & White Circle Credits Matrix** (Provider | Remaining `$` | GPU/CPU Tier | Best Flagship Fit | Expiry / Rules).
2. **Prior `ahrazzle/...` HF Flagship Baseline Inventory (What We Must Blow Out of the Water!):**
   - Inspect the top 8–10 existing model cards / receipts in `$HOME/hf-releases/` (e.g., `SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`, `SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw`, `SiliQwen-4-35B-A3B-8GB-B2-Pro`, `Inkling-2-Mini-Siliquant-A16-H1`, `Hone-0-v2-600Cell-Muon-125M`, `Hone-X-v3-50M-Byte`, `Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit`, plus any Muse Glimmer entries in `~/.cache/huggingface/hub/` or `hf-releases/`!).
   - Build a clean baseline table: Model | Params | Method | bpw | WT2 PPL / KL / Eval Score | Tok/s | Known Limitation to Beat!
3. **Dollar-Exact Flagship Campaign Budget (Mapping Remaining Credits → 3–4 Next-Gen HF Releases):**
   - Map our exact remaining cloud credits (HF Jobs `~$121`, Baseten `~$100`, Nebius `$25` B300 + `~$118` TF, Brev `~$14`, Daytona `~$300` CPU) to concrete flagship model builds (e.g., **Flagship 1:** `Muse-Glimmer-1.5` Dyadic-PC-WSC-Schur + DFlash; **Flagship 2:** `Inkling-2-Mini` Loop-Core Specialized + `REINFORCE-K`-Band Post-Training; **Flagship 3:** `Hone-HoloLoop-v3` From-Scratch `FERN`+`CAT(0)`+`Muon` small flagship; **Flagship 4:** Interpretability Tomography Dataset/Toolkit on HF!) with exact GPU-hour estimates, dollar caps, and kill gates!
4. **Ledger Hygiene (`SOP-12` + `SOP-26`):**
   - Append **`LPI-206`** (including the `SOP-26` anti-stall systemic diagnosis, Option A active auto-dispatch fix, and Options B & C alternates) cleanly into `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`!
5. Write:
   - `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T5_CREDITS_AND_FLAGSHIP_PLAN.md`
   - `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T5.md` (`<=30` lines with exact remaining credit totals, White Circle hackathon status, baseline table, and exact budget allocation!).
