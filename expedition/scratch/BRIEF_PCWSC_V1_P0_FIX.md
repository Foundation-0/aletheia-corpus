# Worker Brief: `pcwsc-v1-p0-fix` (Scientific Resolution of `P0-1` Target-Cannibalization Obstruction + All 12 P1s in `studies/pc-wsc-v1/`)

**Mission:** Address EVERY confirmed `P0` and `P1` from `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_DEC05.md` (`#7023`) inside `$HOME/Projects/expedition/studies/pc-wsc-v1/` with 100% scientific honesty (NEVER hide or move pre-registered V1 goalposts!) AND prove/test the exact-operator Steelman fix (**Dual-Gram `G_dual = G_benign + λ_tgt G_target` Joint-Nullspace ActGram-EF**)!

**Read First (Bounded `<=120L` slices):**
- `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_DEC05.md` (read ALL confirmed P0/P1 items carefully!)
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/verifier.md`

## Scientific Discipline & Required Closures
1. **HONEST `P0-1` RESOLUTION (Zero Retroactive Editing of V1 Outcome!):**
   - Fix `pcwsc_verify.py` (`:468-482`) so `H1` **explicitly enforces ALL 3 pre-registered dimensions**: `(benign_drift, target_gain, quant_SNR/PPL)`.
   - **Record `A8` (`G_benign`-only `ActGram-EF`) HONESTLY as `H1_V1_FALSIFIED_ON_TARGET_GAIN` (Target-Cannibalization Obstruction):** Explain the exact mathematical cause—weighting `ActGram-EF` solely by $G_{\text{benign}}$ dumps 2-bit quantization residuals into $\ker(G_{\text{benign}})$, which is the EXACT subspace carrying `P_null(M_g ⊙ ΔW)`!
   - **Preregistration Amendment `V1.1` (`A8_dual`, logged cleanly in `PREREG_AMENDMENT_V1_1.md` + `AUDIT_LOG.md`!):**
     - Add **`A8_dual`** using **Dual-Gram Error Feedback $G_{\text{dual}} = G_{\text{benign}} + \lambda_{\text{tgt}} G_{\text{target}}$** (fixed pre-registered $\lambda_{\text{tgt}} = 1.0$, ZERO tuning on eval!) so 2-bit quantization residuals are pushed into the **joint nullspace $\ker(G_{\text{benign}}) \cap \ker(G_{\text{target}})$**!
     - Add Pure-`Init` Lean `4.36.0` theorems in `PCWSCCompositionCert.lean` proving BOTH:
       1. The **Target-Cannibalization Obstruction** (showing $G_{\text{benign}}$-only weighting assigns `0` penalty to quantization noise aligned with $P_{\mathrm{null}} \Delta W$), AND
       2. The **Dual-Gram Joint-Protection Theorem** (exact rational identity decomposing total weighted error under $G_{\text{benign}} + \lambda_{\text{tgt}} G_{\text{target}}$ into benign drift + $\lambda_{\text{tgt}}$ target drift, proving both are bounded simultaneously!).
     - Test **`A8_dual`** across ALL 12 Tier-1 seeds AND live offline `SmolLM2-360M` Tier-2a (`2-bit` and `3-bit`) and report HONESTLY whether `A8_dual` beats `A4` on ALL 3 metrics `(benign_drift, target_gain, PPL/SNR)` simultaneously!

2. **CLOSE ALL 12 CONFIRMED P1s FROM `AUDIT_PCWSC_V1_DEC05.md`:**
   Read every single one of the 12 P1s in `AUDIT_PCWSC_V1_DEC05.md` and close them cleanly:
   - **Fix `A7` confound:** Make `A7` use **unweighted Identity Error Feedback (`G = I`, `Had.16.3 + Identity-EF + Feistel`)** so `A8`/`A8_dual` vs `A7` isolates **Gram weighting ONLY** (not EF vs no-EF!). Report exact `H3` ratio vs `A7` honestly (if `< 1.5x` on Tier 2a MSE while `> 2.0x` on KL, state both honestly and evaluate `KG-2` verbatim without hiding it!).
   - **Fix `H2` (`A4_feistel` vs `A4_rtn`):** Separately report `A4_rtn` and `A4_feistel` with & without `W_white` so `DI-1` is 100% transparent and unambiguous!
   - **Fix `A6` lower MSE & `A5` `q_rand` bit accounting:** Count `q_rand` storage bits honestly (or use seeded PRNG `q_rand` with exact seed bits counted, noting $O(d^2)$ vs $O(d \log d)$ compute cost!) and report `A6` MSE vs target steering trade-off transparently!
   - **Fix `X_eval` BandCert (CRITICAL — A-Priori ONLY!):** Compute `B_cert` strictly **a priori** from compiled layer weight residuals + **`cal`-only** activations/norms (ZERO `X_eval` peeking!). Re-emit `smollm2_360m_cert.lean` and re-verify via `leanchecker --fresh RC=0`! Report exact `100%` (or honest fail count) & actual slack against `eval`!
   - **Fix verifier completeness (`pcwsc_verify.py`):** Check ALL `24/24` Tier-1 certs (not `2/24`!) + ALL `16/16` Tier-2a certs, enforce slack `<= 3.0x` explicitly (remove unused slack vars!), enforce `KG-4 @ 2b` & `3b` explicitly, enforce `target_gain` explicitly!
   - **Fix `W_white` / `rho*` / `N_cal < 8K` scope clarity:** Document exact `W_white`, `rho*`, and `N_cal` parameters verbatim in `STAGE1_REPORT.md` & `STAGE1_VERDICT.json`.
   - **Fix CPU RSS (`< 2.5 GiB`):** Stream/release intermediate tensors (`with torch.no_grad():`, `del`, `gc.collect()`) inside `pcwsc_real_model.py` (wrapped cleanly with `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`!) so peak RSS stays well below `2.5 GiB` (vs `4094 MiB`)!
   - **Fix `ISSUE` / repo preregistration lock SHA-256 mismatch (`1a9650 != 624450`):** Verify why the repo JSON hash differed (stripped internal IDs vs study JSON) and document BOTH hashes cleanly in `STAGE1_VERDICT.json` + `PCWSC_V1_ENGINE_RECEIPT.md` (do NOT overwrite locked `prereg_pcwsc_v1.json`; log Amendment `V1.1` as a separate immutable file!).

## Verification & Hygiene Gates
- **NEVER run unbounded `grep -R`**.
- Isolated `lake build` (`0` warnings) + live `#print axioms` (`literal []`) + `$HOME/.local/bin/leanchecker --fresh RC=0` on BOTH `PCWSCCompositionCert.lean` and re-emitted `smollm2_360m_cert.lean` (`0 .lake/` left behind!).
- C11 `-O2 -Wall -Wextra -Werror -pedantic-errors` + ASan/UBSan (`RC=0`, `0 B` err, `ELF=0`).
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, bit-exact JSON, `--check` PASS, full UT + R5 mutants covering ALL closed P0/P1 regressions!).
- `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/studies/pc-wsc-v1" --safety-scan --include-host-hygiene` (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`).
- Update `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md` and append Amendment `V1.1` SHA-256 to `verification/AUDIT_LOG.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, honest `V1` vs `V1.1 (A8_dual)` outcomes across Tier 1 & Tier 2a (`benign_drift`, `target_gain`, `PPL`, a-priori cert slack, peak RSS), closure of `P0-1` + all `12` P1s, Lean `leanchecker --fresh RC=0` count, `3x -I` + `audit-check`, SHA-256s, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
