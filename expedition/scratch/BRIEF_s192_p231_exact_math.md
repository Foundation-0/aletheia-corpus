# Worker Brief: `s192-p231-exact-math` — Track S192 (`EXP-Q84c`: Portals 231–233 `ultrametrica` + `kenwu-lab` `morse-link-2adic-conjecture` + `openai/math` `oaM` $\underline{R}(T_n) \ge n^{9/4}$ Closing `W12-OBS-3`)

## Mission & Strict Resource Constraints
- **CPU-ONLY PURE EXACT MATHEMATICS & VERIFICATION TRACK.**
- **NEVER touch GPU, CUDA, PyTorch, Hugging Face models, `epistemic_rag.sqlite`, or `track-s190-cellular-es-actquant/`** (`s190-cellular-es-gpu` holds the RTX 3080 single-loader lock!). Keep RAM `< 512 MiB`.
- **ZERO CLAUDE RULE:** Do NOT invoke `claude` anywhere. Use Python `int`/`fractions.Fraction`/`math.isqrt`, Lean 4 (if installed), and `aletheia` CLI only.
- **Zero `unix_home_path` leaks:** Use `$HOME` or relative paths everywhere.

## Portals & Local Context to Read First (Bounded Slices)
1. `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (line 235: `EXP-Q84c`).
2. `$HOME/Projects/expedition/cartography/frontier_portals.md` (grep `Portal 231|Portal 232|Portal 233|ultrametrica|morse-link|W12-OBS-3` via `rg -n` + `<= 80L` slices).
3. Inspect the 3 public GitHub portals (verify `isPrivate == false`, enumerate ALL branches & open PRs per `SOP-9`, read actual full-text source — never titles from memory):
   - `0thernes/ultrametrica`
   - `KenWuqianghao/kenwu-lab` (especially branch `morse-link-2adic-conjecture-v1`, path `results/morse-link-2adic-conjecture`)
   - `openai/math` (`main`, path `preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`)
4. Check `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` / `UNIFIED_OPERATOR_ATLAS.md` for `W12-OBS-3` and our `Foundation-0/math0`, `Foundation-0/quotient-lp-bounds`, `Foundation-0/incentre-lattices`, `Foundation-0/bayt-al-hikma` (`SOP-16`) context.

## Concrete Deliverables in `$HOME/Projects/expedition/track-s192-p231-exact-math/`
1. **Preregistration (`PREREG_W22_S192_P231_MATH.json`):** Lock exact falsifiable kill gates BEFORE computation:
   - **`KG-S192-1` (100% Public-Theorem & Certificate Audit of `0thernes/ultrametrica`):**
     - Enumerate every public theorem/Lean/Python/Rust claim in `0thernes/ultrametrica` (across all branches/PRs), run exact pure-$\mathbb{Q}$ / $p$-adic ultrametric independent checks (strong triangle inequality $d(x,z) \le \max(d(x,y), d(y,z))$, isosceles-triangle exact witness, $p$-adic valuation $v_p$, hierarchical tree / Bruhat-Tits / dendrogram bijections) + R5 must-fail controls (non-ultrametric Euclidean triple failing strong triangle). Check for `CS-12` (`sorry`/`axiom`/`native_decide`) or `CS-03` language smuggling.
   - **`KG-S192-2` (`kenwu-lab` `morse-link-2adic-conjecture` Independent $2$-adic Exact Oracle + `CS-09` Small-Index Detector):**
     - Read the exact conjecture statement, data, and scripts in `KenWuqianghao/kenwu-lab` (`morse-link-2adic-conjecture-v1`).
     - Implement a zero-shared-code exact integer / $2$-adic valuation (`v_2`) verifier over the link/Morse polynomials/invariants, explicitly testing **`CS-09` (Finite-Sample / Support-Truncation Mirage)** by checking whether small-index patterns persist or break at higher crossing/index regimes (and building a reusable `cs09_small_index_detector.py` check if a genuine boundary/counterexample or sharp invariance regime emerges!). Include R5 must-fail controls.
   - **`KG-S192-3` (`openai/math` *Euclidean Geometry in the Asymptotic Spectrum of Tensors* — `oaM` $\underline{R}(T_n) \ge n^{9/4}$ Exact Bridge & `W12-OBS-3` Resolution):**
     - Extract the exact mathematical operator/inequality from the preprint (`Euclidean geometry in the asymptotic spectrum of tensors`, Strassen asymptotic spectrum $X(\mathcal{T})$, subrank / asymptotic rank $\underline{R}(T_n) \ge n^{9/4}$ or exact spectral/Euclidean norm geometry).
     - Test exact finite-$n$ witnesses/bounds in pure `int`/`Fraction`/`isqrt` AND rigorously determine whether this resolves or sharpens our prior `W12-OBS-3` obstruction (honest Law-4/Law-5 accounting: exact transfer vs explicit obstruction, zero language smuggling!).
   - **`KG-S192-4` (`SOP-16` Historical-Corpus Interposition):**
     - Exact-operator check against `Foundation-0/bayt-al-hikma` (`CS-25`, e.g., al-Karajī / al-Samaw'al polynomial valuation & Euclidean/Archimedean vs non-Archimedean division structure) and `Foundation-0/math0` / `quotient-lp-bounds` / `incentre-lattices`.
2. **Executable Oracles, `3x -I` Parity, & Hygiene:**
   - `s192_exact_oracles.py`, `s192_verify_all.py`, `test_s192_exact.py` passing `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identically with ZERO bare `assert` on trust paths and `O_NOFOLLOW` + `fstat` on file reads.
   - `STAGE1_VERDICT.json` + `S192_REPORT.md` with honest `N0`/`N1`/`N2`, `exact` oracle class, and full SHA-256 receipts.
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s192-p231-exact-math" --scripts --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks)`**.
3. **Update Living Ledgers (`SOP-7`):** Append verdict row to `verification/AUDIT_LOG.md` and update `EXP-Q84c` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens (`rg -n`, `<= 120L` slices).
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, `KG-S192-1..4` results, `W12-OBS-3` status, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
