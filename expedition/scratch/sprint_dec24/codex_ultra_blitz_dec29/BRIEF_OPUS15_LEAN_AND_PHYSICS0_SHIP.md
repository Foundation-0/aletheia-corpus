ALETHEIA-SCOPE: pure-lean

> **INCREMENTAL EXECUTION CADENCE (MANDATORY):** Work methodically and persist progress every 4–5 minutes. Never spend a long monologue without running builds or writing verified files.

# Pure-`Init` Lean 4.37.1 Verification & `Foundation-0/physics0` PR: Exact Infinite-2D Cuprate $t$-$t'$-$U$ Hubbard Lower Bounds (`t' in {-1/5, -1/4, +1/5, 0}`, `U=8, n=7/8`)

Work strictly CPU-only, pure condensed-matter physics and pure-`Init` Lean 4.37.1.

## Source Package (Read Directly)
`../opus15_cuprate_ttprime_hubbard/`
Read `../opus15_cuprate_ttprime_hubbard/OPUS15_CUPRATE_TTPRIME_HUBBARD_REPORT.md` and `../opus15_cuprate_ttprime_hubbard/lean/README.md`.

Five exact-rational infinite-2D square-lattice lower bounds (`t=1, U=8, n=7/8`) are already verified by standalone zero-float Python (`3x` replay byte-identical `82e3b537b30e...`, `353/353` mutations rejected, `8/8` corrupt inputs rejected):
- `t' = -1/5`: `-10269171417025832604750499 / 12089258196146291747061760` (`-0.849445950315`)
- `t' = -1/4`: `-8238762450893512026926083 / 9671406556917033397649408` (`-0.851868071352`)
- `t' = +1/5`: `-269073466601664868292271 / 302231454903657293676544` (`-0.890289419702`)
- `t' = 0` (new record): `-4138173705709097433413873 / 4835703278458516698824704` (`-0.855754265185`, beating `#33` `-0.864008912617` by `+0.008255` and Han `K=7` `-0.867` by `+0.011246`)

## Step 1 — Pure-`Init` Lean 4.37.1 Build & `leanchecker --fresh` (Serialized Under `lean.lock`!)
1. Copy `../opus15_cuprate_ttprime_hubbard/lean/` into a clean build staging workspace `$HOME/.cache/pr_stage/cuprate_lean_build/` (NEVER `/tmp`).
2. **CRITICAL HOST GUARD & LEAN 4.37.1 RULES:**
   - Serialize ALL `lake build` and `leanchecker` invocations under `flock "$HOME/.cache/aletheia-pools/lean.lock"` and cap memory (`systemd-run --user --scope -p MemoryMax=8G` if available, else careful sequential builds).
   - **NEVER run `leanchecker --help` or `leanchecker --version`** (crashes in v4.37.1). Invoke `lake env "$HOME/.local/bin/leanchecker" --fresh <Module>`.
   - Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib (pure `Init` only!).
3. Compile `Hubbard/Diag.lean` (fixing any minor `grind`/proof-script friction noted in `lean/README.md`), compile `TpM15` (`t'=-1/5`) and `TpM14` (`t'=-1/4`), AND generate + compile the corresponding Lean certificate modules for `Tp0New` (`t'=0`, `-0.855754265185`) and `TpP15` (`t'=+1/5`, `-0.890289419702`) using the existing generator in `../opus15_cuprate_ttprime_hubbard/lean/tools/` (if any single cert exceeds 6 minutes to build, prioritize `Hubbard.Diag`, `TpM15`, `Tp0New`, `TpM14`, `TpP15` in that order and report honestly which ones are kernel-checked!).
4. Run `lake env "$HOME/.local/bin/leanchecker" --fresh` on EVERY compiled root module, verify `#print axioms` shows ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — or subset thereof), and verify ALL Lean negative controls in `lean/dev/` fail compilation as intended!

## Step 2 — Ship Fresh-Clone Verified `apros 0/0` PR to `Foundation-0/physics0`
1. Clone `Foundation-0/physics0` into `$HOME/.cache/pr_stage/physics0_cuprate_ttprime` (NEVER `/tmp`), inspect PR `#33` (`gh pr view 33 --repo Foundation-0/physics0 --json title,files`) to match exact layout and cross-reference `#33`.
2. Create branch `feat/cuprate-ttprime-hubbard-u8-n78-exact` from `main` and add `studies/cuprate-ttprime-hubbard-u8-n78/` containing:
   - `verify_cuprate_ttprime_hubbard.py`, all `cert_*.json.gz` (each ~400 KB, total ~1.8 MB), `r4.sh`, `R4.txt`, `checks/`, `search/` (clean of internal IDs/host paths!),
   - Verified `lean/` pure-`Init` Lean 4.37.1 package (excluding `.lake/` build cache!),
   - `README.md` (clean `apros 0/0`, reporting all four exact bounds, the `+0.008255` gain over `#33`, concavity chord bound on `[-1/4, 0]`, particle-hole electron-doping corollary at `n=9/8`, honest comparison to Chen 2026 Pfaffian backflow `-0.74569(1)` and Han `K=7` `-0.867`, exact `3x` Python verification + `353/353` mutations, and exact Lean 4.37.1 + `leanchecker --fresh` scope!),
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
3. Verify zero internal workflow labels, zero `/home/<user>` paths, zero `__pycache__`, zero `.lake/` committed (`git ls-files`), and `verify_apros_gate.py --dupes --strict` **`0/0`** on `README.md`, staged PR body, and re-fetched live PR body (ending PR body with `Posted via an automated research workflow on behalf of ahrazzle.`).
4. Push branch, open PR on `Foundation-0/physics0`, fresh-clone verify (`sha256sum -c SHA256SUMS`, `3x` Python verifier parity, AND `lake build` + `leanchecker --fresh` under `flock "$HOME/.cache/aletheia-pools/lean.lock"`!), clean up ALL `$HOME/.cache/pr_stage/{cuprate_lean_build,physics0_cuprate_ttprime*}` directories, and write compact receipt (`<= 55 lines`):
   `./OPUS15_LEAN_AND_PHYSICS0_SHIP_RECEIPT.md`.
