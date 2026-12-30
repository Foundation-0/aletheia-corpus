# PR-A Lean 4.37.1 Memory-Safe Refactor, `leanchecker --fresh` Pass, and Verification (`nonabelian-2bga-css-192-12-14`)

## Target Directory
`$HOME/.cache/pr_stage/opus08_dedup_ship/math0/studies/nonabelian-2bga-css-192-12-14/`

## Context & Problem
This study proves a pure-`Init` Lean 4.37.1 certificate for a `[[192, 12, 14]]` weight-6 non-Abelian 2BGA CSS quantum LDPC code over `SmallGroup(96, 17)`.
Previously:
- `lake build` PASSED (`11m48s`, standard axioms only `[propext, Classical.choice, Quot.sound]`).
- `lake env "$HOME/.local/bin/leanchecker" --fresh CssData` PASSED (`1m26s`).
- `lake env "$HOME/.local/bin/leanchecker" --fresh LibPart` PASSED (`1m30s`).
- `lake env "$HOME/.local/bin/leanchecker" --fresh CssCerts` hit **16.3 GiB RSS** (near host OOM) and was killed safely!

Why it hit 16.3 GiB RSS:
1. `CssCerts.lean` bundles ALL heavy `decide +kernel` proofs into ONE single Lean module (so `leanchecker --fresh CssCerts` retains the WHNF reduction cache across all of them simultaneously).
2. Worst of all, `witX_spec` and `witZ_spec` (`CssCerts.lean:188-194`) brute-force `(List.range 4096).all (...)` of 192-bit `xorMask` + `dot` inside `decide +kernel` — 4,096 × 12 = 49,152 bitvector reductions! — when `witX m = xorMask dualZ12 (lowBit m)` is literally linear over GF(2) and follows algebraically in ~20 lines from the **12×12 biorthogonality table** (`144` dot products instead of `49,152`!) plus `dot_xorMask_right` linearity!

## Strict Requirements
1. **ZERO weakening of theorem statements!** Every single public theorem exported by `Main.lean` (and its exact types/names!) MUST remain identical (or strictly stronger), pure-`Init` Lean 4.37.1 ONLY (`autoImplicit = false`, `warningAsError = true`, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO Mathlib, standard axioms ONLY `[propext, Classical.choice, Quot.sound]`).
2. **Refactor `CssCerts.lean` for low-RAM `leanchecker --fresh`:**
   - Replace the 4096-element brute-force `decide +kernel` in `witX_spec` / `witZ_spec` with an algebraic proof using the 12×12 biorthogonality table (`dot 192 (logX12[i]) (dualZ12[j]) == (i == j)` and `dot 192 (logZ12[i]) (dualX12[j]) == (i == j)`) + GF(2) linearity of `dot` and `xorMask`!
   - ALSO split `CssCerts.lean` into clean, small per-domain Lean modules (e.g., `CssOrthWeight.lean`, `CssEchX.lean`, `CssEchZ.lean`, `CssBackX.lean`, `CssBackZ.lean`, `CssLogical.lean`) and have `CssCerts.lean` simply `import` them (updating `lakefile.toml` `roots` cleanly) so EVERY single module's `leanchecker --fresh <Mod>` stays comfortably under **2–3 GiB RSS** and runs fast!
   - Inspect `LibPart.lean`, `CssData.lean`, `CssCerts.lean`, and `Main.lean` carefully before editing.
3. **Serialize ALL Lean builds/checks under `lean.lock` & NEVER run `leanchecker --help` or `leanchecker --version`!**
   - Wrap `lake build` and every `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>` under:
     `flock "$HOME/.cache/aletheia-pools/lean.lock" ...`
   - Run `/usr/bin/time -v` (or check peak RSS) on every `leanchecker --fresh <Mod>` invocation to prove every single module passes with `rc=0` and low peak RSS!
   - Also run `#print axioms` check (via a scratch check or `Main.lean` if it already prints them) confirming ONLY standard axioms `[propext, Classical.choice, Quot.sound]` on EVERY main theorem!
4. **Update study artifacts (`README.md`, `REPORT.md`, `SHA256SUMS`, `verify_*.py` if needed) cleanly inside the PR-A stage dir:**
   - Check if any Python verifier or `SHA256SUMS` in `$HOME/.cache/pr_stage/opus08_dedup_ship/math0/studies/nonabelian-2bga-css-192-12-14/` tracks `lean/*.lean` or `lakefile.toml`. Re-run any Python verifier under `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and update `SHA256SUMS` cleanly!
   - Do NOT touch `$HOME/.cache/pr_stage/opus08_dedup_ship/quotient_lp/` (another worker is shipping PR-B from there!).
   - Do NOT push to GitHub or open the PR yet — leave `$HOME/.cache/pr_stage/opus08_dedup_ship/math0/studies/nonabelian-2bga-css-192-12-14/` clean, built (with `.lake/` excluded from `SHA256SUMS`), `0` `/home/` leaks, and write a concise receipt to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/PRA_LEAN_SHARD_RECEIPT.md`
     listing every Lean module, its `lake build` time, its `leanchecker --fresh <Mod>` `rc=0` time + peak RSS, axiom audit results, `3× R4` Python verifier status, and `SHA256SUMS` status.
