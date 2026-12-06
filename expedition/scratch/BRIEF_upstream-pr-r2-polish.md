# Brief: upstream-pr-r2-polish

Role: Surgical `SOP-23` upstream patch polisher + Wave-2 stager (`$0.00`, local staging ONLY — ZERO GitHub pushes/PRs/issues!).

## Context & Required Skills
- Read `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24`).
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_UPSTREAM_PR_W1_R1_DEC05.md` (`sha256:b519bb25...`) and `$HOME/Projects/expedition/scratch/NANOCAST_PROBFORMER_REPORT.md` (`sha256:8f6675a5...`).

## Tasks
1. **Close the 2 R1 P1s in `scratch/upstream_prs_w1/` (`0` regressions):**
   - **`HigherOrderCO/HVM2` (`HVM2.patch` + PR draft):** Fix `P1-1` (`io_dl_call` must reject/guard `NULL` handle before calling `dlsym(NULL)` -> `RTLD_DEFAULT`!) + close `P2-1..5`, re-verify `lib + 5/5 run-c + ASan/UBSan PASS`!
   - **`richardsondx/lean-stochastic-thermodynamics` (`lean-stochastic-thermodynamics.patch` + PR draft):** Fix `P1-1` (update the 6 stale Lean/README comments still stating `TURBound` is unproved) + close `P2-1..4`, re-verify `lake build -j2` + `12/12` std axioms + `leanchecker --fresh RC=0`!
   - Polish minor `P2` items noted in `AUDIT_UPSTREAM_PR_W1_R1_DEC05.md` for `RSInfer` (`9+1` count & EOF blank) and `Kindelia` (`Cargo.toml` legacy branch note).
2. **Stage Wave-2 `SOP-23` Patches + `apros` Drafts in `$HOME/Projects/expedition/scratch/upstream_prs_w2/`:**
   - **`Hleephilip/ProbFormer_public` (MIT):** Stage minimal verified patch fixing `Eq.(33)` softmax shift-invariance (`43.16x -> 1.0029x` mean / `370.48x -> 0.84%` max MC error!) + `img_diversify` missing `self.seed` + `GainCache.bytes` overwrite leak, with `3x -I` regression tests + `apros` PR draft.
   - **`udgamlabs/nanocast` (Apache-2.0):** Stage minimal verified patch fixing the `5` bare `assert`s under `-O` + `F.pad(replicate)` before `sphere_pad_v2` (and honestly noting `softplus(0)=0.6931` only if non-breaking to existing checkpoint weights — NEVER break pretrained checkpoint compatibility!), with `3x -I` tests + `apros` PR draft.
3. Run `audit-check --safety-scan --include-host-hygiene` on ALL updated/new patches & drafts (`0` leaks/paths/internal IDs/secrets) and write concise receipt to `$HOME/Projects/expedition/scratch/UPSTREAM_PR_W1R2_W2_RECEIPT.md`.

## Constraints
- **ZERO external GitHub pushes, PRs, or issues!** Local verified patches & drafts ONLY!
- Stay `<350K` context (`rg -n`, `<=120L` slices); keep `lake build -j2` max.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, exact status of all 4 patches/drafts) + `swarm_wait`.
