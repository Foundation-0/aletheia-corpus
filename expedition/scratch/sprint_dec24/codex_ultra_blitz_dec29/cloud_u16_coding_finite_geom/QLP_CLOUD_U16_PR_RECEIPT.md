# QLP CLOUD-U16 PR Receipt

Ship date: 2026-12-29 UTC. Task: ship the 7 certified ternary linear code upper-bound improvements from `CLOUD_U16_REPORT.md` to `Foundation-0/quotient-lp-bounds` as a study PR.

## Live PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/45
- Title: `Add study: 7 certified ternary linear code upper bounds via mod-3 Farkas certificates`
- Branch: `feat/ternary-linear-code-mod3-farkas-bounds` (off fresh `origin/main`)
- Commit SHA: `5899aab8ed6826b10a201e7ddde445ccadce7eed` (verified identical locally, on `refs/heads/feat/ternary-linear-code-mod3-farkas-bounds` via `git ls-remote`, and as the PR head commit via `gh pr view`)
- Study path: `studies/ternary-linear-code-mod3-farkas-bounds/` (9 files: `README.md`, `REPORT.md`, `R4.txt`, `SHA256SUMS`, `verify_ternary_mod3_farkas.py`, `lean/TernaryMod3Farkas.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`)

## Lean 4.37.1 compilation and leanchecker --fresh receipt

- Toolchain: `leanprover/lean4:v4.37.1` (Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Lake 5.0.0), standalone `lean/lean-toolchain` + `lean/lakefile.toml` in the study.
- Command, run from `studies/ternary-linear-code-mod3-farkas-bounds/lean`:

  ```bash
  python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh TernaryMod3Farkas'
  ```

- Result: exit 0. Attempt 1 returned `ERROR[POOL_FULL]` (rc=2, another session held the single lean pool slot); the retry acquired the slot and printed `Build completed successfully (5 jobs).` followed by `GUARDED_LEAN_RC=0`. Background process terminal status: completed, exit code 0.
- `leanchecker` sanity control: a bogus module name exits 1 with `Could not find any oleans`, so the rc=0 on `TernaryMod3Farkas` is a genuine fresh kernel pass, not a silent no-op.
- No `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` anywhere; no source changes were needed versus the 4.33.0 source module (only the lakefile glob was set to `["TernaryMod3Farkas"]`).
- `.lake/` and `lake-manifest.json` were deleted before committing; neither is in the PR.
- Axiom audit on 4.37.1 (`lake env lean VerifyAxioms.lean`, rc=0): `Ternary.residues` depends on no axioms; each of the eight spectrum exclusions (`n193k8`, `n233k8`, `n242k8`, `n242k9`, `n192k8`, `n232k8`, `n241k8`, `n241k9`) depends on `[propext, Classical.choice, Quot.sound]`. A probe confirmed `Classical.choice` enters through the `omega` tactic on 4.37.1 (`by decide` adds no axioms). This is disclosed in the README, REPORT and PR body; the source report's 4.33.0-era claim of only `propext` + `Quot.sound` does not hold on 4.37.1 and was not carried over.

## 3x R4 replay

- Verifier: `verify_ternary_mod3_farkas.py` (verbatim from the source report, renamed clean of internal IDs), run with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` under all three modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
- All three: exit 0, empty stderr, byte-identical stdout of 222 bytes.
- SHA-256 of stdout, identical across all 3 modes (and matching the source report's claimed digest):

  ```text
  44768cb038c57a18ed0a3a7ac6e04089c4acfdf727d247921fe9930752043acb
  ```

- 0 bare `assert` statements (`grep -c assert` = 0); 25/25 corruption rejections confirmed by the stdout line `8 duals, 7 ordinary LP witnesses, 25 rejections`.
- stdout saved as `R4.txt` in the study (its SHA-256 is the digest above).

## SHA256SUMS

Generated over all 8 tracked study files (excluding `SHA256SUMS` itself); `sha256sum -c SHA256SUMS` exited 0 with all 8 files `OK`. Digests recorded in the committed `SHA256SUMS`; `R4.txt` digest is the R4 stdout digest above.

## apros gate receipts

- Local, pre-push: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, PR title file, PR body file: `PASS` x4, `summary: 0 failure(s), 0 warning(s)`, exit 0.
- Live, post-push: re-fetched title and body via `gh pr view 45 --json title,body`; body byte-identical to the gated local file (`diff` clean); gate re-run on the live fetches: `PASS` x2, `summary: 0 failure(s), 0 warning(s)`, exit 0.

## Stripping applied to external writing

Removed from README/REPORT/PR title/body: all internal IDs (`CLOUD-U16` / `cloud_u16`, including in file and module names, which became `verify_ternary_mod3_farkas.py` and `TernaryMod3Farkas.lean`), all `/home/` and `/Users/` paths, all em dashes (U+2014) and spaced-dash workarounds, and all `@`-mentions. No model, CLI or vendor names appear. Preserved verbatim in substance: the honest novelty wording (provisional N1 against Grassl codetables.de and MinT, retrieved 2026-12-29 UTC; unpublished or unindexed results remain possible; none of the seven closes its gap) and the full prior-art audit with its external sources and links.

## Cleanup confirmation

- Staging clone lived only at `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/qlp-cloud-u16/` (never `/tmp`).
- After the live PR was verified, `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/qlp-cloud-u16/` was executed; `test -e` confirms the directory is gone. Other sessions' staging directories under `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/` were left untouched.
- The remote branch `feat/ternary-linear-code-mod3-farkas-bounds` and PR #45 remain live on GitHub as the deliverable.

## Notes and open items

- The Lean module proves spectrum infeasibility from the exact moment and residue inequalities; the derivation of those conditions from abstract ternary linear codes remains mathematical (REPORT.md section 3), as stated in the PR.
- `Classical.choice` via `omega` on Lean 4.37.1 is a standard-axiom dependency, disclosed above; eliminating it would require rewriting the two generic lemmas and was out of scope for a verbatim shipping pass.
- PR #45 shows merge state UNSTABLE at ship time (pending checks/review); no merge was performed or requested.
