# MATH0 META-08 — PR Receipt (resume & ship)

**Status: SHIPPED.** Live PR verified open on `Foundation-0/math0`.

## Live PR

- **URL:** https://github.com/Foundation-0/math0/pull/485
- **Number:** 485 (state: OPEN)
- **Base:** `main`  **Head:** `feat/universal-pure-init-cert-kernel`
- **headRefOid:** `4125b2ed4459b55268f8ef9279fbac700c0ebd39` (matches local commit `4125b2ed`)
- **Title:** Add universal pure-Init certificate kernel study: 64 theorems over bare Init with fresh kernel replay and independent exact replay
- **Body:** verified byte-identical to staged `meta08_PR_BODY.md`; ends with the automated-posting disclosure line (`> Automated posting by agentic team with human oversight.`).

## Files changed (13, all under `studies/universal-pure-init-cert-kernel/`)

```
CoreCertKernel.lean  KERNEL_REPORT.md  R4.txt  README.md  SHA256SUMS
audit_lean_corpus.py  checks.json  compatibility.py  corpus.json
lakefile.lean  lean-toolchain  recheck.py  run_r4.py
```

No `.lake/`, `lake-manifest.json`, `*.olean`, `*.log`, `__pycache__`, `PR_BODY*`/`PR_TITLE*`, or internal report/critique files are committed. `git status` showed only `studies/universal-pure-init-cert-kernel/` before commit.

## Lean 4.37.1 receipt

- Toolchain pinned `leanprover/lean4:v4.37.1` (`lean-toolchain`); `lake` 5.0.0 / `lean` 4.37.1 confirmed present.
- `CoreCertKernel.lean`: 664 lines, `import Init` only, module `CoreCertKernel` (per `lakefile.lean`).
- Independent grep of committed source: **0** `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`.
- Recorded build receipt in `checks.json` (on source sha256 `470719400a995105cb45f50400e97bb712ad676c3d00543b583ca8a16a7eaa89`, byte-identical to committed file): `core.compile.status = 0`; `core.fresh.status = 0` (`replaying CoreCertKernel with --fresh`, wall_ms 149768, maxrss 629144 KiB); axiom deps limited to `propext`/`Classical.choice`/`Quot.sound`.
- **Live re-run under host guard was attempted once and refused** with `ERROR[COMPETING_LEAN_PROCESS]` (a different study's `leanchecker --fresh SpectralGapKernel` held the shared lean pool; several parallel agents were contending). Per host rule K-06 no lean command was run outside the guard. Verification therefore relies on the recorded `checks.json` receipt above plus the independent grep; sources are byte-identical to the verified originals.

## 3-mode R4 parity receipt

- Prior captured receipt `r4_parity_meta08/run{1,2,3}.txt` (modes `-I -B`, `-I -O -B`, `-I -B -W error`): all three **byte-identical to each other and to `R4.txt`** (3696 bytes), stderr files 0 bytes.
- **0 bare `assert`s**: grep across all `.py` finds none, and `run_r4.py::exact_code()` statically rejects any `ast.Assert`.
- **Live re-run not possible in the staged clone**: `run_r4.py` resolves its 13 corpus inputs via `locate()` = `studies/*/Module.lean` plus a `*LEAN4_CODING_KERNEL_REPORT.md` sibling; these external "supplied" inputs exist nowhere in the staged clone or the original working dir, so `snapshot()` cannot run here. The captured receipt above is the parity evidence.

## apros gate receipt (`verify_apros_gate.py --dupes --strict`)

| File | Failures | Warnings | Exit |
| --- | --- | --- | --- |
| `README.md` | 0 | 1 (A8) | 0 PASS |
| `KERNEL_REPORT.md` | 0 | 15 (A8) | 0 PASS |
| `meta08_PR_BODY.md` | 0 | 1 (A8) | 0 PASS |

All fail-closed rules A1–A7 (em dashes, en-dash/double-hyphen workarounds, AI clichés, internal IDs + host paths, @-mentions, duplicate refs) report **0**. The only warnings are A8 (paragraph > 420 chars), which the gate defines as "always a warning, never a failure"; all three files PASS (0 failures). Independent scans of the committed bytes confirmed 0 internal IDs (`META-08`, `Door *`, `LPI-*`, `/home/<user>`, model/vendor/CLI names) and 0 em dashes.

## SHA256SUMS receipt

Fresh `SHA256SUMS` generated over the 12 committed source/data/doc files (excluding itself and all build artifacts); `sha256sum -c SHA256SUMS` → 12/12 OK. Source hashes match the original working-dir receipt (e.g. `CoreCertKernel.lean` = `4707194...`), confirming byte-identical content. `.olean` deliberately excluded (0 `.olean` tracked repo-wide; including it would break the README's build-then-`sha256sum -c` flow since rebuilds change its hash).

## Cleanup confirmation

- Stray `PR_BODY_meta08.md` / `PR_TITLE_meta08.md` were already absent from the repo tree; canonical copies lived at `$HOME/.cache/pr_stage/meta08_PR{BODY,TITLE}.md` and were used for the PR, then removed.
- Build artifacts (`.lake/`, `lake-manifest.json`, `CoreCertKernel.olean`, `__pycache__`, `*.log`) deleted from the study dir before commit.
- Post-verify cleanup (this step): removed `$HOME/.cache/pr_stage/math0-meta08/`, `$HOME/.cache/pr_stage/meta08_PR_BODY.md`, `$HOME/.cache/pr_stage/meta08_PR_TITLE.md`.

## Notes / deviations

- Commit message intentionally omits any vendor/CLI co-author trailer to honor the task's zero-vendor-name requirement for this public PR and the repo's dominant clean-message convention.
- Live lean re-run and live R4 re-run were not re-executed (resource-guard contention and absent corpus inputs, respectively); both are covered by the recorded receipts cited above.
