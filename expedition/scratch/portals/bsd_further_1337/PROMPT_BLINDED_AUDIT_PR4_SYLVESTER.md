# Blinded Independent Audit: `refactor/principal-minor-binet` on `bsd-further`

Perform a strict, independent, adversarial audit of branch `refactor/principal-minor-binet` (commit `56ab21f27f318240562c1aa6a55329a616bb1f07`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` against `main` (`7dea51c01b28a559f8e1422641a67d92a4abd5ec`).

CRITICAL RULES:
- Do NOT delete or rebuild `.lake/` (the warmed `.olean` cache must stay intact).
- Leave the repo cleanly checked out on `refactor/principal-minor-binet` (or restore clean working tree; zero untracked scratch files left inside `repo/`).

## Checks to Run Independently
1. **Git Diff & Exclusion Check:**
   - Checkout `refactor/principal-minor-binet` cleanly (`git status --short` must be empty).
   - Inspect `git diff --stat main..HEAD` and `git show --stat HEAD`.
   - Verify NO touched or deleted file overlaps `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/shared_costs_files.txt` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/excluded_files.txt`.
   - Verify the commit author/committer has no unwanted `Co-Authored-By` trailers and no leaked local paths, internal tracking labels, or stray markers (`rg -n 'TODO|FIXME|sorry|admit|axiom |/home/'` over the diff).
2. **CONTRIBUTING.md Compliance & Import Closure Check:**
   - Read `CONTRIBUTING.md` and `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean` notice format.
   - Verify the modified upstream file preserves all original copyright/notice lines and includes the exact required upstream change-marker notice.
   - Run `PATH="$HOME/.elan/bin:$PATH" scripts/check-imports.sh main` and verify `RC=0`, `"All tracked project modules are reachable."`, AND verify the exact module/line/byte delta (must be net negative!).
3. **Full Mathematical & Lean Kernel Audit:**
   - Read the entire diff (`git diff main..HEAD`) line by line to check for vacuity, signature drift, hidden axioms, `sorry`, `native_decide`, or broken callers.
   - Verify the public theorem signatures of `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion` (`pascal_gram_minor` etc.) are preserved identically (or strictly compatible with all downstream callers).
   - Run `PATH="$HOME/.elan/bin:$PATH" lake build` on `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion` AND ALL direct downstream importers (grep `import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion` and any deleted module across `OAI/` to confirm ZERO broken imports anywhere in the repo!).
   - Run a clean temporary `#print axioms` check (outside `repo/` or via `lake env lean --stdin`) on `OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascal_gram_minor` and all new helper lemmas to verify ONLY `[propext, Classical.choice, Quot.sound]`.
4. **Verdict Receipt:**
   Write a concise `<=28L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_BLINDED_AUDIT_PR4_SYLVESTER.md` containing:
   - `VERDICT=PASS` or `VERDICT=FAIL` (with exact blocker if FAIL)
   - exact `git diff --stat main..HEAD` summary
   - exact `scripts/check-imports.sh main` delta (modules, lines, bytes)
   - list of all downstream importers checked + build exit codes & timings
   - exact `#print axioms` output
   - `CONTRIBUTING.md` notice check + exclusion overlap count (`0`) + leak scan exit code (`RG_EXIT=1`).
