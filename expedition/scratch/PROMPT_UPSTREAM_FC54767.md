# Upstream PR #1 (PI-Approved): `google-deepmind/formal-conjectures` — `OEIS/54767.lean`

PI explicitly approved posting this upstream PR (2026-12-18).

Source work:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/BellPeriods.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md`

Execute with extreme care for upstream repo conventions (`SOP-23` + `SOP-24` `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for PR body/comments).
2. Inspect `google-deepmind/formal-conjectures` BEFORE writing a single line:
   - Check `CONTRIBUTING.md`, `README.md`, `LICENSE`, `.github/workflows/*`, and PR template on `google-deepmind/formal-conjectures`.
   - Check open & recently merged PRs touching `54767` or `Bell` (`gh pr list -R google-deepmind/formal-conjectures --state all --search "54767 OR bell" --limit 20`) to verify ZERO duplicate/overlapping PRs!
   - Check recent merged PRs that fill in `answer(sorry)` / prove OEIS values (`gh pr list -R google-deepmind/formal-conjectures --state merged --limit 10`) so we match the EXACT style (`@[category research solved]` vs `open`, `answer(...)`, copyright header, docstrings, AI disclosure policy if any!).
3. Fork `google-deepmind/formal-conjectures` to `ahrazzle/formal-conjectures` (if not already forked) and clone cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` (`git checkout -b feat/oeis-54767-bell-periods origin/main`).
   - Also check if a local `formal-conjectures` checkout or Mathlib cache already exists under `[REDACTED_SECRET:unix_home_path]/Projects/` or `[REDACTED_SECRET:unix_home_path]/.cache/`!
4. Read `FormalConjectures/OEIS/54767.lean` verbatim from the cloned repo!
   - See which exact declarations (`a 1`, `a 2`, `a 3`, `a 4`, `a 5`, general bounds, etc.) currently have `sorry` / `answer(sorry)` vs are already proved!
   - Integrate Amazon Ergo's sorry-free proofs cleanly into `FormalConjectures/OEIS/54767.lean` (proving every open `a 1`..`a 5` value cleanly via Touchard modular state shift + `decide +kernel` or matching the exact `formal-conjectures` definition of `a`!).
   - **CRITICAL CHECK**: Does `FormalConjectures/OEIS/54767.lean` define `a` differently from Ergo's standalone file (e.g., `Function.minimalPeriod` vs `IsLeast` vs `Nat.find` or `bell` definition in Mathlib)? Adapt the proof seamlessly so it matches the EXACT definitions and imports of `FormalConjectures/OEIS/54767.lean`!
   - **LOCAL BUILD CHECK**: Check `lean-toolchain` in the cloned repo. If `lake exe cache get` (with `timeout 180s`) downloads the Mathlib `.olean` cache cleanly, run `lake build FormalConjectures.OEIS.54767` to 100% locally typecheck the exact modified file! If Mathlib cache download is too slow/unavailable, verify with every available tool, check exact Mathlib API names in `.lake/packages/mathlib` (or via `gh api` against the pinned Mathlib commit!), and do NOT submit a PR with guessed/unverified Mathlib identifiers — if we cannot verify compilation locally, run `lake exe cache get` properly or report exact status cleanly before pushing! (Note: `formal-conjectures` uses Mathlib's Azure olean cache so `lake exe cache get` normally takes ~30-60s and then `lake build FormalConjectures.OEIS.54767` takes ~15s!)
5. Run strict upstream hygiene checks:
   - Zero `sorry` on proved theorems, zero `native_decide`, zero `axiom`, zero `unsafe`.
   - Zero internal IDs (`LPI-`/`SOP-`/`CS-`/`W2-`/`EXP-`/`Track S`/`AUDIT_LOG`), zero `/home/` paths, zero `aletheia` marketing fluff.
   - Follow `CONTRIBUTING.md` (including any CLA/AI-assistance note if requested).
6. Commit cleanly, push branch `feat/oeis-54767-bell-periods` to `ahrazzle/formal-conjectures`, and open the upstream PR on `google-deepmind/formal-conjectures` using `gh pr create --repo google-deepmind/formal-conjectures --head ahrazzle:feat/oeis-54767-bell-periods --base main` (with `apros` prose body!).
7. Keep disk clean: remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` AFTER pushing and confirming the PR URL (or keep only the minimal diff patch if useful).
8. Write a compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md` with: PR URL, branch & commit SHA, exact theorems proved, local `lake build` result (PASS/RC=0 + elapsed time), duplicate check result, leak scan=0, cleanup=YES.
