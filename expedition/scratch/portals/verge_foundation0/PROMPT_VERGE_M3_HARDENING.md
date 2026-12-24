# Surgical `Foundation-0/verge` M3 Hardening: Zero-Eligible-Theorem Guard + Single-Line Kernel-Expansion Tagging

You are staging a clean, surgical follow-up PR for `Foundation-0/verge` (do NOT push or run `gh` — commit locally only).

## Context
During live Mathlib scanning (e.g. `bsd-further`), two real UX/robustness gaps surfaced in `verge/lean_motif_scanner.py`:
1. **`K_after must be positive` crash on files with 0 eligible theorems:** In `_post_process` (around line 1492 of `verge/lean_motif_scanner.py`), `require(k_after > 0, "K_after must be positive")` throws when a file has zero eligible theorems (e.g. `Parse.lean`, or when all theorems are excluded). Returning a clean zero-motif report (`status="no_eligible_theorems"`, `k_before=0`, `k_after=0`, `motifs=[]`, exact `delta_k=0`) — while keeping fail-closed guards whenever `k_before > 0` — prevents crashes on real multi-file repos!
2. **Single-tactic kernel-expansion noise tagging (`source_line_span` / `likely_tactic_expansion`):** Kernel DAGs of a single `field_simp`/`ring`/`linarith` line can show large raw node savings (`-347` to `-952` nodes) that are NOT refactorable into a standalone Lean helper lemma. Adding an opt-in or always-present non-breaking diagnostic metadata field on motif candidates (e.g. inspecting source-line spans or kernel head-constant signatures such as `OfNat.ofNat`/`Nat.rawCast`/`HAdd.hAdd`/`HMul.hMul` chains without altering existing scoring/selection unless requested, OR adding a clear `--flag-tactic-noise` / metadata annotation) helps downstream callers separate genuine extractable lemmas from single-tactic kernel expansions!

## Exact Steps
1. Clone `https://github.com/Foundation-0/verge.git` into `$HOME/Projects/expedition/scratch/pr_stage/pr_verge_m3_empty_and_tactic_tag/repo`.
2. Checkout branch `feat/m3-mathlib-lake-env-and-exclude` (head of PR `#29`, `73a9d24b...`), and create a new branch `feat/m3-empty-guard-and-tactic-noise-diag` from it.
3. Read `verge/lean_motif_scanner.py` around `_post_process` and `tests/test_motif_lake_exclusions.py` (plus any other motif scanner tests) carefully to preserve every existing contract and test invariant.
4. Implement BOTH clean improvements:
   - **(a) Zero-eligible-theorem guard:** When no eligible theorems exist (`total_before == 0` / `k_before == 0`), return a well-typed empty report without raising `K_after must be positive`. Keep strict `require(k_after > 0, ...)` whenever `k_before > 0`! Update/add unit tests in `tests/` (preserving existing tests or updating the zero-eligible test explicitly with clear assertions).
   - **(b) Kernel-tactic expansion metadata (`tactic_expansion_flag` / `kernel_head_profile`):** Add a pure, deterministic, non-breaking diagnostic helper classifying whether a discovered motif is dominated by low-level arithmetic/elaboration primitives (`OfNat.ofNat`, `Nat.rawCast`, `Int.ofNat`, `Rat.divInt`, `HAdd.hAdd`, `HMul.hMul`, `HSub.hSub`, `HDiv.hDiv`, `HPow.hPow`, `Eq.trans`, `congrArg`, `congrFun`) vs genuine domain constants (e.g. non-primitive constants), surfaced cleanly in motif JSON output (`likely_kernel_tactic_noise: bool`, `domain_head_ratio: str` as exact rational `p/q` using `fractions.Fraction`, zero floats!). Keep all existing fields & scoring 100% intact.
5. Add thorough deterministic unit tests (no bare `assert`s — use `unittest` or `if not ...: raise RuntimeError(...)` consistent with repo test style) covering:
   - zero eligible theorems returns valid empty report with `k_before == 0`, `k_after == 0`, `motifs == []`, exit 0,
   - `k_before > 0` and corrupted `k_after <= 0` STILL fails closed,
   - primitive arithmetic/congruence motif is flagged `likely_kernel_tactic_noise=True` with exact `Fraction` ratio,
   - genuine domain-constant motif is flagged `likely_kernel_tactic_noise=False` with exact `Fraction` ratio.
6. Run the full test suite under all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — using `pytest` or repo's test runner, matching CI!). Record exact pass counts & exit codes.
7. Check hygiene (`git status -sb`, `git diff --check`, ZERO internal IDs, ZERO `/home/` paths, ZERO model/CLI names, ZERO `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`). Commit cleanly on `feat/m3-empty-guard-and-tactic-noise-diag`.
8. Write a `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_M3_HARDENING.md` with commit SHA, base SHA, modified files, exact test results across 3× R4, and hygiene status.
