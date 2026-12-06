# Issue Draft: `google-deepmind/formal-papers`

**Target:** `https://github.com/google-deepmind/formal-papers/issues` (`Apache-2.0`, `isPrivate: false`, `main @ 642cfe616f`, existing open issue `#1` cross-referenced and not duplicated)

**Title:**
`Repo hygiene & CI hardening: broken 2407.14091 quickstart target, BoundedExpansion umbrella / missing .jsonl, toc-v021a010 README drift, and leanchecker --fresh CI`

**Body:**

While inspecting `google-deepmind/formal-papers` (`main @ 642cfe616f`) and the companion `formal-papers-<period>` repositories, four concrete documentation, layout, and CI verification gaps turned up alongside the case-insensitive path collisions already tracked in `#1`:

### 1. Broken quickstart example target (`formal-papers-2024/arxiv/2407.14091` returns 404)

`README.md` (lines 30, 35, 92), `CONTRIBUTING.md` (lines 43, 56, 60-61, 68-69, 83), and `scripts/doctor.py` (line 22, the runnable `curl ... | python3 - check --arxiv 2407.14091` quickstart) use `arxiv/2407.14091` in `formal-papers-2024` as the primary worked example ("`2407.14091` is already formalized" / `git sparse-checkout set arxiv/2407.14091`). Querying `google-deepmind/formal-papers-2024` at `contents/arxiv/2407.14091` returns HTTP 404 because `2407.14091` is not among the directories currently present under `formal-papers-2024/arxiv/`.

Pointing those runnable quickstart examples to an existing formalized entry in `formal-papers-2024` would keep first-time sparse-checkout and preflight commands working out of the box.

### 2. Disallowed umbrella module `PaperLib/Combinatorics/BoundedExpansion.lean` (and absent `.jsonl` companion)

`git ls-files` on `main @ 642cfe616f` shows `84,004` non-Meta content `.lean` modules under `PaperLib/` against `84,003` `.jsonl` files under `annotations/PaperLib/`. The sole unpaired file is `PaperLib/Combinatorics/BoundedExpansion.lean`, a 10-import umbrella re-export module for `PaperLib/Combinatorics/BoundedExpansion/*.lean` with no `annotations/PaperLib/Combinatorics/BoundedExpansion.jsonl`.

`AGENTS.md` §1 (line 10) prohibits umbrella `.lean` files ("import concrete leaves directly (no umbrella `.lean` files)"), and neither `scripts/check_annotations.py` nor `scripts/pre_commit.py` currently flags missing `.jsonl` companions for existing `.lean` files (only orphan `.jsonl` cleanup on deletion). Splitting callers onto concrete leaf imports and removing `BoundedExpansion.lean`—or explicitly exempting it if intentionally retained—would resolve both the umbrella-policy exception and the `.lean`/`.jsonl` count mismatch; if a strict 1-to-1 invariant is desired, adding a missing-companion check to `pre_commit.py` / `check_annotations.py` would prevent future drift.

### 3. Stale umbrella module reference in `formal-papers-2025/journals/toc-v021a010/README.md`

In `formal-papers-2025` (`main @ bfaa4f13b7`), lines 27–28 of `journals/toc-v021a010/README.md` state:
> All declarations live inside `namespace Papers.toc_v021a010` and are exported through the umbrella module `Papers/toc-v021a010.lean`.

In `formal-papers-2025/journals/toc-v021a010/Papers/`, only the directory `Papers/toc_v021a010/` exists (matching `CONTRIBUTING.md` and `AGENTS.md` §1's rule omitting top-level `Papers/<mod_id>.lean` umbrella files). Updating lines 27–28 to refer to the concrete submodules under `Papers/toc_v021a010/` aligns the README with the actual package layout.

### 4. Independent kernel replay (`leanchecker --fresh`) and period-shard CI

- `scripts/Axioms.lean:324` imports modules via `importModules ... (trustLevel := 1024) (loadExts := false)`, and neither `.github/workflows/lean_action_ci.yml` nor `scripts/pre_commit.py` invokes `leanchecker --fresh` (or an independent kernel) on changed targets. Running `leanchecker --fresh` on touched / reverse-cone modules in hub CI would provide an independent kernel replay layer alongside `KernelCheck.lean` and `Axioms.lean`.
- Checked period repositories (`formal-papers-2024`, `formal-papers-2025`, `formal-papers-2026`) currently return HTTP 404 for `.github/workflows`. Adding a lightweight PR validation workflow on period shards (running `doctor.py check-pr`, `check_source_options.py`, `formalization_yaml.py validate`, and scoped `lake build` + `leanchecker`) would give contributor PRs targeting `formal-papers-<period>` automated checks matching the hub repo.

### Note on `#1` (case-insensitive path collisions)

Confirmed that `main @ 642cfe616f` has `30` case-insensitive colliding pairs (`15` `.lean` pairs + `15` `.jsonl` pairs, `60` tracked paths total), matching the list reported in `#1`. Once those pairs are normalized under `#1`, adding a case-folded path uniqueness guard in `scripts/pre_commit.py` would prevent future macOS/Windows checkout regressions cheaply.
