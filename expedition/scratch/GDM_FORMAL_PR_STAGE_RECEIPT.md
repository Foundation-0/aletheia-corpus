# Receipt: `google-deepmind/formal-papers` Verifier Fix & Hygiene Staging (`gdm-formal-pr-stage`)

- **Date (UTC):** `2026-12-05`
- **Role / Scope:** Surgical Lean `4.36.0` + Python verifier hardening, local staging ONLY (`$0.00` spend, `0` external GitHub pushes/PRs/issues, `0` period-shard clones).
- **Upstream Anchor:** `https://github.com/google-deepmind/formal-papers` (`Apache-2.0`, `isPrivate: false`, `main @ 642cfe616f`, Lean `v4.36.0`, `0` open PRs, `1` open issue `#1`).
- **Companion Queue Anchor:** `https://github.com/GAIR-NLP/daVinci-prover` (`MIT`, `isPrivate: false`, `isArchived: false`, `openPR: 0`, `openIss: 0`, no `CONTRIBUTING.md`).
- **Google CLA / `CONTRIBUTING.md` Gate (PI Sign-Off Required):**
  - `CONTRIBUTING.md` requires a signed **Google Contributor License Agreement** (`https://cla.developers.google.com/`) under Apache-2.0.
  - `CONTRIBUTING.md` explicitly permits AI coding assistance under CLA coverage while prohibiting AI tools as commit authors or `Co-Authored-By:` trailers and requiring honest provenance.
  - **Action blocked pending PI sign-off + blinded audit:** Do NOT push or open any PR/issue until Google CLA status is confirmed on the submitting account and blinded audit passes.

---

## 1. Staged Artifacts (`$HOME/Projects/expedition/scratch/upstream_prs_gdm/`)

| File | Size (B) | SHA-256 | Purpose |
| :--- | :---: | :--- | :--- |
| `formal-papers-verifier.patch` | `42,952` | `c3f1bb08deaab4aadc1c1a0b521d1d7ae339ad52e5249408eb1e1f3947cdfac8` | Minimal 8-file unified diff (`+720/-73`), verified `git apply --check` PASS on clean `main @ 642cfe616f` |
| `GDM_FORMAL_PAPERS_PR_DRAFT.md` | `8,311` | `bebacb0bf5d6b8753ef2246593cf0a9468f088c402af1b7bc83e490f6bd563ee` | `apros` PR draft matching `.github/pull_request_template.md`, CLA note, reproducers, fix summary, test evidence (`0` internal IDs/host paths) |
| `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` | `4,068` | `d55568a8bb90fbbff5755513c6558879ac58a53c38793ff434476d2f14da08d2` | `apros` hygiene & CI hardening issue draft (`2407.14091` 404, `BoundedExpansion.jsonl`, `toc-v021a009` README drift, `leanchecker --fresh` / period-shard CI, cross-referencing `#1` without duplicating it) |

---

## 2. Baseline Bypass Reproduction vs. Post-Fix Verification

| Verifier / Gate | Baseline Behavior (`main @ 642cfe616f`) | Post-Fix Behavior (`formal-papers-verifier.patch`) |
| :--- | :--- | :--- |
| `#sr_verify_against` negative control (`spec_prop : Prop := 1 = 2` vs `proof_prop : Prop := True`) | `rc=1` (`Type mismatch`) | `rc=1` (`Type mismatch`) |
| `#sr_verify_against` parameterized `Nat -> Prop` bypass (`spec_param (n : Nat) : Prop := n = n + 1` vs `proof_param (_n : Nat) : Prop := True`) | **`rc=0` (BYPASSED)** | **`rc=1` (REJECTED)**; also rejects aliased `MyPred := Nat -> Prop`, multi-param, wrong theorems, and bodyless `axiom : Nat -> Prop`; accepts all `6/6` valid unparam/param/dependent/universe-poly/theorem specs (`rc=0`) |
| `#sr_check_nonvacuous` negative control (`_h : False`) | `rc=1` (`assumes False directly`) | `rc=1` (`assumes False directly`) |
| `#sr_check_nonvacuous` & `#sr_check_idiomatic` `1 = 2` bypass (`vac_arith`) | **`rc=0` (BYPASSED)** on both gates | **`rc=1` (REJECTED)** on both gates (explicit, implicit `{_h}`, hidden `def` implication, `0 = n + 1`, `n = n + 1`, `true = false`, `(1 : Int) = (2 : Int)`, `2 < 1`, `n < 0`, `¬ True`, `And`, `Exists`, `Empty`) |
| `#sr_check_nonvacuous`, `#sr_check_idiomatic`, & `#sr_witness` `MyEq` `whnfD`-skip (`def MyEq x := x = x`) | **`rc=0` (BYPASSED)** on all three gates | **`rc=1` (REJECTED)** on all three gates (plus `MyEM`, `P ∨ MyNot P`, `MyNeq`, `HiddenTriv`); preserves `10/10` valid theorems/witnesses (`n + 0 = n`, `1 ≠ 2`, `n ≠ n + 1`, `¬ (0 = n + 1)`, `MyNeg`, `P ∨ 1 = 2`, etc.) (`rc=0`) |
| `scripts/check_source_options.py` (`forbidden_tokens(..., check_headers=True)`) | **`{}` (BYPASSED)** on `@[inline, implemented_by foo]`, `attribute [implemented_by foo]`, `@[inline, extern "c_foo"]`, `attribute [extern "c_foo"]`, `attribute [local implemented_by foo]`, multiline `@[inline,\n implemented_by foo]`, `attribute [megatheorem]` (`in_papers=True`) | **ALL REJECTED** via `_iter_attribute_top_level_spans` over `_blank()` (tracks nested `[...]` depth, also closes `csimp`, nested-bracket `@[simp [foo], ...]`, string-bracket `@[deprecated "x[0]", ...]`, and `in_papers` `megatheorem` attribute misses) while allowing benign comments/strings/identifiers/`@[simp [extern]]` |
| `scripts/pre_commit.py --fast` on `PaperLib/Meta/*.lean` edits | **`FAILED`** (`check_source_options.py` rejected `PaperLib/Meta/*.lean` passed explicitly) | **`PASSED (4/4)`** (`source_option_lean` excludes `PaperLib/Meta.lean` and `PaperLib/Meta/`, matching `check_source_options.py --all`) |

### Hygiene Findings Re-Verified Directly

- `PaperLib/Combinatorics/BoundedExpansion.lean` exists (10-import umbrella re-export module) while `annotations/PaperLib/Combinatorics/BoundedExpansion.jsonl` is absent (`84,004` non-Meta content `.lean` vs. `84,003` `.jsonl`).
- `google-deepmind/formal-papers-2024/contents/arxiv/2407.14091` returns HTTP 404 despite quickstart examples in `README.md`, `CONTRIBUTING.md`, and `scripts/doctor.py`.
- `google-deepmind/formal-papers-2025/journals/toc-v021a009/README.md:26` documents absent `Papers/toc-v021a009.lean` (`Papers/` holds only `toc_v021a009/`).
- `main @ 642cfe616f` has `30` case-colliding pairs (`15` `.lean` + `15` `.jsonl` pairs, `60` tracked paths total), matching open issue `google-deepmind/formal-papers#1` (cross-referenced, not duplicated).
- `scripts/Axioms.lean:324` uses `importModules ... (trustLevel := 1024) (loadExts := false)`; neither `lean_action_ci.yml` nor `pre_commit.py` invokes `leanchecker --fresh`; `formal-papers-{2024,2025,2026}` return HTTP 404 on `.github/workflows`.

---

## 3. Build, Test, Corpus & Safety Verification

- **Lean `4.36.0` Build (`warningAsError=true`, `autoImplicit=false`, `relaxedAutoImplicit=false`, `warn.sorry=true`):** `lake build` (`LEAN_NUM_THREADS=2`) succeeded (`10 jobs`, `0` warnings, `0` `sorry`, `0` custom axioms).
- **Kernel Replay (`leanchecker`):** `4/4` PASS (`rc=0`) on `PaperLib.Meta.{Compat,Audit,VacuityAudit,StyleAudit}`.
- **Full Python + Lean `unittest` Suite (`python3 -I -B -m unittest discover -s scripts -t scripts -p "test_*.py"`):** **`101/101 OK` (`21.430s`)** — all `90/90` existing tests + `11` new test methods (`4` in `test_check_source_options.py` covering `29` subcases; `6` in `test_meta_audit.py` covering `62` Lean adversarial & positive subcases; `1` in `test_pre_commit.py`).
- **3-Mode Python Matrix (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `scripts/test_check_source_options.py`: `4/4 OK` in all 3 modes.
  - `scripts/test_meta_audit.py`: `6/6 OK` in all 3 modes (`8.460s` / `12.032s` / `9.779s`).
- **`scripts/pre_commit.py --fast`:** `PASSED (4 check(s))` on patched working tree.
- **Full `PaperLib` Corpus False-Positive Check (`84,004` non-Meta `.lean` files -> `1,625` keyword candidates):** `0` non-Meta false positives from patched `check_source_options.py`.
- **Clean Patch Application:** `git diff --cached --check` clean; `git apply --check formal-papers-verifier.patch` on clean `HEAD @ 642cfe616f` -> `PASS`; `formal-papers` working tree reset clean (`git status --short` empty).
- **`UPSTREAM_PR_QUEUE.md`:** Appended `google-deepmind/formal-papers` (`STAGED`) and `GAIR-NLP/daVinci-prover` (`READY_TO_STAGE`) under §4 (`151 -> 153` queue rows).
- **Safety & Host-Hygiene Audit (`aletheia audit-check --safety-scan --include-host-hygiene`):** `PASS` (`rc=0`, `0` leaks, `0` safety findings, `0` CRLF, `0` `__pycache__`) across `scratch/upstream_prs_gdm/` (`3/3` files, plus `0` matches on internal-ID/host-path leak regex), `GDM_FORMAL_PR_STAGE_RECEIPT.md` (`1/1`), and `cartography/UPSTREAM_PR_QUEUE.md` (`1/1`, `sha256:32d9c5c5864c273897a7f566c11cbdc935b83c4f8da526ae651a95e0b67b258d`).
