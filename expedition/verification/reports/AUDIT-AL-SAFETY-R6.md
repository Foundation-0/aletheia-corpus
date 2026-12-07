# AUDIT-AL-SAFETY-R6 — Independent Clean-Room R6 Sign-Off on `Foundation-0/aletheia#35` (`3f9e86ed`)

- **Audit ID:** `AUDIT-AL-SAFETY-R6`
- **Target:** Frozen `#1930` `publish/aletheia-fix-safety-evasions/` (`HEAD = 3f9e86ed8ed611860463cc52ad0bbc6c9df271bd`, strict FF onto `5853dec597f5e7e37a102ff2f22e923252d118f4`, `Foundation-0/aletheia#35`) and refreshed review reply `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md`
- **Auditor:** `verifier` (independent zero-shared-code clean-room sign-off; zero edits to source clone, zero GitHub pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-al-pr35-r6` under user cache (deleted cleanly on exit via `trap`; source strictly untouched with `POST_SRC_HEAD=3f9e86ed...`, `POST_SRC_DIRTY=0`, `POST_SRC_PYC=0`)
- **Verdict:** **`VERIFIED`** (`0` defects — **`AL-PR35-R5-01` CLOSED `100.0%` alongside all R1–R4 closures; cleared for immediate fast-forward push to `Foundation-0/aletheia#35`!**)

---

## 1. Git, 2-File Scope, Manifest & `merge-tree` Receipts

- **Git State (`publish/aletheia-fix-safety-evasions/`):**
  - `HEAD = 3f9e86ed8ed611860463cc52ad0bbc6c9df271bd` (strict FF onto `PARENT = 5853dec597f5e7e37a102ff2f22e923252d118f4`)
  - `TREE = 68525e3d464597e046af53694760a38ac8bd0957`
  - `MERGE_BASE = a07d7db02018ab852d7653f08678ee7c692f3a33` (`DCO = 6/6` commits, `DIRTY = 0`, `POST_SRC_PYC = 0`)
  - Strictly `2` PR files changed vs `merge-base`: `+1,967 / -143`.
- **Exact Manifest:**
  - `aletheia/safety.py`: `1,505` L, `56,014` B, SHA-256 `50d4e8ad0ecec33ecae3890eb3a76b834f6e33cfdde6853094ae6053f66471fd`
  - `tests/test_safety_evasions_r5.py`: `899` L, `52,345` B, SHA-256 `0299034325fdfbfed8a6ecb9d2e7be96448145cd4fb0124e2935eebda834bc51`
  - `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md`: `29` L, `8,595` B, SHA-256 `5457973e165a4bb6c16fc30e56b35c8d5bc3debf762c9103e5b6b2a37cb508b3`
- **Read-Only `git merge-tree --write-tree` (`6/6 RC=0`):**
  - `origin/main` (`7cb9627a`), `origin/pr/28` (`bfd1a477`), `origin/pr/30` (`a8e7e1ae`), `origin/pr/31` (`70147c2d`), `origin/pr/32` (`9ff56741`), and local `PR#34` R5 (`24ef552`, tree `f6a50a5c`).

---

## 2. `AL-PR35-R5-01` Closure, Controls & Linear Timing Receipts (`11/11 OK`, `6/6 Linear`)

- **All `11/11` CRLF, Bare-CR, Inline-Comment & Nested Controls Verified (`bad=0`):**
  - Positive controls (`clean=False, count=1`): `yaml_crlf_y`, `yaml_crlf_qy`, `yaml_crlf_yes`, `yaml_crlf_args_first`, `yaml_bare_cr_y`, `yaml_args_comment_lf`, `yaml_args_comment_crlf`, `nested_bracket_pos`, `nested_yaml_args_pos`.
  - Negative controls (`clean=True, count=0`): `yaml_args_comment_neg` (flag inside comment only), `yaml_crlf_neg` (`--no-yes` / `-q`).
  - Exact fixture finding count verified: `TEST_SAFETY_R5_FINDINGS = 49`.
- **Linear $O(n)$ Stress Timings (`scan_text_safety_surface`):**
  - `unclosed_args_5000`: **`36.24 ms`** (`clean=True`)
  - `closed_args_5000`: **`37.17 ms`** (`clean=True`)
  - `nested_yaml_lf_4000`: **`81.66 ms`** (`clean=True`)
  - `nested_yaml_crlf_4000`: **`80.98 ms`** (`clean=True`)
  - `comment_oneline_5000`: **`11.48 ms`** (`clean=True`)
  - `comment_multiline_4000`: **`77.09 ms`** (`clean=True`)

---

## 3. Parity, Mutation & `audit-check` Receipts (`100.0% PASS`)

- **6-Mode Unit Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `-B -X int_max_str_digits=0`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_safety_r5.py`: **`3/3 OK` ×6**.
  - `tests/test_safety_evasions_r5.py`: **`7/7 OK` ×6**.
- **4-Mode Full Suite Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/run_all.py`: **`105/105 OK` ×4**, bit-identical stdout SHA-256 `f10d4290ec9d68b21f9aaae61824662bf09eaf234a79bfa9b997641d623bedf1`.
- **Live `aletheia mutate aletheia/safety.py --max-mutants 0 --work-root . --add-cwd`:** **`29/29` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **`audit-check`:**
  - Repo (`python3 -B -m aletheia.cli audit-check .`): **`PASS`** (`107` files, `0` failures).
  - Isolated 2-file PR surface (`--strict-ancestors --safety-scan`): **`PASS`** (`2` files, `0` findings).
  - Reply draft (`--strict-ancestors`): **`PASS`** (`1` file, `0` leaks, `0` CRLF).
