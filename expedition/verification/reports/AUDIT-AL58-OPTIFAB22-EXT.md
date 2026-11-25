# AUDIT-AL58-OPTIFAB22-EXT — Cross-Family Sign-Off Audits of `Foundation-0/aletheia#58` & `aska-physical/optifab#22`

- **Report ID:** `AUDIT-AL58-OPTIFAB22-EXT`
- **Date:** 2026-11-25
- **Targets:**
  - **Target 1 (`Foundation-0/aletheia#58`):** `publish/aletheia-fast-mutate/` (`feat/parallel-mutate-workers @ 03c93302c5041f19cb75d912b1b1c269fee895ca` atop `9367a3c93b72f4996a39a5985bd500bf9211944d`, merge-base `origin/main @ d0b1f1eaeeeaa58062cfa1a28f45914c851e39a1`)
  - **Target 2 (`aska-physical/optifab#22`):** `publish/optifab-v04-p0-q-core/` (`feat/v04-p0-golden-and-q-core @ fe1fa907bcc83873d337a00ef61cc77888203b80` atop `7d879cf663b710772c7bdb40a6a44a4f54f216d8`, vs `origin/main @ 012f8bbf757849d0fffa2057ef2bb7bbb755760d`)
- **External Collaborator Provenance:**
  - **Target 1 (`aletheia#58`):** Mistral Large 4 (`mistral-large-4-0`, Mistral Vibe CLI `vibe 3.1.4`, session `bebb6bfc-a7ad-b0d1-68b7-29b0286ced2d`, strict read-only `--enabled-tools bash --enabled-tools read_file`, resumed cleanly via zero-tool `vibe --resume`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`), supplemented by PR-file `aletheia audit-check --strict-ancestors --safety-scan`.
  - **Target 2 (`optifab#22`):** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a2130d-6c35-7c50-8a27-ddb9155e8942`, strict read-only `--disallowed-tools search_replace`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`).
- **Verdict:** **Target 1 (`Foundation-0/aletheia#58`): `VERIFIED_WITH_NITS` (`0` blockers) | Target 2 (`aska-physical/optifab#22`): `VERIFIED_WITH_NITS` (`0` blockers)** — Both commits are DCO-signed, strictly additive/surgical, leave zero repo dirtiness, conflict-free against `origin/main` (`merge-tree RC=0`), pass all multi-mode isolated tests (`174/174 ×3 -I` with bit-identical stdout on `aletheia#58`; `11/11 ×4` on `optifab#22`), and kill all targeted soundness/SIGTERM mutants (`20/20` diff-line + manual `_SIGTERM_NOT_INSTALLED -> pass` on `aletheia#58`; `6/6` `7` checks on `optifab#22`).

---

## 1. Target 1 — `Foundation-0/aletheia#58` (`03c93302` atop `9367a3c9`) — **`VERIFIED_WITH_NITS`**

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` pre & post | Empty, `0` `__pycache__` | Clean working tree; `/tmp/al58_mut_verify` removed |
| DCO & Diffstat | `Signed-off-by: shahid arifuddin`; `2` files `+77/-12` | Full PR vs `d0b1f1ea`: `3` files (`cli.py +2`, `mutator.py 295`, `test_mutator_parallel_workers_r5.py 578`), `+839/-36`; `0` stray `@/tmp`/draft files |
| `git merge-tree HEAD origin/main` | **`RC=0`** (`984067bce5a24d44be01040955bd8fb0911d53fb`) | Conflict-free (`refs/pull/{32,34,35,96,97,98}/head` absent locally — Nit `N1`) |
| Sentinel & Signal Soundness | `PASS` | `_SIGTERM_NOT_INSTALLED = object()` (`:1092`); `_install_sigterm_raise()` catches `(ValueError, OSError)` returning sentinel (`:1102-1108`); `run_mutation_suite` installs for `workers >= 1` (`:1211-1213`); `finally:` restores iff `is not _SIGTERM_NOT_INSTALLED` (`:1367-1369`); `test_06` tests ENOSPC `SNAP_COPY_FAILED`, worker-thread fallback, restoration & live subprocess `SIGTERM` (`0` snaps leaked) |
| `test_mutator_parallel_workers_r5.py` (`×3 -I`) | **`6/6 OK ×3`** | `-I -B` (`4.181s`), `-I -O -B` (`4.164s`), `-I -B -W error` (`3.703s`), `rc=0` |
| Isolated Mutants (`/tmp/al58_mut_verify`, cleaned) | **`KILLED`** | (a) Manual `return _SIGTERM_NOT_INSTALLED -> pass` killed (`failures=1, rc=1, ValueError` in `test_06`); (b) live `aletheia mutate aletheia/mutator.py --max-mutants 0 --workers 4` (`59` sites `25/34` overall): **full PR diff `20/20 KILLED, 0 SURVIVED`**; `03c93302` diff lines have `0` un-tested guard sites |
| `tests/run_all.py` (`×3 -I`) | **`174/174 OK ×3`** | Bit-identical stdout SHA-256 `e96065046abf4740ffb026fe2963883c919a24087df810cc3f741eef6a20548a` (`32.0s / 31.8s / 32.0s`) |
| `twin-check` | `PENDING` vs `cave-s20c` (`7 OK / 2 PENDING`) | Default sibling `cave-expedition` (`4 OK / 5 DRIFT`, pre-`#1`) vs `--cave-root ../cave-s20c-physical-telemetry` (`7 OK / 2 PENDING`) |
| `aletheia audit-check` | **`3/3` PR files `PASS` (`safety=0`)** | Repo scan (`231` files, `86 .py`, `22 .json`): `r4=2/2`, `crlf=0, pycache=0, leak=0, syntax=0, bare_assert=0, ancestors=0, path=0, symlink=0`; `48` `safety-scan` findings (`5` undecodable) reside exclusively in `8` untouched `origin/main` files (`CHANGELOG.md`, `adapters/*`, `prompts/*`, `spec/LAWS_AND_GATES.md`, `tests/test_safety_r5.py`) |

- **Push-Phase Nits (`0` Defects):** `N1` fetch `refs/pull/{32,34,35,96,97,98}/head` on live remote if cross-PR `merge-tree` is needed before push (already checked locally at `#2903`); update PR `#58` body stats to `+839/-36` and `20/20` diff-line mutants killed without stray local `@/tmp/afx/pr58-comment.md` artifact.

---

## 2. Target 2 — `aska-physical/optifab#22` (`fe1fa907` atop `7d879cf6`) — **`VERIFIED_WITH_NITS`**

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` pre & post | Empty | Clean tree; `/tmp/optifab22_verify` removed |
| DCO & Diffstat | `Signed-off-by: shahid arifuddin`; `4` files `+132/-3` | `.github/workflows/verify.yml`, `optifab/q/canon.py`, `optifab/q/interval.py`, `tests/test_optifab_v04_p0_q_core.py`; full PR vs `origin/main` (`012f8bbf`): `12` files `+2390`; `0` modified bytes on `tests/golden/*.json`, `verify.py`, `formal/`, `data/`, `results/`, `docs/` (`3` new golden files) |
| `git merge-tree --write-tree` | **`RC=0`** vs `origin/main` & PR `#12` (`6f5f65a8`) | Tree `8d705ae849233818f939eeaeec25d3146a8734df` (`origin/main`) & `bf72548fdbb97d2861fa5200c4f60ac1493e33f3` (`#12`) |
| Workflow, Domain & Oracle Audit | `PASS` | `verify.yml`: Python `3.10–3.14` runs `test_optifab_v04_p0_q_core.py` in `-I -B`, `-I -O -B`, `-I -B -W error` (`0` `/home/`/`/Users/`); `exp_q` `|x| <= 500` vs `ln_q` `MAX_INPUT_BITS` (`RANGE_ERROR` on `qi_exp(ln_q(10^300))`); `MAX_INT_DIGITS == 78`; 130-digit `Decimal` oracle + `terms in {4,6,8,24}` / `qi_pow(terms=6)` containment |
| `test_optifab_v04_p0_q_core.py` (`×4`) | **`11/11 OK ×4`** | `-I -B`, `-I -O -B`, `-I -B -W error`, `env -i PATH=/usr/bin:/bin PYTHONDONTWRITEBYTECODE=1 python3 -I -B` (empty stdout SHA `e3b0c44298fc`) |
| Isolated Soundness Mutants (`6/6`, `7` checks) | **`6/6 KILLED` (`rc=1`)** | `M01` drop `tail`, `M01b` drop `abs_tail`, `M08` drop `ZERO_PIVOT`, `M09` accept `d_i == 0`, `M10` skip upper triangle, `M14` accept `p^T b == 0` in BOTH `verify_farkas_ineq` & `verify_farkas_eq` |
| `render_map.py`, `verify.py`, Hardening | `PASS` | `tools/render_map.py` in `/tmp` copy: `DOCS_DIFF=0`; venv `python -B verify.py`: `rc=0`; `tests/test_nan_and_zoneb_hardening.py`: `11/11 OK` |
| `aletheia audit-check` | **`PASS`** on PR suite | `test_optifab_v04_p0_q_core.py` passes R4 (`83` files, `24 .py`, `0` bare asserts, leaks, CRLF, symlinks, safety); pre-existing `verify.py` (0-byte diff) imports `sympy`, hence fails system-`-I` R4 while passing CI plain/venv `python` |

- **Push-Phase Nits (`0` Defects):** Trim unlinked `REVIEW-*` tags from PR `#22` body (`L1`); keep `verify.py` invoked in the `sympy`-installed CI env as configured in `.github/workflows/verify.yml`.
