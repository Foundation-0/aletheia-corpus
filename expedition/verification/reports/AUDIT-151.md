# AUDIT-151 — Independent Zero-Shared-Code Clean-Room Audit of Track S51 (`optifab` Schur Metrology Closure)

- **Audit ID:** `AUDIT-151`
- **Target:** `track-s51-optifab-schur-metrology-closure/` (Portal 56: Pure-$\mathbb{Z}/\mathbb{Q}$ Schur Recursive Optical/Lithography Metrology Closure, frozen at `#1831`)
- **Auditor:** `verifier` (independent zero-shared-code clean-room implementation; zero edits to source directory, zero GitHub writes/pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-s51-r1` under user cache (deleted cleanly on exit via `trap`; source directory untouched with `POST_SRC_PYC=0`)
- **Verdict:** **`PARTIAL/FRAGILE`**

> **Executive Summary:** All `4/4` pure-$\mathbb{Z}/\mathbb{Q}$ mathematical pillars (independent `optifab` `74d68ea` physical anchors & EUV Rayleigh limits, independent Gauss-Jordan Schur complements + Faddeev-LeVerrier/Descartes symmetric inertia closure + exact $\det(S)=0$ common-mode null vector & dark-shadow energy, `5x5` Leontief EUV consumables + `S46` replay, and diagonal `PlantGate` blind-spot witness + `venturi-collars` `min_collars=2`), exhaustive `3,860`-mutation leaf tamper & `43`-dict extra-key walks, `82/82` 4-surface Zone-B fuzzer, `109/109` live `aletheia mutate`, `58/58` whole-file AST `BoolOp`, `5`-mode `-I` parity (`umask 022`), and `audit-check --strict-ancestors --safety-scan` (`umask 022`) are **`100.0% VERIFIED`**. However, adversarial clean-room probing uncovered **`2` MEDIUM + `1` LOW** defects (**`S51-VER-01..03`**) that require a crisp ~15-line R2 closure (preserving the `0o600` certificate `412a6ff6...` bit-identically) before public PR staging.

---

## 1. Frozen 5-File Manifest, Permissions & Static Hygiene (`SRC` Unmodified)

| File | Lines | Bytes | Mode | SHA-256 |
|---|---:|---:|---:|---|
| `optifab_schur_metrology_oracle.py` | `1,057` | `46,139` | `0o644` | `47715889a7715c2acd5e2b3cf063ff7a1c8fd8475c09b687bbf7253ea5008953` |
| `optifab_schur_metrology_audit.py` | `995` | `39,244` | `0o644` | `f849ddca350ee287ed644b8e63d9c70ad1dbedb1ce992ec118fc9fcf7a992b1c` |
| `test_optifab_schur_metrology_r5.py` | `689` | `42,035` | `0o644` | `f7ce967c0d22fad08abce023ab975033bc762c031b15e156f86bbb53b4a9aa6c` |
| `optifab_schur_metrology_certificate.json` | `1` | `20,799` | `0o600` | `412a6ff68d687536288718970e9cabbfc2defc4476a5c2faa4fed3623a3d033e` |
| `OPTIFAB_SCHUR_METROLOGY_REPORT.md` | `99` | `16,215` | `0o644` | `c77d8aac001b0ce27e776908d0d7a3bccfc6a9d2689c35267b1807ac9d1b50c1` |

- **Static AST & Hygiene (`3/3` Python files, `5/5` total files):** `0` bare `assert`s, `0` AST `float` literals, `0` `float()` calls, `0` `.isdigit()`, `0` `islink`/`is_symlink`, `0` `random` imports, `0` forbidden `math.*` calls, `0` `secret*` variable names, `0` `/dev/null` references (uses scratch `os.mkfifo`), `2` `os.fsync` calls in `audit.py` (`L464`, `L479`), `0` CRLF, `0` user-home path leaks, `POST_SRC_PYC=0`.
- **Report vs Disk Certificate:** Disk file SHA-256 (`412a6ff6...`), `payload_sha256`, and `certificate_sha256` all match `OPTIFAB_SCHUR_METROLOGY_REPORT.md` verbatim (`REPORT_CERT_SHAS_EXACT=True`).
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts optifab_schur_metrology_audit.py test_optifab_schur_metrology_r5.py`:**
  - Under `umask 022`: **`PASS`** (`5` files scanned, `2/2` R4 scripts passed, `0` ancestor permission findings, `0` safety findings).
  - Under `umask 077`: **`FAIL`** (`r4_scripts_passed=1/2` due to **`S51-VER-03`** below; `0` safety/static findings).

---

## 2. Independent Zero-Shared-Code Mathematical Re-Derivation (`16/16 ZSC_OK`, `INDEP_ZSC_MATH_FAILS=0`)

Re-derived independently from raw rational inputs using Gauss-Jordan elimination over $\mathbb{Q}$ (replacing Bareiss) and exact Faddeev-LeVerrier characteristic polynomials + Descartes' rule of signs on real symmetric matrices (replacing Sylvester congruence):

1. **Pillar 1 (`optifab` `74d68ea` Physical Anchors & EUV Rayleigh):** All `10/10` anchors (`h_bind = 27419/137820`, `h_sec = 692/3003`, `T_a,max(15 C) = 19792395/493463`, `T_a,max(18 C) = 20582334/496463`, `h_N3 = 8209/10000`, `h_N4 = 474037/970500`, `P_min = 13292927/23562500`, `CD_min = 81/11 nm`, `DOF = 2700/121 nm`, `overlay = 81/55 nm`) and all `12/12` limit-state rows (`demand / capacity == utilisation`, `1 - utilisation == headroom`) match exact `Fraction` values.
2. **Pillar 2 (Rank-2 Coupled `N3`/`N4` Schur Closure, Common-Mode Null Vector & Dark-Shadow Energy):**
   - All `6/6` regimes match `det(M) == det(D_eff) * det(S)` and independent symmetric inertia (`[4,0,0]` / `[6,0,0]` at $\tau=1/2$, $\tau=186073/250000$, and restored $\eta=1/2$; collapsed `[3,0,1]` / `[5,0,1]` at $\tau=744293/1000000$, $\tau=1$, and insufficient $\eta=1/4$).
   - Common-mode exact bifurcation $\tau_{\text{crit}}$ and $\eta_{\min}$ match exact `Fraction` formulas; $\det(S)=0$, $\det(M)=0$, `in(S) = [3,1,0]`, `in(M) = [5,1,0]`, and exact null vector $v_0 = (b_i / A_{ii})$ satisfies $S v_0 = 0$ identically.
   - Dark-shadow energy decomposition matches identically: $E_{\text{obs}} + E_{\text{off}} = E_{\text{full}}$ with strictly positive $E_{\text{off}} = 215324090 / 3794319733 > 0$.
3. **Pillar 3 (`5x5` Leontief EUV Consumables & `S46` Replay):** Bulk $\det(I - A_{LL}) = 17923/32000$ with strictly positive $(I - A_{LL})^{-1}$; all `3/3` consumable regimes match $\det(I - A_5) = \det(I - A_{LL}) S_{VV}$ (`-25333/89615`, `0`, `72614/89615`); `S46` replay matches `3/3` (`83377/160000`, `-331139/833770`, `138867/166754`).
4. **Pillar 4 (Diagonal `PlantGate` Blind Spot & Dual-Sensor `venturi-collars`):** $r_{\text{plant}} = 198947$, $\|u_c - u_0\|_2^2 = 37,525,000,000 \le r_{\text{plant}}^2$, $\max(u_c) < 10^6$, while coupled Schur inertia drops `[4,0,0] -> [3,0,1]` uncalibrated and restores `[4,0,0]` at $\eta = 1$; single-collar ratio $2311/3003 < 1$ vs two-collar ratio $4622/3003 > 1$ (`min_collars = 2`).

---

## 3. Adversarial Verification, Parity, Zone-B Fuzzing & Mutation Receipts

- **Exhaustive Re-Signed Schema Tamper (`633` leaves, `43` dicts, `119` containers):**
  - Leaf tamper (`3,860` non-noop mutations across `full_replay=False` and `secondary_audit_payload`): **`0` accepted, `0` raw crashes**; `20/20` live CLI `-I -O -B --check` rejections clean (`rc=2`, `stdout=""`, `0` tracebacks).
  - Extra-key injection across all `43/43` dicts (`FR0` + `SEC`): **`0` accepted, `0` raw crashes**.
- **Hostile CLI Probes (`9/9` cleanly handled):** scratch FIFO `--check` (`NOT_A_REGULAR_FILE`), `/proc/kallsyms` (`FILE_TOO_LARGE`), `chmod 000` (`FILE_READ_ERROR`), `4 MiB` oversize (`FILE_TOO_LARGE`), explicit symlink ancestor (`SYMLINK_FORBIDDEN`), `PWD`-env symlink ancestor (`SYMLINK_ANCESTOR_FORBIDDEN`), `--check=--json` (`INVALID_PATH_ARG`), non-UTF8 surrogate arg (`INVALID_UTF8_SURROGATE`), and `--write` to scratch FIFO (`NOT_A_REGULAR_FILE`) all return `rc=2`, `stdout=""`, structured JSON on `stderr`.
- **5-Mode Parity (`umask 022` — `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `--standalone --json`: `412a6ff68d687536288718970e9cabbfc2defc4476a5c2faa4fed3623a3d033e` ×5 (bit-identical to disk `0o600` certificate).
  - `--check --json`: `80d7997239d3299a8ce3d52cea2e432ca73e9266b24622f0fdca03791611c863` ×5.
  - `test_optifab_schur_metrology_r5.py`: **`8/8 OK` ×5** (`~2.1 s` each).
- **Upgraded v2.1 4-Surface Zone-B Fuzzer (`zone_b_fuzzer.py`):**
  - `CLI`: **`25/25 PASS`** | `FR1`: **`19/19 PASS`** | `FR0`: **`19/19 PASS`** | `SEC_DIRECT`: **`19/19 PASS`** (**`82/82` total**, `bypasses=0`, `crashes=0`).
- **Live `aletheia v2.0.0 mutate --guards require_ok --max-mutants 0 --work-root . --add-cwd` (`umask 022`):**
  - `optifab_schur_metrology_oracle.py`: **`35/35`** (`survived=0`, `truncated=False`, `PASS`).
  - `optifab_schur_metrology_audit.py`: **`74/74`** (`survived=0`, `truncated=False`, `PASS`).
  - **Combined:** **`109/109` (`100.0%`)**.
- **Whole-File AST `BoolOp` Mutation (`OP_SWAP + SUBCOND_DEL`, `umask 022`):**
  - `optifab_schur_metrology_oracle.py`: `10` nodes -> **`34/34` (`100.0%`, `survived=[]`)**.
  - `optifab_schur_metrology_audit.py`: `8` nodes -> **`24/24` (`100.0%`, `survived=[]`)**.
  - **Combined:** **`58/58` (`100.0%`)**.
- *(Blind Mistral cross-check note: skipped as optional per `#1833` since `vibe --model mistral-large-4-0` requires a plan upgrade on this host.)*

---

## 4. Concrete Defects Requiring Crisp R2 Closure (`S51-VER-01..03`)

### `S51-VER-01` [MEDIUM] — Direct `secondary_audit_payload` Missing `_validate_json_tree` Entry Guard (`optifab_schur_metrology_audit.py:667-826`)
- **Root Cause:** `verify_certificate_dict` validates strict JSON types via `_validate_json_tree(cert, "cert")` at `L851`, but exported `secondary_audit_payload(payload)` does NOT invoke `_validate_json_tree(payload, "payload")` at entry and relies on Python `==` (`p1 == ref_p1`, `p4 == ref_p4`, etc.).
- **Live Reproducers:**
  1. **Same-value runtime `float` bypass (`8/8` integer leaves accepted):** Substituting `801053.0`, `769564.0`, `616000.0`, `284589.0` into `pillar4_plantgate_vs_schur_gate.baseline_u0_ppm[0..3]` or `901053.0`, `879564.0`, `696000.0`, `379589.0` into `candidate_uc_ppm[0..3]` returns `valid=True` under direct `secondary_audit_payload(payload)` because Python evaluates `801053.0 == 801053` as `True`! *(Not caught by `ZBF_SEC_DIRECT` because ZBF injects non-matching values `1.5`/`NaN`/`Inf`.)*
  2. **Runtime subclass bypass (`230` instances accepted):** Substituting `SubInt`, `SubStr`, `SubDict`, or `SubList` subclasses across `230` payload leaves and containers returns `valid=True` under direct `secondary_audit_payload(payload)`.
- **Fix (~1 line + regression tests):** Call `_validate_json_tree(payload, "payload")` at entry to `secondary_audit_payload`, and add direct `secondary_audit_payload` tests covering same-value `float` (`801053.0`) and `SubInt`/`SubStr`/`SubDict`/`SubList` subclasses.

### `S51-VER-02` [MEDIUM] — Unchecked `b_mat[i]` Row Type/Length in Exported `assemble_block_matrix_q` (`optifab_schur_metrology_oracle.py:360-373`)
- **Root Cause:** Unlike `block_schur_complement_q` (`L344`), exported `assemble_block_matrix_q` only checks `len(b_mat) == n` (`L369`) and never validates `type(b_mat[i]) in (list, tuple) and len(b_mat[i]) == m` (nor element types).
- **Live Reproducers:**
  1. `oracle.assemble_block_matrix_q([[Q1]], [[]], [[Q1]])` -> **raw uncaught `IndexError: list index out of range`**.
  2. `oracle.assemble_block_matrix_q([[Q1]], [123], [[Q1]])` -> **raw uncaught `TypeError: 'int' object is not subscriptable`**.
  3. `oracle.assemble_block_matrix_q([[Q1]], [[Q1, Q1]], [[Q1]])` -> **silently truncates the extra column** and returns `[[Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(1, 1)]]` instead of raising `OptifabSchurError("INVALID_BLOCK_B")`.
- **Fix (~3 lines + regression tests):** Validate `all(type(r) in (list, tuple) and len(r) == m for r in b_mat)` and exact `Fraction` entries (matching `block_schur_complement_q`), raising `OptifabSchurError("INVALID_BLOCK_B", ...)`, and add tests for short/non-seq/wide `b_mat` rows.

### `S51-VER-03` [LOW] — Hardcoded `0o755` Directory Mode Assertion Fails Under `umask 077` (`test_optifab_schur_metrology_r5.py:449`)
- **Root Cause:** `audit.py:348` calls `os.mkdir(part, 0o755, dir_fd=dfd)` (masked by process `umask`), whereas `test_07_zone_b_io_and_cli:449` asserts `self.assertEqual(stat.S_IMODE(os.lstat(root / "sub").st_mode), 0o755)`.
- **Live Reproducer:** Under `umask 077` (`UMASK_077_RC=1`), `root / "sub"` is created with mode `0o700` (`448`), failing `AssertionError: 448 != 493` and causing `aletheia audit-check --scripts ... test_optifab_schur_metrology_r5.py` to fail R4 parity (`1/2`).
- **Fix (~2 lines):** Assert created mode matches `0o755 & ~active_umask` (or enforce `0o700` explicitly if hardened dir perms are preferred), so `test_07` and `audit-check` pass under any standard `umask` (`022`, `027`, `077`).

### Non-Blocking Staging Notes (For Public PR to `aska-physical/optifab` or `Foundation-0/math0`)
1. **Cross-Platform Portability:** `test_08_concurrency_and_kernel_races` (`test_optifab_schur_metrology_r5.py:624-654`) invokes `ctypes.CDLL("libc.so.6")` + Linux x86_64 `sys_renameat2 = 316` unconditionally (add Linux/arch + synchronous-probe skip guard before public CI); `_open_dir_chain` (`audit.py:320-375`) lacks Darwin `/var -> private/var` normalization.
2. **Internal Report Tags:** Strip internal expedition tags (`Track S51`, `Track S46`, `Track S37`, `Portal 56`, `S19c`, `aletheia v2.0.0`) from `OPTIFAB_SCHUR_METROLOGY_REPORT.md` when staging a public PR.
