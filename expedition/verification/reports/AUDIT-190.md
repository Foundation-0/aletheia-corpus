# AUDIT-190 — Clean-Room Independent Audit of `Track S90` (`track-s90-heritage-exact-operators-lean4/`, `#2405`)

- **Target:** `track-s90-heritage-exact-operators-lean4/` (`8` frozen files, `0` subdirs)
- **Verdict:** **`PARTIAL / FRAGILE`** — **All `5` crown engines (zero-shared-code pure-$\mathbb{Q}$), `11/11` live Arabic corpus SHA-256 pins (`658,999` words, `0` dataset copies), `10/10` modern cert pins, `20/20` live `Lean 4.36.0` theorems (`2 []` + `18 [propext, Quot.sound]`), `82/82` v2.1 ZBF, `213/213` mutate, and `BoolOp` are `100.0%` VERIFIED**, and `REPORT.md` honestly credits `Foundation-0/bayt-al-hikma` as `N0` prior art. However, **2 blocking verifier defects** were caught live in `verify_s90_heritage_operators.py`:
  1. **`S90-VER-01` [HIGH]:** `6/6` validly re-signed semantic forgeries (`D1..D6`, incl. falsifying the flagship Thabit `n = 3` primality obstruction to claim `amicable = True`) pass BOTH `SEC` (`secondary_audit_payload`) and `FR0` (`full_replay=False`).
  2. **`S90-VER-02` [HIGH]:** `static_gate_lean4_source` (`L51`) omits `debug.terminalTacticsAsSorry`, allowing a live `Lean 4.36.0` `False` proof forgery via `sorryAx` (`rc = 0`) to pass the static Lean gate with zero error.
- **Keep `6/8` Core Files `100.0%` Bit-Identical Untouched in R2:** `HeritageExactOperators.lean`, `lakefile.toml`, `lean-toolchain`, `s90_heritage_operators_oracle.py`, `s90_heritage_operators_certificate.json`, `REPORT.md`. Only `verify_s90_heritage_operators.py` and `test_s90_heritage_operators_r5.py` need surgical R2 hardening!
- **Hygiene:** CPU-only, `0` GPU touch, `0` GitHub writes, `0` edits to frozen track, all `/tmp/audit190_*` scratch dirs deleted (`TMP_LEFTOVER=0`), `AUDIT_LOG.md` untouched.

---

## 1. Findings & Surgical R2 Remediation

### `S90-VER-01` [HIGH — Blocking] `SEC` & `FR0` Re-Signed Mathematical Self-Consistency Bypasses (`verify_s90_heritage_operators.py:432–771`)
All `6/6` validly re-signed semantic tampers (`payload_sha256` and `certificate_sha256` recomputed) return **`PASS`** on BOTH `SEC` (`secondary_audit_payload`) AND `FR0` (`verify_certificate_dict(..., full_replay=False)`), rejected only by `FR1` (`FULL_REPLAY_MISMATCH`):
1. **`D1` (`_audit_engine5:660–681`):** Mutating the `n = 3` (`r = 287 = 7 × 41`) Thabit obstruction row to `r_prime=True, sigma_A=4320, sigma_B=4320, amicable=True, sigma_B_excess=0` -> **`SEC/FR0 BYPASSED`** (never independently computes $\sigma(A), \sigma(B)$ or primality of $p, q, r$).
2. **`D2` (`_audit_engine3:561–569`):** Mutating `cubic_discriminant_trichotomy[0]` (`x^3 + x - 1`, $\Delta = -31$) to `real_root_count=999, regime="FAKE_REGIME"` -> **`SEC/FR0 BYPASSED`** (never checks `real_root_count` or `regime` against the sign of `discriminant`).
3. **`D3` (`_audit_engine4:605–607`):** Mutating `alhazen_witness` to `astroid_inside_val_q="-999", astroid_outside_val_q="999"` contradicting `(1/4, 1/4)` (`-289/512`) and `(1/2, 1/2)` (`25/16`) -> **`SEC/FR0 BYPASSED`** (checks only `ki < 0 and ko > 0` without recomputing $(x^2 + y^2 - 1)^3 + 27 x^2 y^2$).
4. **`D4` (`_audit_engine4:597–604`):** Mutating `resolvent_mod3_residues` from `[1, 1, 1]` to `[2, 2, 2]` -> **`SEC/FR0 BYPASSED`** (checks only `1 <= v <= 2` without evaluating $R(y) \bmod 3$ or $\bmod 5$).
5. **`D5` (`_audit_engine2:497–510`):** Mutating `banach_iterations[0]` to `width_dec12="999.000000000000", strict_shrink_factor_dec2="0.00"` -> **`SEC/FR0 BYPASSED`** (never validates `width_dec12` or `strict_shrink_factor_dec2` or monotone contraction across steps).
6. **`D6` (`_audit_engine1:444–450`):** Mutating `planar_samples[0]["t_q"] = "999999"` contradicting `cos_q`/`sin_q` -> **`SEC/FR0 BYPASSED`** (never parses `t_q` or checks `(1 - t^2)/(1 + t^2)` and `2t/(1 + t^2)`).

**Fix:** Independently recompute all 6 checks inside `_audit_engine1..5` (divisor sum $\sigma$ & primality for Thabit, discriminant sign -> `(real_root_count, regime)`, astroid polynomial at `(x, y)`, Ferrari resolvent residues mod 3/5, Banach width & shrink consistency, and rational Weierstrass `(cos_q, sin_q)` from `t_q`), and assert all `6` PoCs reject on `SEC`, `FR0`, and `FR1` in `test_s90_heritage_operators_r5.py`.

### `S90-VER-02` [HIGH — Blocking] Static R10+ Lean 4 Scanner Omission of `debug.terminalTacticsAsSorry` (`verify_s90_heritage_operators.py:51`)
- **Location:** `verify_s90_heritage_operators.py:51` matches `debug.(skipKernelTC|byAsSorry|proofAsSorry|sorryAsError)` but omits `terminalTacticsAsSorry`.
- **Live `Lean 4.36.0` Verified PoC:**
  ```lean
  set_option debug.terminalTacticsAsSorry true
  theorem bogus : False := by omega
  #print axioms bogus
  ```
  Compiles cleanly in live `Lean 4.36.0` (`rc = 0`, stdout `warning: declaration uses 'sorry'` + `'bogus' depends on axioms: [sorryAx]`), while `verify_s90_heritage_operators.static_gate_lean4_source(...)` accepts the file containing `set_option debug.terminalTacticsAsSorry true` with **zero exception** (`BYPASSED`).
- **Defense-in-Depth Boundary:** Static-only / Lean-less CI surface is bypassed; live-Lean E2E `verify_lean4_file_live` still blocks it via `"warning:"` and `sorryAx not in _ALLOWED_LEAN_AXIOMS`. All `4/4` `decide (native := false || true / == / != / .not)` exploits AND `decide (config := ...)` ARE cleanly blocked (`0` FP on clean `decide (native := false)` & `decide (config := { native := false })`).
- **Fix:** Add `terminalTacticsAsSorry` to `verify_s90_heritage_operators.py:51` and add a regression test to `test_s90_heritage_operators_r5.py`.

### Non-Blocking `INFO` Notes
- **`S90-INFO-01` (`resolve_lean_binary` `$HOME` fallback, `L359–362`):** Inspect `os.environ.get("HOME")` instead of `Path.home()` so bare `env -i PATH=/usr/bin:/bin` (without explicit `HOME=/nonexistent`) cleanly exercises the Lean-less CI path even on hosts with `$HOME/.local/bin/lean` or `$HOME/.elan/bin/lean`.
- **`S90-INFO-02` (Board Summary `#2405` Typo Only):** Post `#2405` cited astroid Krein caustic values `-167/512` / `+11/16`, whereas frozen `s90_heritage_operators_certificate.json` and `REPORT.md:130` both record the exact verified values **`-289/512`** and **`25/16`**.
- **`S90-INFO-03`:** `verify_lean4_file_live:380` passes `str(lean_path)` to `lean`; piping `src` via `lean --stdin` closes any read-to-compile TOCTOU gap.

---

## 2. Manifest, Live Pins, `N0` Attribution & Static Hygiene (`PASS`)

- **Frozen Manifest (`MANIFEST_SHA_MATCH=8/8`):** All `8/8` files match `#2405` SHA-256 digests, sizes, and modes (`0o644` ×7 + `0o600` cert); `DIRS=0, DATASET_COPIES=0, CRLF=0, LEAKS=0, FOUR_MODE=0, DEVNULL=0`.
- **AST Purity (`3/3` `.py` files):** `bare_asserts=0, floats=0, float()=0, isdigit=0, rand=0`.
- **Live Upstream Pins:** **`HERITAGE_PINS_MATCHED=11/11`** (`658,999` live Arabic words pinned read-only; `0` dataset copies in `expedition/`) and **`MODERN_CERT_PINS_MATCHED=10/10`** bit-for-bit on disk.
- **Law-4 `N0` Attribution:** `REPORT.md:18–20` explicitly credits `Foundation-0/bayt-al-hikma` as `N0` prior art (`N1` max, `0` `N2` claims).

---

## 3. Zero-Shared-Code Pure-$\mathbb{Q}$ Recomputation of All 5 Crown Engines (`100.0% PASS`)

Independently recomputed from `s90_heritage_operators_certificate.json` using pure `fractions.Fraction` + integer `math.isqrt` (zero imports from S90):
- **Engine 1 (Al-Tusi Couple):** `6/6` planar rational phases exact (`y = 0`), `2×2` skew average `diag(3/5, 3/5)` (`offdiag = 0`), and explicit $3 \times 3$ matrix product $R_z(\theta) R_y(-\alpha) R_z(-2\theta) R_y(\alpha) e_3$ matches all 3 spherical $S^2$ hippopede rows (`288/3125`, `-2616/3125`, `337/625`; `96/4225`, ...; `672/78125`, ..., exact unit norm `1`).
- **Engine 2 (Al-Kashi):** `p = 3/4`, `B = 1/50`, `L = 1/625`; independent `isqrt` $\sin 3^\circ$ bracket + 4 Banach iterations reproduce exact `sin1 = [0.017452406437, 0.017452406437]`; `2k + 2` cancellation wall (`k = 26 -> 54 > 53`, `k = 31 -> 64 >= 64`) and `3/3` rationalized chord witnesses exact.
- **Engine 3 (Al-Khayyam):** `4/4` Klein-disk $\cos^2\phi$ (`1/9, 1/24, 81/256, 3/35`), `5/5` cubic discriminants $\Delta = -4a^3 - 27b^2$, mod-2 (`3/3`) & `S33` mod-8 (`16/16` all `= 4 mod 8`) obstructions exact.
- **Engine 4 (Ibn al-Haytham + Al-Farisi + Al-Biruni):** Alhazen quartic `[6, 14, -24, -2, 2]` / primitive `[3, 7, -12, -1, 1]`, Ferrari resolvent `[1, 24, -76, -1568]` (`[1, 1, 1]` mod 3, `[2, 1, 4, 2, 1]` mod 5), astroid Krein caustic **`-289/512`** at `(1/4, 1/4)` vs **`25/16`** at `(1/2, 1/2)`, Al-Farisi `7/27, 7/72, 7/135` & Alexander gap `35/216`, Al-Biruni Nandana `5.97%` (`36800/616517`) & `2.0892x` (`1288000/616517`).
- **Engine 5 (Thabit + Al-Khazini + Ibn al-Nafis):** Independent divisor-sum $\sigma(A), \sigma(B)$ confirms `n = 2, 4, 7` amicable and `n = 3` (`r = 287 = 7 × 41`) `+720` excess; Al-Khazini `22.4246x, 15.8781x, 72.8570x`; Ibn al-Nafis `w_sep = 0 -> 100.00%` pulmonary transit (`0.00%` leak).

---

## 4. Live `Lean 4.36.0`, Multi-Mode Parity, ZBF, Mutation & `BoolOp` Receipts

- **Live `Lean 4.36.0`:** Direct `lean HeritageExactOperators.lean` (`RC=0, STDERR=0 B`), `lean --stdin` (`RC=0, 20` axiom lines: `2` literal `[]` + `18` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` banned axioms), scratch `lake build` (`4 jobs`, `0` warnings).
- **Multi-Mode Parity:** `test_s90_heritage_operators_r5.py` **`15/15 OK ×9`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42`, `umask 077`, `chmod 644` cert, and Lean-less `env -i PATH=/usr/bin:/bin HOME=<empty>` ×3 modes with **`0` skips**); live `cd -L` symlinked `$PWD` rejected (`RC=2, SYMLINK_IN_PATH`).
- **Direct 4-Surface v2.1 `zone_b_fuzzer` (`aletheia-v21-upgrades`):** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`; `byp=0, cr=0`).
- **Live `aletheia-fast-mutate` (`--guards require_ok --workers 2 --timeout 180 --max-mutants 0`):** **`213/213 KILLED = 100.0%`** (`oracle 25/25`, `verify 188/188`; `survived=0, truncated=False`).
- **Exact DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `workers=2`):** `s90_heritage_operators_oracle.py` **`20/20 KILLED (0 survivors)`**; `verify_s90_heritage_operators.py` `0` survivors across all valid sites + **`50/50`** multi-way engine `SUBCOND_DEL` exact DFS sites killed (`null_ok=True ×2`).
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s90_heritage_operators.py test_s90_heritage_operators_r5.py` (`aletheia-fix-lean-gates-v2` & `aletheia-fast-mutate`):** **`PASS ×2`** (`files=8, py=3, json=1, r4=2/2, lean=1(f=0,n=0), safety=0, leaks=0, bare_asserts=0, crlf=0, pycache=0`).
