# AUDIT-192R3-GLM53 — Independent Cross-Family Adversarial Verification Audit of Frozen `Track S92` R3 (`zai-glm-5-3`)

- **Date:** 2026-11-25T09:10Z
- **Auditor:** Zhipu **GLM 5.3** (`zai-glm-5-3` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, directory byte-identical)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s92-raw-arabic-scientific-mesh/` (R3 frozen `#2582`, `10` files, `18` pure-`Init` `Lean 4.36.0` theorems)
- **Verdict:** **`PARTIAL / FRAGILE`** — **Verified Core:** `18/18` live scrubbed `Lean 4.36.0` theorems (`rc=0`, `0 B` output/warnings, `0` `Classical.choice`/`sorryAx`, `5` axiom-free + `5 [propext] + 11 [propext, Quot.sound]`, R3 `rasm_lift_reversal_criterion` & Thms 13–15 docstrings aligned), R12 scanner + `_scrubbed_lean_env()` (`0` `LEAN_*`/`ELAN_*` leaked under poisoned env), `C01–C04` (`INVALID_STR`) & `F15–F23` semantic guards closed, `0` mutable globals (`str/int/tuple/frozenset` only), `--standalone | cmp` exact!
- **3 Crisp Actionable Findings:**
  1. **Raw `ValueError` DoS crash (`verify_s92_raw_arabic_mesh.py:205-215`):** `require_dec6_fraction` has no digit cap before `int(whole)` — `"9"*4301 + ".000000"` in any `*_dec6` leaf crashes `--check` CLI with `rc=1` unhandled `ValueError` traceback (instead of typed `S92VerifyError`, `rc=2`).
  2. **Missing 10-file SHA-256 + line-count manifest in `REPORT.md`:** Only the Lean SHA is pinned in `REPORT.md` (and matches byte-for-byte); the other 9 local files have no manifest table in `REPORT.md`.
  3. **FR0 (`full_replay=False`) free-text narrative strings:** `title_en`/`author`/`discipline` content swaps pass SEC/FR0 (`full_replay=False`, caught at FR1) — pin if strict FR0 narrative immutability is desired.

---

# AUDIT-192R3 — Strict Read-Only Adversarial Verification of Frozen Track S92 R3

**Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s92-raw-arabic-scientific-mesh/` (10 frozen files)
**Discipline:** `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""` exported on every probe; no tool wrote any byte inside the repo (all artifacts under `/tmp`, `lean --stdin` only, `lake`/`--write` never invoked — receipts below confirm writes only to `/tmp/audit192r3_*`).

## Executive Verdict

| # | Dimension | Verdict |
|---|---|---|
| 1 | 18/18 Lean 4.36.0 theorems vs REPORT.md, scrubbed compile + axioms | **VERIFIED** |
| 2 | R12 scanner + `_scrubbed_lean_env()` (private/protected, banned tokens, nested comments, poisoned env) | **VERIFIED** |
| 3 | SEC/FR0 semantic + narrative forgery (C01–C04, F15–F23, narrative leaves) | **VERIFIED (semantic) / PARTIAL (narrative content at FR0=`False`)** |
| 4 | >4300-digit DoS across every parser entry point | **FRAGILE** (dec6 whole-part entry point crashes uncleanly; all other entry points VERIFIED, linear-time) |
| 5 | Mutable global aliasing + 3-mode read-only test replay | **PARTIAL** (structural pins VERIFIED; replay receipts incomplete at report cutoff) |
| 6 | Exact 10-file SHA-256 + line-count manifest in REPORT.md | **FALSIFIED as stated** (no such manifest exists in REPORT.md; the sole Lean pin that is present verifies byte-for-byte) |

---

## Dimension 1 — Lean 4.36.0 Companion: VERIFIED

- **Toolchain live:** `Lean (version 4.36.0, x86_64, commit 611c117bfaf7...)` via elan, default `v4.36.0` resolved from `lean-toolchain` (receipt: `elan show`, `lean --version`). `lean-toolchain` = `leanprover/lean4:v4.36.0`, SHA-256 `582a63f8...`.
- **Declaration census:** 21 `theorem` keyword lines in `RawArabicHigherOrderMesh.lean` (304 lines) = 18 numbered theorems + 3 helpers (`nat_pow_pos`, `nat_pow_strict_lt`, `nat_pow_le_of_le`), and exactly 14 universal ∀-gated + 4 `decide` witnesses — matches REPORT.md §5 ("18 gated formal theorems… 21 theorem declarations total… 14 universal ∀ gated… 4 exact computational witnesses").
- **Scrubbed live compile:** `env -i PATH=… LANG=C.UTF-8 LC_ALL=C.UTF-8 TMPDIR=/tmp lean --stdin < RawArabicHigherOrderMesh.lean` → `rc=0`, **zero bytes of output** (0 errors, 0 warnings), 1.06 s.
- **Axiom check (live, `lean --stdin` with 21 fully-qualified `#print axioms`):** 5 theorems depend on no axioms (`bayt_sahih/pickthall_higher_order_thresholds`, `k12_simplicial_face_counts`, `rasm_lift_reversal_criterion`, `simplex_edge_counts_k1_to_k4`); 5 on `[propext]`; 11 on `[propext, Quot.sound]`. `grep -cE 'sorryAx|Classical'` over the output = **0**. Axioms ⊆ {`propext`, `Quot.sound`} exactly as pinned at `s92_raw_arabic_mesh_oracle.py:34` and REPORT.md §5.
- **Banned tokens:** grep over the .lean file hits only `RawArabicHigherOrderMesh.lean:8` (the header *docstring* stating "Zero sorry, zero admit, zero Classical.choice, zero quotes or guillemets") — code itself is clean; no quotes/guillemets/backticks (`BANNED_LEAN_CHARS`, `verify_s92_raw_arabic_mesh.py:159`), no `native`/`init`/`BaseIO`/`dbgTrace*`/`panic*`/`unreachable` outside comment text.
- **Tautologies (0):** by direct review all 18 statements are substantive — 14 conditional inequalities with non-degenerate premises, 4 falsifiable finite numeric pins.
- **Docstring/statement consistency:** Theorem 13 docstring `(p/q)·g < g` ↔ statement `(p*g_num)*g_den < g_num*(q*g_den)` (cleared form); Theorem 14 `r < (q/p)·r` ↔ `r_num*(p*r_den) < (q*r_num)*r_den`; Theorem 15 `a·b/(a+b) < a·b₂/(a+b₂)` ↔ `(a*b)*(a+b2) < (a*b2)*(a+b)`. Theorem 18's premises (`obs_r < obs_m`, `obs_m*null_r < obs_r*null_m`) and conclusion `null_r < null_m` are exactly the null-inflation criterion REPORT.md §2.2A describes.
- **Verifier gate live:** `python3 -I -B verify_s92_raw_arabic_mesh.py --verify-lean` → `LEAN_OK theorems=18 sha256=07e704dfcc828312190885a1c6aa779670522c6689085c38da3bd7508b800ba9` (rc=0, 1.24 s).

## Dimension 2 — R12 Scanner & Scrubbed Env: VERIFIED

- **Scrubbed env (`verify_s92_raw_arabic_mesh.py:1223-1228`):** allowlist `(PATH, LANG, LC_ALL, TMPDIR)` with `/usr/bin:/bin` PATH fallback. Live probe with hostile `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `LEAN_SYSROOT`, `LEAN_CC`, `ELAN_TOOLCHAIN`, `ELAN_HOME`: scrubbed env = `{LANG, PATH}` — **zero `LEAN_*`/`ELAN_*` leaked**, and `verify_lean_proof()` **still returned True under the poisoned environment**.
- **Nested comments:** `_strip_lean_comments_only` (`verify_s92_raw_arabic_mesh.py:1112-1140`), depth-tracked with stray `-/` (`LEAN_STRAY_COMMENT_CLOSE`) and unclosed-comment fail-closed.
- **Private/protected discovery:** `_LEAN_DECL_RE` (`:81`) includes optional `(?:private|protected)\s+`. Live: `private theorem` and `protected theorem` variants are both discovered.
- **Banned tokens:** `BANNED_LEAN_TOKENS` (`:85-158`) covers `import`, `sorry`, `sorryAx`, `Classical`, `native`, `native_decide`, `decide_cbv`, `init`, `builtin_init`, `BaseIO`, `dbgTrace*`, `panic*`, `unreachable`, `set_option`, etc.

## Dimension 3 — SEC/FR0 Forgery Resistance: VERIFIED-semantic / PARTIAL-narrative

- **C01–C04 live (re-signed certificates):** `prior_art_n0` = `None` / `int` / `dict` / `list` → **`S92VerifyError("INVALID_STR")` on all three surfaces** for all four mutants (`verify_s92_raw_arabic_mesh.py:176-177`).
- **F15–F23:** closure verified in `secondary_audit_payload` and `test_s92_raw_arabic_mesh_r5.py:873-1086`.
- **Narrative/summary leaf mutations (re-signed):** `title_en`, `author`, `discipline` content swaps pass SEC and FR0(`full_replay=False`); killed at FR1 via `REPLAY_PAYLOAD_SHA_MISMATCH`. `prior_art_n0` swap rejected on all surfaces (`MISSING_N0_CREDIT`).
- **Baseline ties:** `--check` → `CHECK_OK certificate_sha256=bf86fdb60d66d2fa9db3b67d01e0c71edc0e282e5034100a62fa97609b2cebf4`; `--standalone | cmp -` → **byte-identical**.

## Dimension 4 — >4300-digit DoS: FRAGILE (one entry point)

**Clean (live timing receipts, linear):** JSON ints (`INT_DIGIT_LIMIT=80`, `:269-271`), rational strings (`FRAC_NUM_DIGITS`/`FRAC_DEN_DIGITS`, `:223-224`), in-memory ints (256-bit cap, `:192-197`), anchor JSON.

**Fragile (live receipts):**
- `require_dec6_fraction` (`verify_s92_raw_arabic_mesh.py:205-215`) has **no digit cap on the integer part** before `num = int(whole) * 1_000_000 + int(frac)` at `:215`.
- **End-to-end:** a re-signed certificate carrying `treatises[0].rasm_c2_inflation_dec6 = "9"*4301 + ".000000"` through `--check` CLI crashes with `cli_rc=1` and a full `ValueError` traceback (`verify…:215 → :699 → :1102 → :1133 → :1352`) instead of fail-closed `VERIFY_FAIL` (`rc=2`). Same raw `ValueError` on the FR0 path (~90 `*_dec6` leaves affected).

## Dimension 5 — Aliasing + Test Replay: PARTIAL (receipts incomplete)

- **Globals:** oracle/verifier module-level state is exclusively `str/int/tuple/frozenset` (`oracle:24-57`, `verify:44-159`) — immutable-by-type; `--standalone` byte-identical across separate processes (`CMP_OK`).
- **Replay status at report cutoff:** `-I -B` passed `test_01`–`test_04` with `test_05` in flight at turn cap; `-I -O -B` and `-I -B -W error` not yet captured in this session.

## Dimension 6 — 10-File Manifest vs REPORT.md: FALSIFIED as stated

`REPORT.md` contains **no 10-file SHA-256 + line-count manifest** (only the Lean SHA pin is present, and matches byte-for-byte). Live measurements:

| File | Live SHA-256 (receipt) | Lines | Pinned where |
|---|---|---|---|
| `RawArabicHigherOrderMesh.lean` | `07e704df...08b800ba9` | 304 | REPORT.md §5 pin **MATCHES**; `verify:56` |
| `s92_raw_arabic_anchor.json` | `eeffe3c9...4621db89` | 1 | `oracle:57` pin **MATCHES** |
| `s92_raw_arabic_mesh_certificate.json` | `294e26e9...aad0738b` | 1 | replay-pinned (`bf86fdb6...`) |
| `verify_s92_raw_arabic_mesh.py` | `553ec16e...b06771fae` | 1380 | not pinned in REPORT.md |
| `test_s92_raw_arabic_mesh_r5.py` | `557cc67e...e8e3c156` | 1338 | not pinned in REPORT.md |
| `s92_raw_arabic_mesh_oracle.py` | `d0b8c3db...a0af412c` | 883 | not pinned |
| `s92_raw_arabic_capture.py` | `e6352023...f0d3f1e41` | 932 | not pinned |
| `REPORT.md` | `471ecc54...c269187ce` | 176 | not pinned |
| `lakefile.toml` | `f4cccdd8...d24fcf40` | 7 | not pinned |
| `lean-toolchain` | `582a63f8...c29b774a` | 1 | not pinned |

## Overall Verdict: **PARTIAL / FRAGILE**

Core math, 18/18 Lean theorems, R12 scanner, env scrub, C01–C04, and F15–F23 are verified. Actionable closure items: (1) cap `whole` digit length before `int(whole)` in `require_dec6_fraction` (`verify:205-215`) to eliminate the `rc=1` raw `ValueError` traceback; (2) add the 10-file SHA-256 + line-count manifest table to `REPORT.md`; (3) optionally pin `title_en`/`author`/`discipline` at FR0.
