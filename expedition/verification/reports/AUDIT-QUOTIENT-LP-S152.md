# External & Deterministic Audit — `Foundation-0/quotient-lp-bounds` `S152` (`23413571`)

- **Target Repository:** `Foundation-0/quotient-lp-bounds` (`isPrivate == false`, `timecut_duality/`, commit `23413571ae1a2ddca6f2e5a606a80d721f838e6f`)
- **Provenance:** Three read-only external audits (`claude 2.1.332` `sonnet` on Lean package, `vibe 3.1.4` `deepseek-v4-1-flash-1017` on Python Part A, `grok 1.0.92` `grok-4.7-build-fast` on Python Part B) paired with isolated `/dev/shm` `3× -I` `--check` & R5 tests, `--live-lean` cold Lean 4.36.0 replay, `aletheia audit-check --lean-audit`, `aletheia mutate`, whole-file `ast.BoolOp` inversion, and live Python reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Bundle SHA-256 Manifest (`23413571ae1a`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `timecut_duality/README.md` | 72 | 7821 | `c3f1490a4f68b6c77783fff474ec2875b23d46496f881013ee21b2f9740ee5a9` |
| `timecut_duality/lean/AxiomAudit.lean` | 37 | 2180 | `67bf4fd74ead82790d2072b68f81b7e5a801a2bc1fed70c336d8d29ee26ddf04` |
| `timecut_duality/lean/CleanRoomTimeCutDuality.lean` | 580 | 25825 | `3db80f750309d45508ccd32c878ec81e75b6804547c5f1067fc9b585a103afec` |
| `timecut_duality/lean/lake-manifest.json` | 6 | 147 | `6b8f8f994fad868af7aebe620a2431332757369d66d84988a6b592b1c1b08edc` |
| `timecut_duality/lean/lakefile.toml` | 9 | 183 | `73f9d0f11938a8bcd6c303c9f6c5f2f4f3b35f326c3030c5939587ca965f2e09` |
| `timecut_duality/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `timecut_duality/test_timecut_duality_r5.py` | 924 | 44726 | `a10be3d859ba5b417b47568012926716368289c8d910b57b2ca2da7678055fc1` |
| `timecut_duality/timecut_duality_certificate.json` | 130 | 3564 | `a94059ffabee0237561d1c8040bce37782cb16ae5ce975961dd118656f19dda6` |
| `timecut_duality/verify_timecut_duality.py` | 1403 | 54892 | `6ba9d105d440573021eee4ceaf5084fe1c97fb4982ffa8aaa53fc5286df6451a` |

- **Total Audited Target:** `3,162` lines / `139,363` bytes (`9` files).

---

## 2. Verified Determinism, Lean Proof Core, & Mutation Gates

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check` (`90ae7878...`) and `test_timecut_duality_r5.py` (`11 / 11 OK` ×3) passed.
- **Cold Live `Lean 4.36.0` & Static Hygiene:** `--live-lean` passed (`PASS_LEAN436 theorems=30`, `certificate_sha256 = 284f54ac3b991737eed2c4cde2056861f6dbf4a7e9d39b4ade11b4b016a8b3f7`); `aletheia audit-check . --lean-audit --allow-project-import CleanRoomTimeCutDuality` passed (`clean=True`, `finding_count=0`, `files_checked=2`, `findings=[]`).
- **Exhaustive Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `timecut_duality/verify_timecut_duality.py`: **`202 / 202 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion on `verify_timecut_duality.py`: **`34 / 34 = 100.0%` KILLED** (`0` survivors).
- **JSON & Lean Core Soundness:** `strict_json_loads` blocks `NaN`, duplicate keys at nested depth, and UTF-8 BOM; commented `[[require]]` is refused; all `30/30` theorems in `CleanRoomTimeCutDuality.lean` are mathematically sound and match `AxiomAudit.lean` (`propext`, `Quot.sound` only).

---

## 3. Blocking Findings (Live-Reproduced & Code-Verified)

### Finding 1 (HIGH): General-Rectangle Coverage Skipped for `2 <= N <= 16` + Missing Unbounded Pivot Guard
- **Locations:** `timecut_duality/verify_timecut_duality.py:415-434, 497-523, 565`
- **Details:** `run_pillar_p1` passes `check_all_general_rects=(n in (17, 18, 19, 20))`, so for `2 <= n <= 16` `verify_primal_dual_timecut_certificate_q` checks dual coverage only on balanced equal-arm rectangles `(b - h, b, b + h)`. Since balanced-core dominance is only formalized in Lean for `N = 18` (`dual18_covers_every_valid_rect18`), general-rect dual feasibility for `2 <= N <= 16` (`zero_gap_for_all_2_le_n_le_17`) relies on heuristic orbit symmetry reduction (`u_r / pmult`) without an exhaustive general-rect verification pass. Additionally, `solve_timecut_lp_exact_q` (`:497-513`) does not enforce `require_ok(leave >= 0, ...)` if an entering column has no positive coefficient, which would alias `full[-1]`.

### Finding 2 (MED): `verify_pure_q_source_ast` Bypassable Across Aliases, `//`, & F-String Formats + Unwrapped `SyntaxError`
- **Location:** `timecut_duality/verify_timecut_duality.py:278-330`
- **Live Reproduction:** Calling `verify_pure_q_source_ast` returned without raising (`PASSED`) on:
  - `import math\nm = math\nx = m.sqrt(2)`
  - `import fractions\nF: object = fractions.Fraction\nx = F('0.5')`
  - `import fractions\nx = (F := fractions.Fraction)('0.5')`
  - `x = f'{1:.3f}'` and `x = 1 // 2` (`ast.FloorDiv` / `ast.Mod` / formatting un-gated)
  - `"def (\n"` raised an unwrapped `SyntaxError` rather than a structured error, and `canonical_json_bytes` (`:270`) omits `allow_nan=False`.

### Finding 3 (MED): Symlink Acceptance, Spaced TOML `[[ require ]]` Bypass, & Live Lean Binary Validation
- **Locations:** `timecut_duality/verify_timecut_duality.py:655-671, 906-908, 947-958, 999-1053, 1346-1381`
- **Live Reproduction & Mechanics:**
  - `check_certificate_file` passed cleanly (`PASSED`) when given a symlink pointing to `timecut_duality_certificate.json`, and `--write` writes through symlinks.
  - Putting `[[ require ]]` (with interior whitespace) in `lakefile.toml` passed `read_and_static_gate_lean_package` cleanly (`PASSED`), evading `"[[require]]" not in lakefile_txt`.
  - `find_lean436_bin_dir` matches `"4.36.0"` by path substring without verifying `--version`; `verify_lean_package_live` parses axioms from `lake build` rather than `leanchecker` output and hardcodes `"zero_classical_choice": True`; and `t_tseitin = 6 * (n_rows // 6) + 1` makes both mod-2 and mod-3 Tseitin flags tautologically `True`.

---

## 4. Non-Blocking Lean Formalization Recommendations (`CleanRoomTimeCutDuality.lean`)

1. Formalize the tree-to-rectangles feasibility bridge (`tree t -> primal P with congestion <= 1 and obj = treeScore t`) so the theorem proves the LP relaxation dominates arbitrary laminar trees directly rather than comparing separately against the Bellman DP table.
2. Add explicit list-validity lemmas for `cleanRoomPrimal18` and `cleanRoomPrimal19` (`a < b < c <= N`) plus a unified tightness corollary (`3 * primalObj cleanRoomPrimal18 = 107 * 3`), document integer scaling vs. $\mathbb{Q}/\mathbb{R}$, and align the `eight_bank_diophantine_sublinearity` docstring with its proved inequalities.
