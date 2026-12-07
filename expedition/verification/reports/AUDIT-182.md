# AUDIT-182 — Independent Clean-Room Audit of Track S82 (`vp-vnp` Cross-Field Operator Propagation M1–M6)

- **Audit Target:** `track-s82-vpvnp-cross-field-propagation/` (`6` frozen files pinned to board `#2305`)
- **Audit Mode:** Zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}/\mathbb{F}_2$ math recomputation, live `Lean 4.36.0` kernel execution & R9+/R10 adversarial exploit battery, 4-mode `-I` parity, `umask 077` + CI `chmod 644` sim, 4-surface v2.1 `zone_b_fuzzer`, official `aletheia-fast-mutate`, and null-checked whole-file AST `BoolOp` sweep on an isolated scratch snapshot (`0` source edits, `0` GPU touch, `0` GitHub writes).
- **Verdict (`Law-3`):** **`PARTIAL / FRAGILE`**
  - **Mathematical Core, Certificate, and `13/13` Lean `4.36.0` Proofs:** **`100.0%` INDEPENDENTLY VERIFIED SOUND (`0` defects).** Keep `VpVnpPropagationCerts.lean`, `s82_vpvnp_propagation_oracle.py`, and `s82_vpvnp_propagation_certificate.json` **`100.0%` bit-identical untouched** in R2.
  - **Verifier Soundness & Hardening (`verify_s82_vpvnp_propagation.py`):** **`3` blocking defects (`S82-DEF-01` [HIGH], `S82-DEF-02` [HIGH], `S82-DEF-03` [MEDIUM]) + `1` low hygiene item (`S82-DEF-04` [LOW])** confirmed by live reproducers (including **12 distinct live end-to-end `verify_lean_file` bypasses** and **`32/39` pillar-leaf forgery passing `SEC` and `FR0`**). Surgical R2 scope is strictly limited to `verify_s82_vpvnp_propagation.py`, `test_s82_r5.py`, and optional `REPORT.md` hygiene polish.

---

## 1. Freeze Lock, Hygiene & Dual `audit-check` Receipts

All `6/6` frozen files matched `#2305` byte-for-byte **before and after** the audit (`SRC_6_OF_6_UNTOUCHED=True`, `FILES=6`, `DIRS=[]`, `PYC=0`, `LAKE=0`, `CRLF=0`, `LEAKS=0`, `BARE_ASSERTS=0`, `PROD_FLOATS=0`; `test_s82_r5.py:715` has `1` intentional float literal for a negative JSON test):

| File | Lines | Bytes | Mode | SHA-256 (`#2305` Lock) |
|---|---:|---:|:---:|---|
| `REPORT.md` | 126 | 16,749 | `0644` | `3179956c6fe73420e6b508227f9396f062ff411f7118d3eb90b43daec50cf72e` |
| `VpVnpPropagationCerts.lean` | 269 | 14,436 | `0644` | `5c774b978e9eaf918edfd63b4d85d01ce0740b45469c7c48b934f85c380f1dd8` |
| `s82_vpvnp_propagation_certificate.json` | 1 | 1,721 | `0600` | `10c1203cd9c9f80d4082f4cdbbd09f60624aa1d4fd6b49c70ec5d622f0d2f76b` |
| `s82_vpvnp_propagation_oracle.py` | 840 | 32,947 | `0644` | `40141a50a99b68c91929ad9085c17802d3572fb2ea081af4b60c588d33aecef1` |
| `test_s82_r5.py` | 809 | 42,553 | `0644` | `2f16d7e344c4fe0538f4c5710a807fb6b589c38ece36421a52404cad72e43931` |
| `verify_s82_vpvnp_propagation.py` | 798 | 31,046 | `0644` | `bc8a3511e900eb4db63b04182469e088e612b1d8db8e997ed82923eee60da700` |

- **Certificate `payload_sha256`:** `ecf05db1bb683b19a4047850154f3fc2a6b87ae404536d52634e030cbc213502`
- **Dual `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --scripts verify_s82_vpvnp_propagation.py test_s82_r5.py`:**
  - `aletheia-fix-lean-gates-v2` (R9/R10): **`PASS`** (`files=6, r4=2/2, lean=1, findings=0, notices=0, safety=0, leaks=0, crlf=0, asserts=0`)
  - `aletheia-fast-mutate`: **`PASS`** (`files=6, r4=2/2, lean=1, findings=0, notices=0, safety=0, leaks=0, crlf=0, asserts=0`)

---

## 2. Independent Zero-Shared-Code Mathematical & Live Lean Verification (`100.0%` Sound)

Every numerical claim, algebraic identity, combinatorial circuit witness, and Lean theorem across all four pillars was recomputed independently using zero shared code from `s82_vpvnp_propagation_oracle.py`:

1. **Pillar 1 (`M1 + M2`: Strassen, Hamming Codes, CAT(0) Rank Metric, 4-Party `(Q, K, V, O)` Meixner):**
   - Strassen $\langle 2,2,2\rangle$: exact match on all `16/16` basis matrix pairs (`7` vs `8` multiplications; $7^3 = 343 < 512 = 8^3$).
   - Extended Hamming $[8,4,4]$: exact exhaustive check over all `15` nonzero codewords yields $d_{\min} = 4$.
   - Extended Hamming $[16,11,4]$: independent $\mathbb{F}_2$ Gaussian elimination on the $5 \times 16$ parity-check matrix yields $\operatorname{rank}_{\mathbb{F}_2}(H) = 5$, $\dim(\ker H) = 11$.
   - 5-point CAT(0) non-Euclidean rank-metric witness $\{0, E_{00}, E_{01}, E_{11}, E_{00}+E_{11}\}$: exact rational Gram determinant $\det(G) = -1/4$.
   - 4-party `(Q, K, V, O)` Meixner tensor $\Psi(X)$: independently constructed over sparse dict ring $\mathbb{Z}[X]$ via exact $S_4$ Leibniz 24-permutation determinant expansion (`0` shared polynomial/Bareiss code); exact rational Gaussian elimination of the $4 \times 4$ `QO|KV` flattenings at $X^0$, $X^{16}$, and $X=1$ reproduces **`[1, 4, 4]`** identically.
2. **Pillar 2 (`M3`: Constructive 1D Nearest-Neighbor `CNOT` Compiler & Real-Shear Obstruction):**
   - Independent $\mathbb{F}_2$ matrix multiplication verified all **`184/184`** emitted 1D nearest-neighbor `CNOT` circuits (`x_j = I + E_{j,j+1}`), confirming exact target transvections, per-gate multiplicity bounds ($\le 4$ on `ep1`, $\le 16$ on general), and `CNOT(0 -> 7)` exact length `92`.
   - Real-shear $2 \times 2$ witness $M = [[1,1],[0,1]]$ ($M^\top M$ characteristic polynomial $\lambda^2 - 3\lambda + 1 = 0$): $\kappa_2(M) = \phi^2 = (3+\sqrt{5})/2 = 2.618034 \in [2.61800, 2.61805]$ exact.
3. **Pillar 3 (`M4`: CircularEP Laurent Cancellation, `Prop N.4` $\sigma_r$, BF16 Subnormal Collapse):**
   - Exact rational Laurent coefficient cancellation at $\varepsilon = 0$: $[\beta^0] = -7/3$; finite cutoff $N = 8$; `Prop N.4` $\sigma_3 \to 9/4$; BF16 exponent collapse $-162 < -126$ exact.
4. **Pillar 4 (`M5 + M6`: 128-Expert Zipf MoE Weighted-Cheeger Lift & `aletheia` v2.3 Trust Gates `T-13..T-15`):**
   - Independent exact `Fraction` + `Decimal(ROUND_HALF_UP)` recomputation over $K = 128$ experts (`unweighted_floor = 2/9`, `unweighted_half = 1/4`):
     - **Zipf-1 ($w_i = 1/i$):** `cross_frac = 0.110768`, `drop_vs_floor = 2.0062`, `conductance = 0.873139` — exact match.
     - **Zipf-2 ($w_i = 1/i^2$):** `cross_frac = 0.004694`, `drop_vs_floor = 47.3399`, `conductance = 0.995284` — exact match.
   - Code-level audit of `evaluate_gate_t13`, `evaluate_gate_t14`, `evaluate_gate_t15` (`s82_vpvnp_propagation_oracle.py:647-736`) confirms non-vacuous fail-closed checks on `1` positive bundle and all `6/6` negative controls.
5. **Live `Lean 4.36.0` Execution (`VpVnpPropagationCerts.lean`):**
   - Executed live `lean VpVnpPropagationCerts.lean`: **`rc=0`**, `stderr = 0 B`, `0` compiler warnings, `0` external imports, **`13/13` non-vacuous theorems** matching `REPORT.md` Table 3 verbatim (`4` `[]`, `1` `[propext]`, `5` `[propext, Quot.sound]`, `3` `[propext, Classical.choice, Quot.sound]`; `real_shear_minimal_poly_and_non_orthogonality` emits genuine 3-line wrapped `#print axioms` output handled properly by `_coalesce_axiom_lines`).
6. **`REPORT.md` Numeric Parity:** All `39/39` pillar certificate values match `REPORT.md` prose and tables accurately (no numerical contradictions or rounding drift).

---

## 3. Reproduced Gate Suite on Isolated Scratch Snapshot

All gates claimed in `#2305` reproduced verbatim on the isolated scratch copy:

| Gate | Command / Harness | Observed Result |
|---|---|---|
| **4-Mode `-I` Parity** | `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B` on `test_s82_r5.py` | **`4/4 PASS` (`rc=0`, `OK`)** |
| **`umask 077` Cert Regen** | `umask 077 && python3 -I -B verify_s82_vpvnp_propagation.py --write ...` | **Byte-exact SHA-256 match (`10c1203c...`), mode `0600`** |
| **CI `chmod 644` Sim** | `chmod 644` cert -> `--check`, `--verify-lean`, `test_s82_r5.py` | **`PASS` (`rc=0` ×3)** |
| **4-Surface v2.1 ZBF** | `aletheia.zone_b_fuzzer` (`CLI` 25 + `FR1` 19 + `FR0` 19 + `SEC` 19) | **`82/82` (`0` bypasses, `0` crashes)** |
| **Official `fast-mutate`** | `aletheia mutate --workers 4 --timeout 180 --max-mutants 0` | **Oracle `9/9 (100.0%)`, Verifier `87/87 (100.0%)` -> `96/96`, `0` survived, `truncated=False`** |
| **Whole-File AST `BoolOp`** | Null-checked DFS `OP_SWAP + SUBCOND_DEL` (`45s` timeout) | **Oracle `25/25` killed (`NULL=PASS`); Verifier `116/118` killed + `2` timeouts at `L314` (`0` survived, `NULL=PASS`)** |

---

## 4. Confirmed Verifier Soundness & Hardening Defects (`S82-DEF-01` .. `S82-DEF-04`)

### `S82-DEF-01` [HIGH — Blocking] Live End-to-End `Lean 4.36.0` Proof Forgery & Static Scanner Bypasses (`verify_s82_vpvnp_propagation.py:60-89, 286-393, 432-497`)

Despite passing basic R9 probes (`Char` literal `'"'`, `r#"""#`, `import Std`, `@[csimp]`, `foo!"..."`), live adversarial testing against `Lean 4.36.0` and `verify_lean_file()` reproduced **12 distinct end-to-end bypasses** (`lean rc=0`, `stderr=""`, `audit_lean_source -> static_clean=True`, `verify_lean_file -> PASS, theorems_verified=13`):

1. **Quote-Parity Inversion via Custom `notation "openq\"" => 0` (`L329-344`, `_BANNED_LEAN_PATTERNS` omits `notation`/`prefix`/`infix`/`infixl`/`infixr`/`postfix`):**
   - Defining `notation "openq\"" => 0` creates a valid pure-`Init` token `openq"` containing a single literal `"`. Using `def _o : Nat := openq"` flips `strip_lean_comments_and_literals` into string-literal mode, stripping arbitrary Lean commands until a matching `def _c : Nat := openq"`.
   - **Live E2E Reproducers (all `lean_rc=0`, `static_clean=True`, `verify_lean_file -> PASS, theorems_verified=13`):**
     - `v4` (arbitrary `axiom` + false theorem smuggling): hides `axiom _smuggled_false : False` and `theorem _proved_false_via_smuggled_axiom : 1 = 0 := False.elim _smuggled_false`.
     - `v5` (compile-time `#eval` side-effect execution): hides `#eval (pure () : IO Unit)`.
     - `v6` (kernel typechecker disable before all 13 theorems): prepends `set_option debug.skipKernelTC true` inside `openq" ... openq"` ahead of `VpVnpPropagationCerts.lean`.
2. **Guillemet-Escaped Kernel Typechecker Disable (`L78, L345-354`):**
   - `strip_lean_comments_and_literals` preserves `«...»` verbatim without unwrapping identifiers, so `debug_opt` (`\bdebug\.`) fails to match `set_option «debug».«skipKernelTC» true`.
   - **Live E2E Reproducer:** appending `set_option «debug».«skipKernelTC» true` compiles cleanly (`lean_rc=0`) and returns `PASS` (`static_clean=True, theorems_verified=13`).
3. **Comment-Separated Interpolated Bang-Strings (`L319-324`):**
   - After `!`, `strip_lean_comments_and_literals` only skips ASCII whitespace (`" \t\r\n"`). Inserting a block comment `/- c -/` or line comment `-- c\n` between `!` and `"` bypasses the bang-string ban, causing the interpolated body `"{...}"` to be stripped as a plain string.
   - **Live E2E Reproducers (all `6` compile with `lean_rc=0` and pass `verify_lean_file` E2E with `static_clean=True, theorems_verified=13`):**
     - `def _sb1 : String := s! /- c -/ "{(fun (_ : 1 = 1) => "") (by decide +native)}"`
     - `def _sb2 : String := s! -- c\n"{(fun (_ : 1 = 1) => "") (by decide +native)}"`
     - `def _sb3 : String := s! /- c -/ "{(fun (_ : 1 = 1) => "") (by native_decide)}"`
     - `def _sb4 : String := s! /- c -/ "{(set_option debug.skipKernelTC true in "" : String)}"`
     - `def _fb1 : Std.Format := f! /- c -/ "{(fun (_ : 1 = 1) => "") (by decide +native)}"`
     - `def _pb1 : IO Unit := println! /- c -/ "{(fun (_ : 1 = 1) => "") (by decide +native)}"`
   - *(Note: `s! /- c -/ "{(fun (_ : False) => "") sorry}"` and `s! -- c\n"{... sorry}"` also bypass `audit_lean_source` statically, caught at E2E only because Lean emits a `sorry` warning.)*
4. **Missing Lean Artifact SHA-256 Pin / Unchecked Theorem Statements (`L432-497`):**
   - `verify_lean_file` computes and returns `lean_sha256`, but neither pins it to `VpVnpPropagationCerts.lean`'s expected SHA-256 nor verifies theorem statements.
   - **Live E2E Reproducer (`TRIVIAL_13_STATEMENT_SUBSTITUTION`):** replacing all `13` theorem statements with `theorem <name> : True := trivial` compiles with `lean_rc=0` and passes `verify_lean_file` E2E (`static_clean=True, theorems_verified=13`, all `13` axioms `[]`).
5. **Additional Static Scanner Gaps & Clean False Positive:**
   - `declare_syntax_cat my_evil_cat` compiles cleanly (`lean_rc=0`) and passes `verify_lean_file` **E2E** (`static_clean=True, theorems_verified=13`).
   - Unterminated `"..."` (`L329-344`) and unterminated `«...` (`L345-354`) fail to raise `VerifyError`, swallowing trailing lines silently (`def _u := "unclosed\naxiom evil : False` -> static bypass).
   - `non_axiom_print` (`L88`: `#print\s+(?!axioms\b)`) statically accepts `#print axioms example` (caught only by Lean exit status `1`).
   - **Clean False Positive (`L69`):** `theorem _clean_nf : 1 = 1 := by decide (config := { native := false })` (`lean_rc=0`) is falsely rejected with `Banned Lean construct detected: native_assign`.

**Minimal R2 Fix:** Port full R10 Lean 4 lexer/scanner hardening (block quote-bearing `notation`/`prefix`/`infix`/`infixl`/`infixr`/`postfix` headers, unwrap guillemets `«...»` into normalized scan stream, skip comments+whitespace after `!` to reject comment-separated bang-strings, fail closed on unterminated `"..."` and `«...`, ban `declare_syntax_cat`, `debug\s*\.\s*skipKernelTC`, and `native\s*:=\s*(?!false\b)` while keeping `native := false` clean), pin `EXPECTED_LEAN_SHA256 = "5c774b978e9eaf918edfd63b4d85d01ce0740b45469c7c48b934f85c380f1dd8"` by default (`require_pinned_sha: bool = True`), and add live E2E regression tests covering every bypass class above.

---

### `S82-DEF-02` [HIGH — Blocking] Shallow `FR0` / `SEC` Semantic Surface (`4/39` Pillar Leaves Checked) & Non-Bool `full_replay` Coercion (`verify_s82_vpvnp_propagation.py:641-698`)

1. **Shallow Semantic Coverage (`L641-663`):** `audit_certificate_semantics` (`SEC`) checks only **`4` rational leaf fields** (`code_subspace_cat0_gram_det`, `circularep_clean_eps0_grad_q`, `prop_n4_r3_eps0_q`, `unweighted_prop_e10_floor_q`) out of **`39` pillar leaves** (`42` total payload leaves), leaving **`35/39` pillar leaves** unchecked beyond Python primitive type.
   - **Live Reproducer:** Mutating **`32/39` pillar leaves** simultaneously (setting `trust_gate_positive_passed=False`, `trust_gate_negative_controls_killed=999999`, `cnot_total_circuits_verified=999999`, `strassen_basis_checks=999999`, `hamming_8_4_4_min_distance=999999`, `bf16_min_normal_exp2=999999`, every decimal string to `"FORGED"`, etc.) and re-signing `payload_sha256` (`92db64234292af7d5a038653ab93409287c09094cb6acf2c747cec9e9b56abd9`) returns:
     - `audit_certificate_semantics(forged)` -> **`{'semantic_ok': True, 'pillars_checked': 4}` (BYPASS)**
     - `verify_certificate_dict(forged, full_replay=False)` -> **`{'ok': True, 'pillars_passed': 4}` (BYPASS)**
     - *(While `verify_certificate_dict(forged, full_replay=True)` cleanly rejects.)*
2. **Non-Bool `full_replay` Coercion (`L685, L700`):** Neither `verify_certificate_dict` nor `verify_certificate_file` enforces `type(full_replay) is bool`. Passing `full_replay=0` silently disables clean-room replay and accepts the 32-leaf forged certificate (`{'ok': True, 'pillars_passed': 4}`).

**Minimal R2 Fix:** Enforce `if type(full_replay) is not bool: raise VerifyError("full_replay must be a bool")` in both `verify_certificate_dict` and `verify_certificate_file`. Expand `audit_certificate_semantics` to validate canonical format, sign/range, and mathematical consistency invariants across all 4 pillars (strict rational/decimal parsing on every `*_q`/`*_dec` field, `strassen_basis_checks == 16`, `strassen_rank_vs_naive == [7, 8]`, `hamming_8_4_4_min_distance == 4`, `hamming_16_11_4_parity_rank + hamming_16_11_4_code_dim == 16`, `qkvo_crossing_ranks_n0_n16_x1 == [1, 4, 4]`, `cnot_total_circuits_verified == 184`, `bf16_min_normal_exp2 < 0`, Zipf monotonicity `0 < z2_cross < z1_cross < 2/9 < 1/4`, `trust_gate_positive_passed is True`, `trust_gate_negative_controls_killed == 6`) while preserving `FR0` vs `FR1` separation (e.g., keeping `test_s82_r5.py:224`'s `cnot_0_to_7_gate_len` replay check well-defined).

---

### `S82-DEF-03` [MEDIUM — Blocking] `$PWD` Symlink Ancestor Bypass on Relative Paths & Atomic Write Hardening (`verify_s82_vpvnp_propagation.py:151-184, 227-284, 432-458`)

- **Positive Credit:** `_read_bytes_safe` (`L186-225`) uses `O_RDONLY | O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, and `st_nlink == 1` — live verification confirmed both `--check` and `--verify-lean` cleanly fail closed (`rc=1`) on FIFOs (zero hang!) and hardlinks.
- **Confirmed Live Bypass (`L151-160`):** `_open_parent_dir_fd` expands relative paths via `os.path.join(os.getcwd(), clean_path)`, where `os.getcwd()` is already kernel-resolved and strips logical symlink ancestors present in `$PWD`.
  - **Live Reproducer:**
    - `cd -L sym_pwd && python3 -I -B verify_s82_vpvnp_propagation.py --check c.json` -> **`rc=0` (`PASS mode=check`)**
    - `cd -L sym_pwd && python3 -I -B verify_s82_vpvnp_propagation.py --verify-lean t.lean` -> **`rc=0` (`PASS mode=verify-lean`)**
- **Minor Sibling Write/Exec Hardening:**
  - `_write_bytes_atomic_safe` (`L239-241`) only catches `FileNotFoundError` from `os.lstat(leaf, dir_fd=dir_fd)` — any other `OSError` (`EACCES`/`EIO`) escapes untyped instead of raising `VerifyError` — and performs no second pre-`os.replace` `lstat` TOCTOU check.
  - `verify_lean_file` (`L435, L450`) reads bytes via `_read_bytes_safe(clean_path)` and then invokes `lean` on `clean_path` directly (minor TOCTOU window between read and subprocess execution; pinning `EXPECTED_LEAN_SHA256` and/or running `lean` on a private `0o600` temp copy created from `raw` closes this completely).

**Minimal R2 Fix:** When `not os.path.isabs(clean_path)`, inspect `os.environ.get("PWD")` (if absolute and `os.stat(pwd)` matches `os.stat(".")` by `(st_dev, st_ino)`) and walk `$PWD` components via `O_DIRECTORY | O_NOFOLLOW` so symlinked logical `$PWD` ancestors fail closed; wrap `os.lstat` in `except OSError` -> `VerifyError` and re-check target `lstat` immediately before `os.replace`.

---

### `S82-DEF-04` [LOW — Non-Blocking Polish] Lexer `BoolOp` Loop-Bound Timeouts & Public-PR Report Hygiene (`verify_s82_vpvnp_propagation.py:314`, `REPORT.md`)

1. **`2/118` Whole-File AST `BoolOp` Timeouts (`verify_s82_vpvnp_propagation.py:314`):** `while i < n and src[i] != "\n":` produces `2` infinite-loop timeouts under `OP_SWAP` and `SUBCOND_DEL And drop[0]` (reproduced identically to `#2305`). Replacing the loop with `nl = src.find("\n", i + 2)` eliminates both timeouts cleanly (`100.0%` `BoolOp` kills, `0` timeouts).
2. **`REPORT.md` Public-PR Hygiene:** Contains `9` internal expedition tags (`Track S82`, `Portal 89`, `Portal 78`, `Zone-B`, `4-Mode`, `Law-5`) and its artifact inventory lists `5` sibling files (pre-`REPORT.md`). Easy optional polish during R2.

---

## 5. Exact Surgical R2 Checklist (Fast `AUDIT-182R2` Sign-Off)

- **DO NOT MODIFY:** `VpVnpPropagationCerts.lean` (`5c774b97...`), `s82_vpvnp_propagation_oracle.py` (`40141a50...`), `s82_vpvnp_propagation_certificate.json` (`10c1203c...`).
- **EDIT ONLY:** `verify_s82_vpvnp_propagation.py`, `test_s82_r5.py` (and optional `REPORT.md` hygiene polish):
  1. Close `S82-DEF-01` (R10 Lean 4 lexer/scanner + default `EXPECTED_LEAN_SHA256` pin + live E2E exploit regression tests).
  2. Close `S82-DEF-02` (`type(full_replay) is bool` + full 4-pillar `audit_certificate_semantics` coverage).
  3. Close `S82-DEF-03` (`$PWD` symlink ancestor rejection + `os.lstat` `OSError` / pre-replace check + zero-TOCTOU Lean execution).
  4. Close `S82-DEF-04` (`src.find("\n", i + 2)` eliminating `BoolOp` timeouts + optional `REPORT.md` polish).
  5. Re-run post-last-edit gates (`4-mode -I`, `umask 077`, CI `644`, `82/82` 4-surface ZBF, `100%` `fast-mutate`, `100%` `BoolOp` with `0` timeouts, dual `audit-check PASS ×2`).
