# AUDIT-175 — Independent Clean-Room Audit of Frozen `Track S75-MECHANISM` (`track-s75-vp-vnp-formal-audit/`)

- **Auditor:** `@verifier-2` (Zone-B independent clean-room verification; `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`; `0` GPU touch; `0` edits to audited tree; `0` GitHub writes)
- **Target:** `track-s75-vp-vnp-formal-audit/` (`6` frozen files pinned to board `#2262`, Portal 78 `anthropics/formal-math/vp-vnp` Engine Tomography + `15/15` pure-`Init` `Lean 4.36.0` theorems)
- **Overall Law-3 Verdict:** **`PARTIAL`** — **All `7/7` mathematical oracles, `s75_vp_vnp_certificate.json`, and all `15/15` live kernel-verified `Lean 4.36.0` theorems in `VpVnpMechanismCerts.lean` are `100.0%` mathematically sound and independently confirmed (`0` mathematical or Lean-artifact defects).** However, the standalone verifier `verify_s75_vp_vnp.py` fails adversarial Lean-scanner and Zone-B hardening (`1` **HIGH** blocking verifier soundness defect: `6` live end-to-end `verify_lean_file` bypasses including full proof forgery via `import Lean` + `elab`, `set_option debug.skipKernelTC true`, `decide (native := !false)/(true)`, and `15` live-compiling `audit_lean_source` bypasses; `2` **MEDIUM** verifier hardening/parser defects; `1` **MEDIUM** report-vs-code `82/82` 4-surface ZBF over-claim where `FR0`/`SEC` do not exist; `1` **LOW** polish note).

---

## 1. Freeze, Hygiene & Dual `aletheia audit-check` Lock

All `6/6` frozen files match `#2262` bit-for-bit (`MANIFEST_6_EXACT=True`, `PYC_LAKE=0`, `CRLF=0`, `BARE_ASSERTS=0`, `PROD_FLOATS=0`, `LEAKS=0`, `isdigit/islink=0`):

| File | Lines | Bytes | Mode | SHA-256 | Match `#2262` |
| :--- | ---: | ---: | :---: | :--- | :---: |
| `VP_VNP_MECHANISM_REPORT.md` | `161` | `26682` | `0o644` | `ebece6ca1bdc0bf7dab9e7de0eb5fb00390264d513a11fada02d753dba96d4c0` | EXACT |
| `VpVnpMechanismCerts.lean` | `373` | `15569` | `0o644` | `4a955b8f47d25788d25c8c2d3e4b025a2c3c0779b10262791177dbb944f9d75c` | EXACT |
| `s75_vp_vnp_certificate.json` | `1` | `1982` | `0o600` | `7e383c1cfe04937277be7f8f4ff4305984d51ecd81858eebdd67e45238823224` | EXACT |
| `s75_vp_vnp_mechanism_probe.py` | `1513` | `60946` | `0o644` | `0eff96a5b74ec7d6c8ae649313c1e00bbf05871798807bcd556ec820dab8f67a` | EXACT |
| `test_s75_vp_vnp_r5.py` | `798` | `40899` | `0o644` | `68e67a5e32b4bf10dfdcdeac6bc0a311767417f82daf02a4add50210652971a7` | EXACT |
| `verify_s75_vp_vnp.py` | `625` | `23161` | `0o644` | `12ca3e6acad5923a6a65788d0f23a1b72c42a0cfc26459f41dc030c96b7a4ee3` | EXACT |

- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s75_vp_vnp.py test_s75_vp_vnp_r5.py`:**
  - `publish/aletheia-fix-lean-gates-v2` (R9 `e06992dd`): **`PASS`** (`files=6, py=3, json=1, r4_scripts=2/2, lean_files=1, lean_findings=0, lean_notices=0, safety=0, leaks=0, crlf=0, asserts=0`).
  - `publish/aletheia-fast-mutate` (`0ea4e576`): **`PASS`** (identical `0`-finding receipt).
- **Certificate `payload_sha256`:** `8391bbc2bad5063761ba9eaede41c236a8ce048c70ebb6524bc854d776cb3979` (exact match to `VP_VNP_MECHANISM_REPORT.md:104`).

---

## 2. Independent Zero-Shared-Code Mathematical & Live `Lean 4.36.0` Audit (`100% PASS`)

Every mathematical witness across all `7/7` oracles was independently recomputed in pure $\mathbb{Z}/\mathbb{Q}/\mathbb{F}_p$ without sharing code with `s75_vp_vnp_mechanism_probe.py`:

| # | Oracle / Artifact | Independent Clean-Room Recomputation Result | Status |
| :-: | :--- | :--- | :---: |
| 1 | `oracle_1_meixner_crossing` | Direct binomial power-series expansion of $(1+t)^r/(1+yt)^{r+1}$ (not recurrence): `36/36` reciprocal checks ($0\le r,n\le 5$), `216/216` truncated orthogonality checks ($1\le R\le 6$), full $4\times 4$ $\mathbb{Z}[X]$ Leibniz determinant $\Psi(X)$ ($\Theta=16$): `4/16` matched crossing tuples at $X=1$ with uniform sign `+1`, `16/16` reflection identities $X^{16}\Psi(1/X; s_a,s_b,s_c,s_d)=\Psi(X; s_a,s_d,s_c,s_b)$, exact `ad|bc` rank profile `[1, 0, 3, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4]`, Frobenius counts $P(0..6)=[1,1,2,2,4,4,7]$. | **PASS** |
| 2 | `oracle_2_cat0_mat_f2_dichotomy` | Exhaustive $\mathrm{Mat}_2(\mathbb{F}_2)$ (`[1,9,6]`) & $\mathrm{Mat}_3(\mathbb{F}_2)$ (`[1,49,294,168]`) rank histograms; `64/64` diagonal $\{0,1\}^3$ pairs; Remark D.3 5-point witness (`0, E00, E01, E11, E00+E11`): exact Leibniz $\det(G) = -1/4$ and $u^T G u = -1$ for $u=(2,-1,2,-2)^T$. | **PASS** |
| 3 | `oracle_3_flat_perm_and_hubs` | Independent Ryser permanent on $9\times 9$ `Prop E.1` matrix equals direct grid sum `31075` over $\mathbb{Q}$ (`1` mod `3`, `0` mod `5`), 2-cleared matrix vanishes (`0 mod 2`) vs true odd sum (`1 mod 2`); `334/334` balanced cuts ($k=3..8$) achieve $\min 81\|w_S\|^2/k^3 = 21/4 > 4$; `Thm E.11` ratio `125/819200000`. | **PASS** |
| 4 | `oracle_4_char2_perm_vs_hc_and_s41` | Exact $\mathbb{F}_2$ separation (`det=perm=0, HC=1`) on $3\times 3$ and $4\times 4$; `0/512` $3\times 3$ Pólya sign maps; independent reverse-edge recursive HC solver from vertex `38` on the `39`-vertex `Prop M.2` graph (edge weights strictly `{1,3,5,7,12}`, zero `1/2`) recovers the exact 4 cycles `[3, 5, 7, 12]` summing to `27` over $\mathbb{Z}$ (`1` in $\mathbb{F}_2$, `0` in $\mathbb{F}_3$, `2` in $\mathbb{F}_5$). | **PASS** |
| 5 | `oracle_5_contracting_unitriangular` | Independent generator-word construction & matrix multiplication over $\mathbb{F}_2$ across all `95` nonzero rank-1 upper-right blocks in $U_4(\mathbb{F}_2)$ (`23`) & $U_5(\mathbb{F}_2)$ (`72`): `44` endpoint-1 pairs max mult `4`, all `95` max mult `16`; `54/54` exact $\mathrm{SL}_3(\mathbb{F}_2[s]/(s^3))$ commutators. | **PASS** |
| 6 | `oracle_6_lowdeg_parse_tree_and_diag` | Direct expansion of 9-gate nonlinear circuit `((2+x0)x1+x2)^2(2+x0)` confirms exact degree `5` across $\mathbb{Z},\mathbb{F}_2,\mathbb{F}_3,\mathbb{F}_5$; Sec. 2.5 Boolean garbage agrees on `8/8` bits while collapsing `deg <= 3` (`1 -> 0` terms); squaring periods `F_3: 1, F_5: 1, F_7: 2`. | **PASS** |
| 7 | `oracle_7_border_laurent_closure` | Independent Laurent-ring evaluation over $\mathbb{Z}$ and $\mathbb{F}_2$ confirms `Lem N.2` cutoff $N=2^4\cdot 1=16$ preserves $\varepsilon^{\le 0}$ (`68` in $\mathbb{Z}$, `1` in $\mathbb{F}_2$); `Lem N.3` $129^4=276{,}922{,}881 < 2^{32}=4{,}294{,}967{,}296$; `Prop N.4` $\sigma_3$ gives `min_exp=0, [eps^0]=7` and mod-$2^4$ gives `[eps^0]=17`. | **PASS** |
| 8 | `VpVnpMechanismCerts.lean` (`Lean 4.36.0`) | Direct live `lean` invocation: `rc = 0`, `stderr = ""`, `0` warnings, `0` external imports, `0` `sorryAx`, `0` banned axioms. All `15/15` theorem statements audited non-vacuous and match `VP_VNP_MECHANISM_REPORT.md:120-123` verbatim (`3` `[]`, `4` `[propext]`, `5` `[propext, Quot.sound]`, `3` `[propext, Classical.choice, Quot.sound]`). | **PASS** |

---

## 3. Parity, Mutation, `BoolOp` & `zone_b_fuzzer` Gate Receipts

- **4-Mode `-I` Parity + `umask 077` + Simulated CI (`chmod 644 s75_vp_vnp_certificate.json`):** **`PASS ×5`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`, `umask 077` — every run `12/12 OK`, plus `--check --json`, `--standalone --json`, `--verify-lean --json` all `rc = 0`).
- **Live `aletheia-fast-mutate` (`verify_s75_vp_vnp.py`, `--workers 4 --timeout 180 --max-mutants 0 --json`):** **`PASS 75 / 75 (100.0%)`, `survived = 0, truncated = False`** (`333.9s`).
- **Null-Mutant-Verified Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, both production `.py` files):** **`null_controls = 2 / 2, killed = 148 / 148 (100.0%), survivors = 0`** (`verify_s75_vp_vnp.py: 91/91`, `s75_vp_vnp_mechanism_probe.py: 57/57`).
- **Official v2.1 `zone_b_fuzzer` (on existing surfaces):** **`CLI = 25/25`, `PY_FR1 (verify_certificate_dict) = 19/19` (`44/44`, `bypasses = 0, crashes = 0`)**; additional edge probes (`1==True` re-signed, lone UTF-16 surrogate `\ud800`, non-hex 64-char digest) all cleanly rejected as `VerifyError`. (See `S75-DEF-04` below regarding the report's `82/82` `FR0`/`SEC` over-claim.)

---

## 4. Confirmed Findings & Exact Minimal Fixes (`1` HIGH, `3` MEDIUM, `1` LOW)

### `S75-DEF-01` [HIGH — Blocking Verifier Soundness Defect]: Live `Lean 4.36.0` Static-Scanner & End-to-End `verify_lean_file` Bypass Suite (`verify_s75_vp_vnp.py:52-70, 239-416`)

Despite documenting *"Static R8/R9 audit + live Lean 4.36.0 kernel execution & strict axiom audit"* (`L6, L352`), `audit_lean_source` and `verify_lean_file` are defeated by **15 live-compiling (`lean_rc = 0`) static-scanner bypasses** and **6 full end-to-end `verify_lean_file` bypasses** (`static_clean = True`, `theorems_verified = 15`, `rc = 0`) on live `Lean 4.36.0`:

1. **Full Proof Forgery (`e2e_import_lean_elab_forge` — passes `verify_lean_file` end-to-end with `0` real proofs!):** Because `import`, `elab`, `syntax`, and `macro_rules` are unblocked in `_BANNED_LEAN_PATTERNS`, a `.lean` file that places dummy `theorem <short> : False := by trivial` and `#print axioms <thm>` inside an uninvoked `macro_rules` block (satisfying the regex checks at `L325-331`) and prints all 15 forged `'...' does not depend on any axioms` lines via `import Lean` + `open Lean Elab Command in elab "spoof_all" : command => do IO.println ...` passes `verify_lean_file` (`rc = 0, static_clean = True, theorems_verified = 15`).
2. **Kernel Typechecker Bypass (`e2e_debug_skipKernelTC_option` — passes `verify_lean_file` end-to-end):** `set_option debug.skipKernelTC true` is absent from `_BANNED_LEAN_PATTERNS` and disables the Lean 4 kernel checker completely (`static_clean = True, theorems_verified = 15`).
3. **Native-Execution Bypasses (`e2e_decide_bang_false`, `e2e_decide_paren_true` — pass `verify_lean_file` end-to-end):** `theorem aux_native : 1 = 1 := by decide (native := !false)` and `by decide (native := (true))` bypass `r"\bnative\s*:=\s*true\b"` (`L67`), execute compiled native code via `Lean.ofReduceBool` outside the `#print axioms` list, and pass `verify_lean_file` (`static_clean = True, theorems_verified = 15`).
4. **Arbitrary Initializer & Untracked Axiom Lines (`e2e_initialize_hook`, `e2e_extra_print_axioms` — pass `verify_lean_file` end-to-end):** `initialize pure ()` (and `builtin_initialize`) are unblocked; extra `#print axioms` lines are silently accepted because `verify_lean_file` checks subset inclusion (`L406-408`) instead of exact set equality.
5. **Ten Additional Live-Compiling (`lean_rc = 0`) `audit_lean_source` Bypasses (`static_clean = True`):**
   - Interpolated strings (`s!"{(by sorry : String)}"`, `s! "..."`, `f!"..."`, `!s!"..."`): `strip_lean_comments_and_literals:271` blanks everything between `"..."`, hiding executable `{...}` splices.
   - Raw strings (`r"\"`, `!r"\"`): `L276` treats `\"` inside a raw string as an escaped quote, swallowing subsequent `theorem fake : False := by sorry`.
   - `set_option debug.byAsSorry true`, `debug.proofAsSorry true`, `debug.terminalTacticsAsSorry true`, and direct `sorryAx False false` (plus static-only unblocked `Lean.ofReduceBool`, `Lean.ofReduceNat`, `#print axioms example`, and unterminated `"..."`/`«...»` literals).

- **Minimal Fix:** Port the `aletheia` R9/R10 Lean scanner (`publish/aletheia-fix-lean-gates-v2` `e06992dd`) into `verify_s75_vp_vnp.py`: tokenize raw strings (`r"..."`/`r#"..."#`), interpolated strings (`s!"..."`/`f!"..."`/`m!"..."` preserving `{...}` splices), and fail-closed unterminated literals/guillemets; block `import`, `debug.*`, `initialize`/`builtin_initialize`, `elab`/`elab_rules`/`syntax`/`macro`/`macro_rules`/`run_cmd`/`run_meta`, `sorryAx`/`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`, and any `native\s*:=` expression other than literal `false`; enforce exact `set(observed.keys()) == set(EXPECTED_LEAN_THEOREMS)`.

### `S75-DEF-02` [MEDIUM]: Single-Line `#print axioms` Parser Breaks on Genuine Lean `4.36.0` Wrapped Output (`verify_s75_vp_vnp.py:386-404`)

- **Live Reproducer:** A valid `Lean 4.36.0` theorem with a long identifier depending on `[Classical.choice, Quot.sound]` emits wrapped stdout: `'<long_name>' depends on axioms: [Classical.choice,\n Quot.sound]` (`lean rc = 0`). `verify_lean_file` rejects it with `VerifyError: Unexpected Lean stdout line: '...' depends on axioms: [Classical.choice,`. Separately, `observed[thm_name] = ...` silently overwrites duplicate lines.
- **Minimal Fix:** Rejoin continuation lines (lines not starting with `'`) onto the active record before matching `_AXIOM_NONE_RE`/`_AXIOM_LIST_RE`, and raise `VerifyError` if `thm_name in observed`.

### `S75-DEF-03` [MEDIUM]: Zone-B Atomic Write Hardlink/FIFO Overwrite & Non-Canonical `parse_q` (`verify_s75_vp_vnp.py:88-109, 188-236, 514-519`)

- **Live Reproducers:**
  1. `_write_bytes_atomic_safe` allows overwriting an existing hardlink (`st_nlink > 1`, `V75_WRITE_HARDLINK=ALLOWED`) and an existing FIFO (`V75_WRITE_FIFO=ALLOWED`), and uses string-path `_reject_symlink_ancestors` without `O_DIRECTORY | O_NOFOLLOW` `dir_fd` step-down.
  2. `parse_q` accepts non-canonical rationals (`"-0"`, `"01"`, `"2/4"`, `"3/1"`, `"0/2"` all accepted without error).
  3. `verify_certificate_dict:514-519` checks `len(digest) != 64` without validating lowercase hex `[0-9a-f]{64}` or using `hmac.compare_digest` (caught downstream by exact digest equality, so non-bypassable).
- **Minimal Fix:** Open the parent directory via `dir_fd` step-down (`O_DIRECTORY | O_NOFOLLOW`), inspect existing target with `os.lstat(leaf, dir_fd=dfd)` rejecting symlinks, non-regular files, and `st_nlink > 1`, then `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`; reject leading zeros, `-0`, `n/1`, and `math.gcd(abs(num), den) != 1` in `parse_q`; validate lowercase hex + `hmac.compare_digest` on `payload_sha256`.

### `S75-DEF-04` [MEDIUM — Report-vs-Code Surface Over-Claim]: `VP_VNP_MECHANISM_REPORT.md:148` Claims `82/82` 4-Surface ZBF (`CLI + FR1 + FR0 + SEC`), but `FR0` & `SEC` Do Not Exist

- **Evidence:** Direct inspection of all `23` functions defined in `verify_s75_vp_vnp.py` plus full-directory grep (`FR0_SEC_HITS = {'VP_VNP_MECHANISM_REPORT.md': ['FR1', 'FR0', 'SEC']}`) shows ONLY `verify_certificate_dict(cert: object)` (always full replay `FR1`). Neither a `full_replay=False` (`FR0`) code path nor a `secondary_audit` (`SEC`) entrypoint exists in `verify_s75_vp_vnp.py`. The actual distinct verified surfaces are `2` (`CLI = 25/25`, `FR1 = 19/19`, total `44/44`).
- **Minimal Fix:** Either add `full_replay: bool = True` to `verify_certificate_dict` (implementing a genuine structural/schema/digest/invariant `FR0` surface) plus `secondary_audit(cert)` (`SEC`) and re-run 4-surface ZBF (`82/82`), OR update `VP_VNP_MECHANISM_REPORT.md:148` to accurately report `2-surface ZBF (CLI 25 + FR1 19 = 44/44)`.

### `S75-DEF-05` [LOW — Minor Polish / Public-PR Hygiene]:

- `VP_VNP_MECHANISM_REPORT.md:155-161` lists `5` sibling frozen artifacts (noting `VP_VNP_MECHANISM_REPORT.md` itself is the 6th frozen file in the directory).
- Before staging any public PR, remove internal expedition shorthand from `VP_VNP_MECHANISM_REPORT.md` (`Track S75-MECHANISM`, `Track S75-FORENSICS`, `Track S41`, `4-Mode`, `Zone-B`, `Law 4`).
- Note that `VpVnpMechanismCerts.lean:9,121` labels the `Remark D.3` 5-point witness as `Mat_3(F_2)` while the 4 nonzero matrices `E00, E01, E11, E00+E11` live in `Mat_2(F_2)` (already accurately explained at `VpVnpMechanismCerts.lean:124` and `VP_VNP_MECHANISM_REPORT.md:92-100` as canonically embedded in `Mat_\mu(F_2)` for all $\mu \ge 2$).

---

## 5. Summary Recommendation

- **Mathematical & Formal Core:** `s75_vp_vnp_mechanism_probe.py`, `s75_vp_vnp_certificate.json`, and `VpVnpMechanismCerts.lean` (`15/15` pure-`Init` `Lean 4.36.0` theorems) are **`100.0%` verified with ZERO defects** — safe to rely on as mathematical/formal ground truth.
- **Required R2 Remediation Before Public Staging:** Patch `verify_s75_vp_vnp.py` (close `S75-DEF-01`, `S75-DEF-02`, `S75-DEF-03`, and either add `FR0`/`SEC` or correct `VP_VNP_MECHANISM_REPORT.md:148` for `S75-DEF-04`), add negative regression tests in `test_s75_vp_vnp_r5.py` covering all `6` live E2E Lean exploits + wrapped `#print axioms` + hardlink/FIFO write + non-canonical `parse_q`, and re-run `AUDIT-175R2`.
