# Adversarial External & Deterministic Delta-2 Audit — `Track S161` (`EXP-Q44a`, `#4296`)

- **Target Track:** `track-s161-z123-affine-zpoly-disproof/` (`10` delivered files; CPU-only; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Companion Manuscript Cross-Checked:** `publications/papers/s161-affine-zpoly-counterexample/paper.typ` (`39,743` B, `SHA-256 = b8a6b2520743abc160981257fc36fa75d29856dc1fc63fee2f2b61273bf6972d`) & `paper.pdf` (`483,818` B, `10` pages, `SHA-256 = ed1f2896b7492051e2ebf6062b9667037c3ddcf80754f18ae722b6aafc7a447b`)
- **Prior Round:** [AUDIT-S161-EXP-Q44A.md](AUDIT-S161-EXP-Q44A.md) (`NEEDS-FIX` — `HIGH 2 · MED 5 · LOW 3`)
- **Delta-2 SHA-256 Manifest (`9/9` Verified Against `REPORT.md:99-109` + `REPORT.md`):**
  - `ZPolyCounterexample.lean`: `44a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26` (`47,882` B, `1,071` LOC, `62` theorems)
  - `lakefile.toml`: `6e26024feb14dba53e43bc1303258b134809855e80e3973270bc0355c9248446` (`113` B)
  - `lake-manifest.json`: `50e534cfda6b85b96c09dd488e7178d1fbabc2bf9c56307e697a9c8012f0457c` (`133` B)
  - `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` (`25` B)
  - `s161_z123_zpoly_certificate.json`: `5701c2fe310a6997d00de5cbc9d72d6a3de75a7135c6f51cf1fd846b5e1e1763` (`11,812` B; `payload_sha256 = 1a705b21a53aa63d583570601462a76440fe7739ff1cdc6f2b1fcc3ec39b6558`)
  - `s161_z123_zpoly_oracle.py`: `897994b6deb007588acb2fe72da7f77b03de3e4f45c125562f3494e8eedc3e34` (`67,371` B)
  - `verify_s161_z123_zpoly.py`: `732b782ede9eb4a5c80a7a0407636891fd076f9fdad82e66e1dbbb4efc46b708` (`21,034` B)
  - `test_s161_z123_zpoly_r5.py`: `40383b255d35fb00e77ba16dc8ec77ca6f603321c35aba5ac670eb6c211aa4d3` (`29,909` B)
  - `README.md`: `00194099d85b378b4079f9c5e1c5a72f84b3ec64c9f27be1265e108e2b3d914e` (`12,534` B)
  - `REPORT.md`: `8ea8070d2eb4e923c00e4a83ab7459d8b5dbda6f31d4fe483948de0d8ae767d0` (`22,179` B)
- **Disjoint 2-Family External Audits (Strict Read-Only `/dev/shm/cr_s161_d2`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, Vendor-Blind Prompts; Cleaned Afterward):**
  - Anthropic `claude` (`2.1.332`, `-p --strict-mcp-config --tools "Read,Grep,Glob" --permission-mode plan --effort medium --no-session-persistence --output-format text`, `CLAUDE_RC=0`): **`VERDICT: NEEDS-FIX | HIGH: 0 | MED: 2 | LOW: 8`**
  - Mistral `vibe` (`3.1.4`, `--model mistral-large-4-0 --enabled-tools read_file --auto-approve --trust`, session `0a6e29b7-7a50-f7a3-08cc-de9325a5a6e9` + zero-tool `--resume` harvest `VIBE_RESUME_RC=0`): **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 6`**
- **Combined External + Local Live Verdict (`#4100` Threat Model):** **`NEEDS-FIX`** (**`HIGH: 0 · MED: 2 · LOW: 9`** — all Round-1 `HIGH-1..2`, `MED-1..5`, and `LOW-1..3` code/security/Lean/sweep/spread closures verified, while two release-blocking `MED` documentation/bibliography/verification-claim defects plus a `LOW` worked-example typo in `REPORT.md:36`/`paper.typ:79` must be patched before `Foundation-0/math0` & `alphaXiv` release).

---

## 1. Round-1 Remediation Closure Matrix (`HIGH 2 · MED 5 · LOW 3`)

| Round-1 Item | Status | Verified Delta-2 Evidence |
|---|---|---|
| `[HIGH-1]` `10^k` exponents & values (`README`/`REPORT`/`paper.typ` vs cert) | **CLOSED** | Programmatically verified all `12/12` witnesses (`z1`, `z2`, `z3`, `z2^2 - z1*z3`), `10^k` exponents (`64, 62, 61, 47, 46, 44, 42, 44, 42, 44, 41, 44`), reduced ratios, and all `4` shrinkage fractions (`14920471/{532059, 461516, 391162, 391121}`) match across `README.md:21-32`, `REPORT.md:24-62`, `paper.typ:141-218`, and `s161_z123_zpoly_certificate.json:195-303`. |
| `[HIGH-2]` `verify_s161_z123_zpoly.py` Zone-B `--write` safety | **CLOSED** | `write_cert` (`:435-466`) runs `check_no_symlink_ancestors`, `_open_parent_nofollow`, `leaf != ".."`, `os.lstat(..., dir_fd=dfd)` (`S_ISREG`, `st_nlink == 1`), `O_EXCL | O_NOFOLLOW` temp write loop, and dir-fd `os.replace`. Live probes `--write <symdir>/../victim.json` (`SYMLINK_ANCESTOR`), symlink leaf (`SYMLINK_ANCESTOR`), hardlink (`HARDLINK_TARGET`), and `..` leaf (`BAD_PATH_LEAF`) all exited `RC=2` leaving `victim.json` untouched (`KEEP_ME\n`). |
| `[MED-1]` `strict_json_equal` bool/int type confusion | **CLOSED** | `strict_json_equal` (`:214-232`) enforces recursive `type(a) is type(b)`. Live probe with `"lean_files": true` failed closed at `--check --json` with `RC=2`, empty stdout, stderr `CERT_MISMATCH`. |
| `[MED-2]` Prop. 3.11 cross-coset intersection claim | **CLOSED** *(worked-example typo noted)* | `README.md:7`, `REPORT.md:36`, and `paper.typ:78-79` now state intra-coset planes intersect in `<= 1` point and cross-coset planes meet in rank `<= 2 = r - 2` (at most a rank-`2` affine line of `<= q` points, never a rank-`3` hyperplane). *(See `[LOW-1]` below for the `{(0,0),(1,0)}` vs `{(0,0),(1,1)}` typo in the added `F_4` example.)* |
| `[MED-3]` Lean theorem names, `62` count, and scope honesty | **CLOSED** | `ZPolyCounterexample.lean` (`1,071` LOC) contains `62` `theorem` declarations matching `62` `#print axioms` lines (`100%` set equality), including `ag4_elem_q27_m461_threshold_witness` and `ag4_spread_q23_m461_control_witness`. All cited names in `README.md:43`, `REPORT.md:84-93`, and `paper.typ:232-239` match verbatim; integer `q >= 27` scope, Python-delegated matroid/spread verification, and `allowedNorms25` (`-1=4` + `11/11` non-self-inverse reciprocal pairs in `F_25* \ {1}`) verified exact. |
| `[MED-4]` Full `651/651` `PG(3, 25)` point-partition check | **CLOSED** | `verify_pg3_q25_parallelism` executes `check_point_partition` on `D_1`, all `26` base Hall spreads, and all `624` shifted spreads (`651/651` spreads, `16,276` points each, `407,526` distinct Plucker lines, `0` overlaps). |
| `[MED-5]` Full sweeps, `6` controls, `pconn`, `BoolOp` counts | **CLOSED** *(pconn wording flagged in `MED-1`)* | `[0..729]` (`269/269` failing in `[461, 729]`), `[0..651]` (`56/56` failing in `[510, 565]`), all `6` negative controls (`1.029858`, `1.151786`, `1.146531`, `1.066830`, `1.066826`, `1.034964`, `11.639961`, `11.826325`, `72.378997` verified to 8 decimal places), `pconn` `q=2` `m=1..4` (`17/17` orbits, `41` tuples/`m`, `0` mismatches), and `5` `ast.BoolOp` nodes (`15/15` killed) verified. |
| `[LOW-1..3]` Pair partition, `denom==1`, `st_nlink==1`, CLI, Lean regex, hygiene | **CLOSED** *(TOCTOU note in `LOW-2`)* | `len(seen_pairs) == 4005` & `pair_sum == 4005` (`oracle.py:468-469`), `scaled.denominator == 1` (`:988`), `read_strict_bytes` `st_nlink == 1` (`verify:106`), live `--json=1` -> `RC=2` JSON on both CLIs, `_FORBIDDEN_LEAN_RE` updated, zero internal `SOP`/`PREREG`/`Wave`/`/home/` leaks across `README.md`, `REPORT.md`, and `paper.typ`. |

---

## 2. Release-Blocking Findings (`MED: 2`)

1. **`[MED-1]` `README.md:40`, `REPORT.md:55`, `paper.typ:129`, `s161_z123_zpoly_oracle.py:1128-1130, 1170-1235` — Parallel-Connection Cross-Check Builds Rank-`4` `L(M_{2,m})`, Not Rank-`7` `L(P(M_{2,m}, M_{2,m}))`:**
   - All three documents and `oracle.py:1129` state that the `17`-orbit DAG is *"cross-checked directly against explicit un-quotiented finite lattices $L(P(M_{2,m}, M_{2,m}))$"* for $m \in \{1, 2, 3, 4\}$.
   - In fact, `oracle.py:1170` only constructs the rank-`4` single-summand lattice `lat_mq = build_lattice_from_hyperplanes(16 + m_q2, 4, hyps_mq)` ($L(M_{2,m})$), and `_alpha_ex_lp` (`:1193-1227`) pairs flats of `lat_mq` using the same basepoint-rank rule `prk = r1 + r2 - t` used by `_alpha_pconn_pair` (`:963-968`). It never constructs the rank-`7` lattice $L(P(M_{2,m}, M_{2,m}))$.
   - **Independent Mathematical Check:** We independently constructed the true raw rank-`7` bitmask flat lattices $L(P(M_{2,1}, M_{2,1}))$ (`|E| = 33`, `14,440` hyperplanes) and asymmetric $L(P(M_{2,1}, M_{2,2}))$ (`|E| = 34`, `14,456` hyperplanes), verified Oxley Prop. 2.1.24 upward-cover partitions across all ranks `0..6`, and confirmed `0/41` mismatches against `_alpha_pconn_pair` on both. The underlying `|E| = 782,242` (`38.15×`) math is **sound**, while `README.md:40`, `REPORT.md:55`, `paper.typ:129`, and `oracle.py:1129` must either construct the true rank-`7` $L(P(M_{2,m}, M_{2,m}))$ explicitly at $q = 2$ or describe the current `L(M_{2,m})` basepoint-paired check accurately.

2. **`[MED-2]` `README.md:70-75` vs. `paper.typ:262-278` — Five Corrupted Author Names, Titles, & Venues in `README.md` Bibliography:**
   Cross-checked directly against live arXiv metadata and `paper.typ:262-278` (where `paper.typ` has the accurate entries):
   - `README.md:70`: lists **`T. Elias`**, N. Proudfoot, and M. Wakefield (actual: **Ben Elias**, `B. Elias` in `paper.typ:270`, `arXiv:1412.7408`).
   - `README.md:71`: lists **`K. Bérczi`**, B. Coron, C. Eur, and S. Li, *"Counterexamples to log-concavity conjectures for matroids via hyperplane coalescence"* (actual `arXiv:2610.17135`: **Gergely Bérczi**, `Bérczi, G.`, title *"Chow polynomials and chain polynomials of matroids are not log-concave"* as in `paper.typ:262`).
   - `README.md:72`: lists **`X. Cheng and F. Liu`**, *"Kazhdan–Lusztig polynomials of matroids are not always unimodal"* (actual `arXiv:2607.24186`: **Ronnie Cheng and Shurui Liu**, `Cheng, R., & Liu, S.`, title *"Kazhdan–Lusztig polynomials of matroids need not be unimodal"* as in `paper.typ:264`).
   - `README.md:74`: cites only *"Cyclic packings of the projective space of order 8, Rend. Mat. (6) 6, 33–40, 1973"* for general $q$, whereas the general $\mathrm{PG}(3, q)$ packing paper is *"Packings of $\mathrm{PG}(3, q)$"*, C.I.M.E. Vol. 60, pp. 193–199, 1973 (as in `paper.typ:268`).
   - `README.md:75`: lists F. Pavese and P. Santonastaso, *"Parallelisms of $\mathrm{PG}(3, q)$ consisting of Hall spreads"* (actual `arXiv:2506.16271`: *"On line-parallelisms of $\mathrm{PG}(3, q)$"* as in `paper.typ:276`).

---

## 3. Non-Blocking `LOW` Findings (`9` Triaged Items)

- **`[LOW-1]` Wrong Worked Intersection Point (`REPORT.md:36`, `paper.typ:79`):** Both state that in $A_{4,2}$ over $\mathbb{F}_4$, $\phi_{1,0}(x) = x$ and $\phi_{0,1}(x) = x^2$ meet along `{(0, 0), (1, 0)}`. Direct evaluation confirms $W_{1,0} = \{(x, x)\}$ and $W_{0,1} = \{(x, x^2)\}$ meet at `{(0, 0), (1, 1)}`; `(1, 0)` lies on neither plane. *(Fix alongside `MED-1..2` before `alphaXiv` upload.)*
- **`[LOW-2]` Pinned-Byte Re-Read TOCTOU Window (`verify_s161_z123_zpoly.py:314-315` vs. `REPORT.md:115`):** `verify_lean_package` reads, audits, and SHA-verifies the `4` Lean files (`:345-382`), then `default_live_lean_runner` calls `read_strict_bytes` again (`:315`) rather than staging the already-hashed in-memory `bytes` buffers (`tc_raw`, `lf_raw`, `mf_raw`, `lean_raw`).
- **`[LOW-3]` Axiom Output Theorem-Name Binding (`verify_s161_z123_zpoly.py:280-298`):** `validate_axiom_lines` checks `len == 62` and `ALLOWED_AXIOMS`, without verifying the theorem identifier prefix on each `#print axioms` output line (mitigated when `PINNED_LEAN_SHA256` is enforced).
- **`[LOW-4]` Pre-`O_EXCL` Temp Filename Cleanup (`verify_s161_z123_zpoly.py:449-465`):** `tmp_name` is assigned before `os.open(..., O_EXCL)` succeeds, so an `O_EXCL` collision would enter `finally` and unlink the pre-existing file of that exact name.
- **`[LOW-5]` CLI Parser & Oracle Handler Hardening (`verify_s161_z123_zpoly.py:489`, `s161_z123_zpoly_oracle.py:1592, 1608-1614`):** Both parsers omit `allow_abbrev=False` (accepting prefixes like `--chec`); `oracle.main` catches only `ZPolyError` rather than `OSError`/`RecursionError`.
- **`[LOW-6]` Lean Static Denylist Word-Boundary & Extra Lake Keys (`verify_s161_z123_zpoly.py:34-49`):** `_FORBIDDEN_LEAN_RE` omits `run_elab`/`run_tac` and uses `\b` word boundaries; `_TOML_REQUIRE_RE` checks only `require` (mitigated while `PINNED_*_SHA256` pins are enforced).
- **`[LOW-7]` Unpersisted / Hardcoded Reference Numbers (`paper.typ:94, 116`, `s161_z123_zpoly_oracle.py:1579-1586`, `README.md:22` vs. `paper.typ:142`):** `1.057819` (`q=25, s=625, m=625`; live verified `1.05781878`) and $Z_{A_{4,3}}(t) = 1 + 5142 t + 21222 t^2 + 5142 t^3 + t^4$ (verified exact) are absent from `s161_z123_zpoly_certificate.json`; `pillar4_prior_art_law4` stores static constants; `README.md:22` renders shrinkage `—` for the `PG(5, 25)` control while `paper.typ:142` shows `1.46×` (`29840942/20376302 = 1.4645`).
- **`[LOW-8]` Test-File `__float__()` Call (`test_s161_z123_zpoly_r5.py:581` vs. `REPORT.md:121`):** `test_ast_zero_floats_asserts_and_local_paths` evaluates `Fraction(1, 2).__float__()` to obtain `float`'s type object while `REPORT.md:121` states `"0 floats"` for the test suite (`oracle.py` and `verify.py` genuinely have `0` floats).
- **`[LOW-9]` Descriptive-Only `allowedNorms25` Claim & Minor Prose Alignment:** `ZPolyCounterexample.lean` `f625_closed_form_good_set_valid` proves `goodSetP25.length = 26`, `norm625 5 = 2 ∈ allowedNorms25`, unit-circle norms, and `allPairsGood = true`, leaving the `11`-reciprocal-pair property descriptive (independently verified exact in Python); `REPORT.md:71` says Cheng–Liu `"Disproves unimodality"` while `paper.typ:19` says `"disproved log-concavity"` and `paper.typ:37` says `"disproved log-concavity and real-rootedness"`. *(Note: one secondary auditor observation regarding `REPORT.md` §6 listing 9 of 10 files was checked and rejected as a non-issue because `test_s161_z123_zpoly_r5.py` is listed at `REPORT.md:108` and `REPORT.md` cannot self-hash.)*

---

## 4. Independent Deterministic, Live Lean `4.36.0`, & Adversarial Verification Matrix

| Check | Result | Verified Output / Details |
|---|---|---|
| `3× -I` parity: `verify_s161_z123_zpoly.py --check --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | Bit-identical stdout SHA-256 `5701c2fe310a6997d00de5cbc9d72d6a3de75a7135c6f51cf1fd846b5e1e1763` (`×3`, matches certificate file) |
| `3× -I` parity: `s161_z123_zpoly_oracle.py --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | Bit-identical stdout SHA-256 `7e547cf9314dc55055d5f102fd853514b00f6c60eca61e7e07bd2649b9227eb9` (`×3`) |
| `3× -I` parity: `test_s161_z123_zpoly_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `Ran 8 tests ... OK ×3` (`21.171s`, `21.907s`, `23.938s`, `0` skips) |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean --check --json` (`Lean 4.36.0`) | **`PASS`** | Both `RC=0` with bit-identical stdout `5701c2fe310a6997d00de5cbc9d72d6a3de75a7135c6f51cf1fd846b5e1e1763` and `0` `.lake/` residue (`62/62` theorems audited) |
| `aletheia audit-check` on track (`--lean-audit --strict-ancestors --safety-scan --strict-unseeded --scripts ...`) | **`PASS`** | `10` files scanned, `2/2` R4 scripts bit-identical, `1` Lean file clean (`0` findings/notices), `ancestor_permissions` passed, `safety_scan.clean = true` (`0` findings), `0` CRLF/`__pycache__`/symlinks/bare asserts |
| `aletheia audit-check` on `paper.typ` (`--safety-scan --json`) + `paper.pdf` check | **`PASS`** | `safety_scan.clean = true` (`0` findings); `paper.pdf` `10` pages, `483,818` B (`6` occurrences of `782,242`) |
| Whole-file `ast.BoolOp` mutation (`3` in oracle + `2` in verifier) | **`15/15 (100.0%)`** | `5/5` `OP_SWAP` + `10/10` `SUBCOND_DEL` killed (`0` survivors) |
| Live adversarial Zone-B CLI probes (`7/7`) | **`7/7 RC=2`** | `--write <symdir>/../victim.json` (`SYMLINK_ANCESTOR`, `victim.json` intact), `--write` symlink leaf (`SYMLINK_ANCESTOR`), `--write` hardlink (`HARDLINK_TARGET`), `--write ../..` (`BAD_PATH_LEAF`), `--check` `lean_files: true` (`CERT_MISMATCH`), `verify --json=1` (`BAD_CLI_ARGS`), `oracle --json=1` (`BAD_ORACLE_ARGS`) |
| Independent true rank-`7` `L(P(M_{2,m}, M_{2,m}))` bitmask lattice check (`(1,1)` `|E|=33`, `(1,2)` `|E|=34`) | **`PASS` (`0/82` mismatches)** | Raw flat lattices (`14,440` and `14,456` hyperplanes) verified 100% against Oxley Prop. 2.1.24 cover-partition axioms and matched `_alpha_pconn_pair` across all `41/41` rank tuples in both cases |

---

## 5. Required Delta-3 Remediation Before `Foundation-0/math0` & `alphaXiv` Submission

1. **Fix `MED-1` (`oracle.py`, `README.md:40`, `REPORT.md:55`, `paper.typ:129`):** Either build and check the true explicit rank-`7` lattice $L(P(M_{2,m}, M_{2,m}))$ at $q = 2$ directly (e.g., $m \in \{1, 2\}$ via bitmask flat closure) or update the prose across `README.md`, `REPORT.md`, `paper.typ`, and `oracle.py:1129` to state accurately that `oracle.py` builds the rank-`4` lattice $L(M_{2,m})$ and checks un-quotiented basepoint-typed flat pairing sums against the `17`-orbit DAG.
2. **Fix `MED-2` (`README.md:70-75`):** Align all bibliography author initials, paper titles, and Denniston 1973 venue/title with `paper.typ:262-278` (`B. Elias`, `G. Bérczi` *"Chow polynomials and chain polynomials of matroids are not log-concave"*, `R. Cheng and S. Liu` *"Kazhdan–Lusztig polynomials of matroids need not be unimodal"*, `R. H. F. Denniston` *"Packings of PG(3, q)"* C.I.M.E. 1973, and `F. Pavese and P. Santonastaso` *"On line-parallelisms of PG(3, q)"*).
3. **Fix `LOW-1` (`REPORT.md:36`, `paper.typ:79`) & High-Value `LOW`s:** Change `{(0, 0), (1, 0)}` to `{(0, 0), (1, 1)}`, stage pre-read pinned Lean bytes in `default_live_lean_runner` (`LOW-2`), guard `tmp_name` cleanup after `O_EXCL` (`LOW-4`), check theorem-name prefixes in `validate_axiom_lines` (`LOW-3`), set `allow_abbrev=False` + catch `OSError`/`RecursionError` in `oracle.main` (`LOW-5`), and qualify `test_s161_z123_zpoly_r5.py` `REPORT.md:121` (`0` float literals in AST vs `.__float__()` call).
