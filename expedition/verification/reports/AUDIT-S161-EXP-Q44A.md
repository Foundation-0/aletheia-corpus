# External, Hardened, & Deterministic Audit — `Track S161` (`EXP-Q44a`, `#4267`)

- **Target Track:** `track-s161-z123-affine-zpoly-disproof/` (`10` delivered files; CPU-only, `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Snapshot Integrity (`10/10` SHA-256 Verified):**
  - `ZPolyCounterexample.lean`: `bd55fae12fc4653ba7440e49d35567d00f96314db7c5a08b769f50b26b1a8efe` (`45,427` B)
  - `lakefile.toml`: `6e26024feb14dba53e43bc1303258b134809855e80e3973270bc0355c9248446` (`113` B)
  - `lake-manifest.json`: `50e534cfda6b85b96c09dd488e7178d1fbabc2bf9c56307e697a9c8012f0457c` (`133` B)
  - `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` (`25` B)
  - `s161_z123_zpoly_certificate.json`: `61dbff2494818dadc2829d02e5b863e40470a917d95412e14465f06ceae2c782` (`9,014` B; `payload_sha256 = 1650a8dbf62f3b6e7a7ea35442131df7cbe81c0d360503c73efa91b49fff47ef`)
  - `s161_z123_zpoly_oracle.py`: `11cf2233bec40502c06a4ebf6ae69b6b1346edbcd89d8fbd89484afb870a8eca` (`52,475` B)
  - `verify_s161_z123_zpoly.py`: `fb8d05381a74c49fb50492ee0cda3841014b502435c09809e279a38d21e815b3` (`18,546` B)
  - `test_s161_z123_zpoly_r5.py`: `73603bc9c948481d638eb5955c3e85115ba91c887ea81cb6019d42ce71dc3cc5` (`23,753` B)
  - `README.md`: `23f5230183131462796c996234b8cbd2d7af86b8f05c752e149743aa6d411770` (`10,634` B)
  - `REPORT.md`: `db9c3d2754ee453a28aeb86e46eb3f7bce6ce5b2913406bf47e71e321d374a82` (`15,500` B)
- **Dual Disjoint External Audits (Strict Read-Only `/dev/shm/cr_s161`, Vendor-Blind):**
  - Mistral Vibe (`mistral-large-4-0`, `vibe 3.1.4`): **`NEEDS-FIX | HIGH: 1 | MED: 2 | LOW: 3`**
  - Anthropic Claude (`claude 2.1.332`): **`NEEDS-FIX | HIGH: 1 | MED: 9 | LOW: 9`**
- **Combined External + Local Live Verdict:** **`NEEDS-FIX`** (Release-blocking defects before `Foundation-0/math0` & `alphaXiv` paper: **`HIGH 2 · MED 5`** verified directly against files and live execution; underlying combinatorial constructions verified independently sound).

---

## 1. Release-Blocking Findings (`HIGH 2 · MED 5`)

1. **`[HIGH-1]` `README.md:21-30` — `8/12` Headline Table Base-10 Exponents Wrong vs. Certified Values:**
   Directly verified against `s161_z123_zpoly_certificate.json:124-231` (exact signs, ground sets, and `z2^2/(z1 z3)` ratios match, while powers of `10` are wrong on 8 rows):
   - `:21` `guoriyue/z123` (`PG(5, 27)`): `README.md` prints `10^67`; actual certificate value is `-3.062906... × 10^64` (`65` digits, off by `10^3`).
   - `:22` `PG(5, 25)` full control: `README.md` prints `10^64`; actual is `+1.762969... × 10^62` (`10^2` off).
   - `:23` `PG(5, 25)` `m = 13,000`: `README.md` prints `10^62`; actual is `-6.255286... × 10^61` (`10^1` off).
   - `:24` `AG(4, 27)` `m = 729`: `README.md` prints `10^46`; actual is `-1.223692... × 10^47` (`10^1` off).
   - `:25` `AG(4, 27)` `m = 618`: `README.md` prints `10^45`; actual is `-8.390772... × 10^46` (`10^1` off).
   - `:28` `AG(4, 25)` spread `m = 537`: `README.md` prints `10^45`; actual is `-2.129748... × 10^44` (`10^1` off).
   - `:29` `AG(4, 25)` spread `m = 510`: `README.md` prints `10^43`; actual is `-5.633915... × 10^42` (`10^1` off).
   - `:30` `P(M, M)` `m = 537`: `README.md` prints `10^45`; actual is `-4.866177... × 10^44` (`10^1` off).
   *(Rows `:26` `10^44`, `:27` `10^42`, `:31` `10^41`, and `:32` `10^44` match.)*

2. **`[HIGH-2]` `verify_s161_z123_zpoly.py:405-411, 419-425` — Zone-B `--write` Symlinked-Ancestor `..` Path Escape & Non-Atomic `O_TRUNC` (LIVE REPRODUCED `RC=0`):**
   - `write_cert` only opens the target leaf with `os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW`, without calling `check_no_symlink_ancestors` / `_open_parent_nofollow`, checking `st_nlink == 1`, or writing to an `O_EXCL` temp file + atomic `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`.
   - **Live Repro:** Running `verify_s161_z123_zpoly.py --write <symlink>/../victim.json` exited **`RC=0`** and followed the symlinked ancestor + `..` to truncate and overwrite a pre-existing `victim.json` outside the intended parent (`7 B -> 9,014 B`). (`--check <sub>/../outside.json` failed closed with `SYMLINK_ANCESTOR` / `CERT_MISMATCH` `RC=2`.)

3. **`[MED-1]` `verify_s161_z123_zpoly.py:454` — `--check` `cert == payload` Boolean/Integer Type Confusion (LIVE REPRODUCED `RC=0`):**
   - `run_cli` checks `cert == payload` using Python equality where `True == 1` and `False == 0`.
   - **Live Repro:** Flipping `"lean.lean_files"` from `1` to `true` in a JSON file passed `verify_s161_z123_zpoly.py --check <bool_spoof.json> --json` with **`RC=0`**. Harden `--check` with recursive type-preserving equality (`type(a) is type(b)`) and enforce exact byte/LF/SHA checks cleanly.

4. **`[MED-2]` `REPORT.md:37` (and `README.md:7`) — Mathematically False Geometric Intersection Claim:**
   - `REPORT.md:37` states that across cosets `a != a'`, $\dim_{\mathbb{F}_q}(\ker(\phi_{u,a} - \phi_{u',a'})) \le 1$, *"so any two affine $2$-planes from distinct parallel classes intersect in at most one point ($\operatorname{rk}(F \cap F') \le 1 = r - 3$)"*.
   - **Verified Counterexample:** Over $\mathbb{F}_4$ ($q = 2$), $\phi_{1,0}(x) = x$ and $\phi_{0,1}(x) = x^2$ meet along the $1$-dimensional subspace $\{(0,0), (1,0)\}$ (`2` points, an affine line of rank `2`); exhaustively over all cross-coset plane pairs in $A_{4,2}$, `diff_coset` intersection sizes are `[0, 1, 2]` (`max rank in lat = 2 = r - 2`). Hyperplane coalescence (BCEL Proposition 3.11) requires $\operatorname{rk}(H \cap H') \le r - 2 = 2$ (disjoint parallel $2$-planes *within* each coset and intersection at most a rank-$2$ affine line *across* cosets), not $\le 1$ point (`README.md:7` should also clarify "parallel direction spaces at infinity intersect trivially", rather than affine 2-planes themselves).

5. **`[MED-3]` `README.md:43`, `REPORT.md:77-83`, `ZPolyCounterexample.lean:790,803,943,961` — Nonexistent Cited Lean Theorem Names & Scope Overclaims:**
   - `README.md:43` & `REPORT.md:83` cite `goodSetP_all_pairs_valid` (actual: `f625_closed_form_good_set_valid` at `ZPolyCounterexample.lean:961`).
   - `REPORT.md:77-83` further cites nonexistent theorem names `evalP_pos_of_allPos` (actual: `evalP_pos_of_coeffs_pos`), `evalP_shift_pos_of_ge` (`neg_of_shiftFast_neg_coeffs_pos`), `z1Pair_eq_z1Bilin`/`z2Pair_eq_z2Bilin`/`z3Pair_eq_z3Bilin` (`z1Pair_eq_bilin` etc.), `eval_z1Poly`/`eval_z2Poly`/`eval_z3Poly` (`evalP_z1Poly` etc.), `eval_defectPoly1296` (none; uses `trimmed_defect_bridge` / `pg5Defect_eq` / `ag4Defect_eq`), `projGab_scaled_matches` (`evalFlagPoly_projGabPoly6`), `elemAff_scaled_matches` (`evalFlagPoly_affElemPoly6`), `spreadAff_scaled_matches` (no spread polynomial bridge exists in Lean), `pg5_zpoly_not_log_concave_of_ge_27` (`..._for_all_q_ge_27`), `ag4_elem_zpoly_not_log_concave_of_ge_27` (`..._for_all_q_ge_27`), and `elem_ground_set_strictly_smaller_of_ge_2` (`ag4_ground_set_strictly_smaller_than_pg5`), and lists `AG(4, 27)` `m = 461` and the `AG(4, 23)` control as Lean theorems (neither appears in `ag4_elem_q27_witnesses` `:875-886` or elsewhere in `ZPolyCounterexample.lean`; note `m = 510` *is* in `ag4_spread_q25_submillion_witnesses` `:901-913`).
   - Scope accuracy (`Law-5`): `pg5_zpoly_not_log_concave_for_all_q_ge_27` (`:790`) and `ag4_elem_zpoly_not_log_concave_for_all_q_ge_27` (`:803`) quantify over all integers `q >= 27` on the closed-form flag polynomials (`projGabFlag`, `affGabFlag`) without prime-power restriction or matroid/EPW formalization (`PG(5,q)`/`AG(4,q)` geometries only exist at prime powers `q`). `f625_closed_form_good_set_valid` (`:961`) checks `norm625 a in allowedNorms25` (`[2,4,5,6,7,8,10,12,13,16,19,21]`, which actually mixes 6 $\mathbb{F}_{25}$ squares `{2,4,6,12,13,21}` and 6 non-squares `{5,7,8,10,16,19}`) and `goodTriplePairOk` without formally linking to spreads.

6. **`[MED-4]` `s161_z123_zpoly_oracle.py:707, 731-733` vs. `README.md:42` / `REPORT.md:51` — Oracle Only Runs `check_point_partition` on `2/651` Spreads:**
   - The oracle verifies point partitioning (`16,276` points covered) only on `D_1` (`:707`) and the 1st base Hall spread (`idx_v == 0`, `:731-733`), skipping the other `25` base Hall spreads (`649/651` spreads only check `len == 626` distinct lines and pairwise line disjointness). Add `check_point_partition` across at least all `27` base spreads (or all `651/651`, which takes only ~11.5s).

7. **`[MED-5]` `README.md:8,11`, `REPORT.md:42,49,54-56,108-112`, `s161_z123_zpoly_oracle.py:1096-1103` — Unrecorded Sweeps/Controls, `1.029796` Discrepancy, & `m=1`-Only `pconn` Check:**
   - `oracle.py` and `certificate.json` only evaluate `{461, 618, 729}` (`AG(4,27)`) and `{510, 537}` (`AG(4,25)`); the full range sweeps `m in [461, 729]` (`README:8`/`REPORT:42`) and `m in [510, 565]` (`REPORT:54`), plus the negative controls (`q=25, s=625` partial spread at `REPORT:49`, `q=23 P`, mixed `(25, 23)`, `3-connected`, `rank-6` at `REPORT:56`), are not executed or persisted in `oracle.py`/`certificate.json`. Moreover, `REPORT.md:49` reports partial-spread `s=625` min symmetric ratio `~1.029796`, whereas exact evaluation across all `m in 1..625` yields min **`1.029858`** at `m=537`.
   - `oracle.py:1096-1103` checks `_build_pconn_orbit_dag` only at `q=2, m=1` (`m1 = 0`, leaving `8` of `17` orbits empty) across `7/13` rank tuples (`z_2/z_3` requires `(3,6),(3,4),(2,5),(2,4),(2,4,5),(2,3,6)` too).
   - `REPORT.md:108-112` cites uncapped `75/75 + 62/62` (`274/274`) dual `aletheia mutate` and `15/15` `BoolOp` results; only `5/5` whole-file `ast.BoolOp` `OP_SWAP` nodes exist across the two scripts (`3` in oracle + `2` in verifier), and uncapped dual `mutate` was not completed cleanly here prior to Delta-2 gating (see Section 3).

---

## 2. Non-Blocking `LOW` Notes (Fix/Document in Same Delta Pass)

- **`[LOW-1]` `s161_z123_zpoly_oracle.py:456-459` vs `README.md:41`:** $A_{4,3}$ checks `sum(comb(len(f), 2)) == 4005` + `rank-1` covers without directly verifying uniqueness/pair-partition disjointness directly per pair (`lat_a43` cover partition `rk2_bad == 0` checks upward covers cleanly).
- **`[LOW-2]` `s161_z123_zpoly_oracle.py:1012,1037`:** `int(-1296 * c)` converts `Fraction` without asserting `c * (-1296)` denominator `== 1` (`d_pg`/`d_el` are integral multiples of `1/1296`, verified cleanly).
- **`[LOW-3]` `verify_s161_z123_zpoly.py:105-106, 292-293, 429-435, 35-48`:** `read_strict_bytes` lacks `st_nlink == 1`; `default_live_lean_runner` copies via `shutil.copyfile` rather than reading pinned bytes first via `read_strict_bytes` into explicit `0o755`/`0o644` staging; `parse_known_args` lets `argparse` print raw usage text on flag-value errors (e.g., `--json=1`) rather than single-line JSON; `_FORBIDDEN_LEAN_RE` / `_PUB_THM_RE` miss `#check_failure`, `@[...]` theorem attributes, `run_cmd`/`run_meta` (defense-in-depth; SHA pinning already locks exact file contents); `README.md:34,53-62` references internal `s161`/`r5` filenames (while prose itself has `0` `@`, `0` `/home/`, `0` `PREREG`/`SOP`/`Wave` strings).

---

## 3. Independent Verification Results (Confirmed Underlying Math Is Solid)

While the deliverable fails `NEEDS-FIX` due to the Zone-B bugs and paper/report mismatches above, **every core mathematical claim and construction was independently verified**:

| Check | Result | Details |
|---|---|---|
| **Independent `651/651` `PG(3, 25)` Spread Check** | **`PASS` (`651/651`, `11.50s`)** | Every single one of `651` spreads independently checked to partition all `16,276` points of `PG(3, 25)` (`0` overlaps across `407,526` Plücker lines) |
| **Independent `PG(3, 2)` Parallelism `P(M_{2,m}, M_{2,m})` Check** | **`PASS` (`41/41 × 4`)** | Built explicit `7`-spread parallelism of `PG(3, 2)` and verified `_build_pconn_orbit_dag(2, m)` matches ALL `41` flag-f-vector tuples `(k <= 3)` with **`0` mismatches** for every `m in {1, 2, 3, 4}` (all `17` orbits active) |
| **Independent Sweeps & Controls** | **Mathematically Verified** | Confirmed `AG(4, 27)` fails for all `269/269` `m in [461, 729]`; `AG(4, 25)` spread fails for all `56/56` `m in [510, 565]`; all `12` cert witnesses exact (`z2^2 - z1*z3`, `shrinkage`); `q=23 P` min `1.146531`, mixed `P` `(25, 23)` `1.066830`, `T(G+G+U_{1,1})` `1.034964` (`m=537`), `T^6(M_{25}+M_{25})` min `11.8263` (`m=626`, `>= 11.66`); whereas `q=25, s=625` exact min is `1.029858` (vs `1.029796` in `REPORT:49`) |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | Oracle `b76e54a1...` (`×3`), Verifier `61dbff24...` (`×3`), `test_s161_z123_zpoly_r5.py` `8/8 OK ×3` (`26s`/`57s`/`27s`) |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean --check --json` | **`PASS`** | Both `RC=0` with bit-identical `61dbff24...` (`60/60` theorems audited, `0` `.lake/` residue) |
| `aletheia audit-check` (with `--scripts`) | **`PASS`** | `10` files, `2/2` R4 scripts clean, `1` Lean file, `0` leaks/symlinks/findings |
| Standard Zone-B CLI probes (`10/10`) + Live Repros | **`10/10 RC=2` + `2` Bypasses** | Symlink/symlink-dotdot/FIFO/bad-UTF-8/BOM/CRLF/no-LF/float/dup-key/mode-conflict -> `RC=2`; **`--write <symlink>/../victim.json` -> `RC=0` overwrite (`HIGH-2`)** & **`--check` `bool`-int spoof -> `RC=0` (`MED-1`)** |
| Whole-file `ast.BoolOp` (`OP_SWAP`) + `aletheia mutate` | **`5/5` + Sampled `1/1`** | `BoolOp` `OP_SWAP` `3/3 + 2/2 = 5/5` killed; `aletheia mutate verify` discovered `75` sites (`null_mutant: passed`, `1/1` sampled killed; full `274`-run uncapped sweep gated on Delta-2 fix due to ~27s/test cost) |
