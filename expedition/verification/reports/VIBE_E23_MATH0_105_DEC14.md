# Blinded Adversarial RO Audit Report — `Foundation-0/math0#105` (`VIBE-E23`)

- **Target PR:** [`Foundation-0/math0#105`](https://github.com/Foundation-0/math0/pull/105) (`feat/erh-tensor-ruzsa-braid`, add-only `13` files in `.github/workflows/erh-tensor-ci.yml` + `dec12_engines/erh_tensor/`)
- **Audited PR Commit:** `224a2d1ef7970edbc2b2ef3940ebe685a90fbe27` (`state=OPEN`, `13` added files, `0` deletions, `6,504` additions, `285,021 B`; `PR_105.diff` `6,582` lines / `294,401 B`, strictly add-only; all `13/13` git blob SHA-1s cryptographically verified against GitHub API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell calls, 100% blinded prompt `8,111 B` verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `63.8s`, `steps=7`, `476,804` input / `358,912` cached / `5,553` output tokens, `19` `file_system.read_file` calls reading all `14/14` primary snapshot files completely)
- **Snapshot Lifecycle:** Exported exact `224a2d1ef7970edbc2b2ef3940ebe685a90fbe27` PR tree (`13/13`) + `PR_105_BODY.md` + `PR_105.diff` (`15` files total) into `$HOME/.cache/aletheia-snaps/math0_105_audit/` (`chmod -R a-w`); deleted (`chmod -R u+w`, `rm -rf`, `rmdir` parent) and verified both snapshot and parent directory absent post-verdict.
- **Live GitHub CI (`gh pr checks 105 --repo Foundation-0/math0`):** **45/45 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Placed-Tensor ERH & Cheb...` (`3m49s`), `Lean verification/Build ...` (`49m57s`), `CodeQL/Analyze (actions, python)` + `CodeQL`, and all sibling repo verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS`** (**`0` blockers**, `0` majors, `0` minors, `3` info).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS`** (`0` blockers, `0` majors, `0` minors, `2` info; all `14/14` primary files read completely via `19` `file_system.read_file` calls, `0` shell calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, Zero Leaks)

Executed on an isolated writable copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `<200 MiB` RAM; local `lake build` skipped because host `MemAvailable = 1.22–1.26 GiB < 2 GiB`, while live CI `Placed-Tensor ERH & Cheb...` ran fresh SHA-256-verified Lean `4.36.0` `lake build` + `leanchecker --fresh ErhTensor` + `VerifyAxioms.lean` diff GREEN in `3m49s`):

- **Canonical Certificate Digest (`certificate.json`):** `19,175 B`, `SHA-256 = d73a55e3d044ea52535b00128aa15ef3df65a654e741877c45d2d60ad4e62c6f`. (Note: PR `#105` has no `STUDY.md` or `SHA256SUMS` file; prose documentation lives in `README.md` + `PR_105_BODY.md`, and canonical output integrity is pinned via `certificate.json` SHA-256 and CI `cmp -s`.)
- **3-Mode Isolated R4 Python Parity (`erh_tensor_verify.py` & `test_erh_tensor.py`):**
  - `python3 -I -B erh_tensor_verify.py --json` (`5.47s`), `-I -O -B` (`6.02s`), and `-I -B -W error` (`5.22s`) all produced `19,175 B` byte-identical to `certificate.json` (`d73a55e3...`) with `0 B` stderr.
  - `erh_tensor_verify.py --check --c-bin <o3_bin>` produced byte-identical stdout (`ERH_TENSOR_VERIFY_PASS=1 SHA256=d73a55e3d044ea52535b00128aa15ef3df65a654e741877c45d2d60ad4e62c6f`, `97 B`, `0 B` stderr) across all 3 isolated modes.
  - `test_erh_tensor.py` (`9/9` unit/parity/hygiene/mutation tests, including `56/56` single-site source mutants killed) passed with `rc=0` across `-I -B` (`43.33s`), `-I -O -B` (`31.94s`), and `-I -B -W error` (`32.89s`).
- **Strict ISO C11 Builds (`src/erh_tensor_cert.c`, `1,566` lines):**
  - `gcc -std=c11 -Wall -Wextra -Werror -pedantic -O3`: `0` warnings, `--json` byte-identical to `certificate.json` (`19,175 B`, `d73a55e3...`, `0 B` stderr), `--check` -> `ERH_TENSOR_C11_CHECK_PASS=1 PI_1E6=78498 CROSS_FIBER_4AP=0`, `--bench` -> `ERH_TENSOR_C11_BENCH_PASS=1 ELAPSED_MS=94 PI_1E6=78498` (matches README `~95 ms`).
  - `gcc -std=c11 -Wall -Wextra -Werror -pedantic -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer`: `0` sanitizer errors, `--json` byte-identical to `certificate.json` (`0 B` stderr).
  - Overflow headroom verified analytically: largest short-interval window (`x=800,000`, `h=100,000`, `pi_all=7,323`) bounds `10000 * 3 * w_all <= 3.295e18 < 1.844e19 = 2^64 - 1` (`>5.5x` headroom); `u2_4_den = 34643^4 = 1.440e18 < 2^63`; portable `u128_mul64` handles every product exceeding 64 bits.
- **Static AST, Lean 4.36.0 & Hygiene Verification (`13/13` PR files + `PR_105_BODY.md`):**
  - Python AST (`erh_tensor_verify.py` `1,300`L, `test_erh_tensor.py` `431`L): `0` `ast.Assert`, `0` float literals, `0` `ast.Div` (`/`), `0` `ast.Pow` (`**`).
  - C11 (`src/erh_tensor_cert.c`): `0` `__int128`, `0` `float`, `0` `double`, `0` `math.h`, `0` `assert(`.
  - Lean (`ErhTensor.lean` `2,009`L): `import Init` only (L1), `lake-manifest.json` `"packages": []` (zero Mathlib), `lakefile.toml` `moreLeanArgs = ["-DwarningAsError=true"]`, `lean-toolchain` `leanprover/lean4:v4.36.0`; `0` `sorry`/`admit`/`axiom`/`native_decide`/`macro`/`notation`/`elab`/`unsafe`/`implemented_by`/`extern`/`partial`.
  - Exact Lean theorem tally: **`78` public** (`12` placed-tensor split `pub[1..12]` + `26` `(min,+)` infimal convolution `pub[13..38]` + `25` Foote–Murty / $\Delta$ / mirror gain / slope separation `pub[39..63]` + `15` Ruzsa algebraic core `pub[64..78]`) + **`123` private** = **`201` total** declarations. `VerifyAxioms.lean` (`78` `#print axioms ErhTensor.*`) and `axiom_audit.log` (`78` lines ending `does not depend on any axioms`) match all `78` public theorems **1-to-1 in exact declaration order**.
  - Hygiene & leak scan: `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `VIBE-E*`, `#45xx`, `#7xxx`), `0` host paths (`/home/`, `/Users/`, username), `0` secrets/tokens, `0` `WC_PRIV`/`HOLD_PRIVATE_TOS`, `0` AI-vendor/CLI/swarm leaks (only the attributed scholarly prior-art citation to `openai/math` Dec 11–12, 2026 in `README.md:11` and `PR_105_BODY.md:11`), `0` `TODO`/`FIXME`/`TBD`, `WEIGHTS=0`.

---

## 3. Findings & Info Notes (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **F1** | **info** | Blinded + Mech | `erh_tensor_verify.py:667,671,693,760`, `README.md:29` | **Builtin `pow(...)` alongside "zero `**`" claim:** `erh_tensor_verify.py` uses exact-integer 2-arg `pow(xs[i], deg)` / `pow(a0, 3)` (L667, L671, L693) and 3-arg modular `pow(2, (p - 1) // 3, p)` (L760). Because all exponents are non-negative `int`, Python `pow` stays strictly exact `int` (zero float promotion), and the AST gate (`test_erh_tensor.py:250`) checks `ast.Pow` (`**`). Literally accurate with zero soundness impact; no fix required. |
| **F2** | **info** | Mech (+ Blinded) | `test_erh_tensor.py:301-427` | **Mutant kill distribution (`42` fail-closed exception + `14` oracle/baseline diff = `56/56`):** All `56` targets match uniquely (`count == 1`) and perturb genuine mathematical/verification logic (`0` cosmetic). `42/56` raise fail-closed `RuntimeError`/`ValueError` inside the verifier's own invariant checks; `14/56` are caught by oracle/canonical-dict comparison (`11` Chebotarev/sieve/cubic-norm helper-equivalence checks in `run_cheb_helpers`, plus `al07_delta_coeff`, `al10_mirror_t2`, and `u203_u24_sub` via exact dict mismatch against `certificate.json` because those 3 perturbations remain within internal inequality floors while corrupting the emitted exact value). Sound; optional future hardening could add an internal exact check for `u24_num == n_tot * energy - sz**4`. |
| **F3** | **info** | Mech (+ Blinded) | `ErhTensor.lean:1-7` | **Lean theorem sub-count & top-level `Nat.factorial`:** Independently verified exact count `78` public + `123` private = `201` declarations (blinded reviewer confirmed the `78` public 1-to-1 match without re-tallying private lemmas). `def Nat.factorial` is declared at L3–L5 above `namespace ErhTensor` (L7) under Pure-`Init` (`import Init` at L1); clean and compiles with `-DwarningAsError=true` and `leanchecker --fresh ErhTensor`. |

*Cross-check note on blinded reviewer prose (non-defects in PR `#105`):* Independent inspection corrected three minor citation slips in the blinded reviewer's text — (i) `ErhTensor.lean` L1 explicitly writes `import Init`, (ii) `.github/workflows/erh-tensor-ci.yml` SHA-pins **3** actions (`checkout`, `setup-python`, `cache`), not 4, and (iii) unbiased mod-3 rejection (`z != UINT64_MAX`) holds because `UINT64_MAX = 2^64 - 1 ≡ 0 (mod 3)` (accurately documented at `erh_tensor_verify.py:948`), not `2^64 mod 3 = 0`. None of these affect PR `#105`, whose code and comments are exact.

---

## 4. Mathematical, Oracle Parity & Attribution Audit Summary

### A. Pure-`Init` Lean 4.36.0 Mathematical Non-Vacuity (`78` Public Theorems, `AXIOMS = []`)
- **Placed-tensor split & mean width (`12` theorems, `L552–L697`):** `lem_a_split_pointwise` (`L617`) proves the exact identity $\max(u,a)+\max(u,b)-u-\max(u,\max(a,b))=\max(\min(a,b)-u,0)$; `lem_a_split_identity` (`L639`) and `mean_width_submodular` (`L658`) lift to weighted sums; `mean_width_trans_inv` (`L684`) uses both balanced-measure hypotheses; `collinear_support_1d_collapse` (`L697`) proves exact 1D flatness collapse.
- **`(min, +)` infimal-convolution monoid (`26` theorems, `L732–L1110`):** Tropical semiring laws on `Option Int` (`tAdd`, `tMin`), full prefix-grid (`infConv_*`) and cyclic-grid $\mathbb{Z}/(m+1)\mathbb{Z}$ (`infConvCyc_*`) monoid, monotonicity, distributivity, and subadditivity theorems.
- **Foote–Murty bounds, $\Delta > 27/1000$, mirror gain & slope separation (`25` theorems, `L1157–L1643`):** `weighted_bound_sum` (`L1157`) and `foote_murty_abstract_bound` (`L1168`) formalize cyclic-subgroup weighted averaging; explicit universal integer certifications for $C_3, S_3, D_4, A_4, S_4$ include signed negative-coordinate witnesses and $S_4$ vanishing (`L1284`). Universal `OrderedCommRing` (`delta_ordered_ring_lower_bound` `L1438`, `delta_sandwich_universal` `L1479`) and cleared-square proofs certify $\frac{27128}{10^6} < \Delta < \frac{27129}{10^6}$ and mirror-gain bounds (`L1620`) for $q < p$ and $T \in \{2,5,10\}$.
- **Clean-room Ruzsa algebraic core (`15` theorems, `L1653–L1996`):** `ruzsa_product_defect_pos` (`L1658`, non-vacuous under $a<c<b, Q>0$), universal $k=4,5$ Lagrange annihilators with Vandermonde leading terms, $m$-fold forward differences, homogeneous cubic-norm $\Delta_h^3 P(v) = 6P(h)$ (`L1928`), base-13 digit isolation (`L1966`), and discrete list Cauchy–Schwarz (`L1996`).

### B. Digit-by-Digit Parity (`README.md` vs `PR_105_BODY.md` vs `certificate.json`)

| Domain / Metric | `README.md` / `PR_105_BODY.md` | `certificate.json` & Independent Check | Status |
| :--- | :--- | :--- | :---: |
| Canonical digest & prime sieve | `d73a55e3...`, $x \le 10^6$, $\pi(10^6)=78{,}498$, `22,582` window primes | Exact SHA-256 (`19,175 B`), `pi_limit=78498`, $\sum_{w=1}^7 \pi_{\text{all}}=22{,}582$ | **MATCH** |
| Placed-tensor split & monoid | `20` dirs $r=65$, gaps `1230/0/3221/417`, `0` residuals, `20/20` collinear, `136`/`144` subadd pairs | Identical across all fields, `0` failures | **MATCH** |
| Foote–Murty `[-3,3]^r` sweep | `C3(64/0)`, `S3(92/28)`, `D4(2308/1284)`, `A4(668/412)`, `S4(3844/2820)`, ratio `1/1`, `0` violations | Exact match on all 5 groups | **MATCH** |
| Chebotarev inert-prime braid | Max bps `K7(605/745)`, `K9(536/408)`, `K13(648/592)`, `S3(1867/2014)`; nulls `C3(1426/1496, 350..3100)`, `S3(2917/3253, 1100..7000)`; biased `min=11708, mean=12381`; `0` $\mathbb{F}_p$ mismatches $p \le 500$ | Exact match on all fields, windows, nulls, and biased null | **MATCH** |
| Cubic norm & base-13 exhaustive | Split zeros `469, 817, 61, 2791` vs inert `1`; `S3` $p=7$ `2,058` pairs `0` fail; `K7` $p=5$ `2,000,000` tuples, `zero_diff_total=1200`, `outside_one_cell=0` | Exact match | **MATCH** |
| `K7_p5_q101` ($|G|=12{,}625$, $|A|=501$) | `ap3=13892` (null `9930`), `ap4=0` (`cross_fiber=0`) vs null `390` ($E=390.70$) | Exact (`E[ap4]=390.70`, `u2_c/u2_n=6.906x`, `comb_bits=3035`) | **MATCH** |
| `K7_p5_q199` ($|G|=24{,}875$, $|A|=1{,}187$) | `ap3=72924` (null `66986`), `ap4=190` (`cross_fiber=0`) vs null `3186` ($E=3192.76$, `16.8x`); $U^2$ shrinks | Exact (`E[ap4]=3192.76`, `3186/190=16.77x`, `u2_c/u2_n=7.235x`, `1.201e-6 < 1.548e-6`, `comb_bits=6875`) | **MATCH** |
| `S3_p7_q101` ($|G|=34{,}643$, $|A|=1{,}373$) | `ap3=56548` (null `74422`), `ap4=228` (`cross_fiber=0`) vs null `3124` ($E=2948.59$, `13.7x`); `6.9x`–`8.2x` $U^2$ caveat disclosed | Exact (`E[ap4]=2948.59`, `3124/228=13.70x`, `u2_c/u2_n=8.174x`, `comb_bits=8329`) | **MATCH** |

### C. Scope/Attribution Honesty & Workflow Hygiene
- **Attribution & Scope:** Explicitly credits `openai/math` (Dec 11–12, 2026, Family 384, `0a7d702ba75d`) and `1337isnot1337/solved-conjectures` (`ruzsa-uniform-progressions`, `c548654fbeef`, noting the $K_7$ minimal polynomial specialisation vs upstream $T^3+T+1$). Clearly bounds scope: zero claim of ERH, asymptotic Chebotarev bounds, or asymptotic $U^2$/$U^3$ pseudorandomness (explicitly flagging the `6.9x–8.2x` finite $U^2$ gap and the $U^2$-vs-$U^3$ distinction).
- **Workflow Security (`.github/workflows/erh-tensor-ci.yml`):** Least-privilege `permissions: contents: read`, `persist-credentials: false`, all `3/3` actions commit-SHA-pinned (`checkout`, `setup-python`, `cache`), full Lean `4.36.0` archive SHA-256 verified (`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`) prior to fresh extraction, comprehensive static/hygiene/Lean/C11-sanitizer/3x-Python/clean-tree checks.
