# Independent Clean-Room Review — `Foundation-0/rigid-realizations#21`

- **Target:** `Foundation-0/rigid-realizations#21` (*"Certified result for the 11-vertex graph (2,288 of 2,288 real), a 12-vertex result, and a standard-library re-check of L880"*)
- **Reviewed Commit:** `4d5089fa92535d3f58a8a67d1a30817f9c257c19` (base `298926c5e7a03683bb83165931ac38a94260166f`, non-draft, `MERGEABLE`, `32` files, `12` `.py`, `0` `.github/workflows/` changes)
- **Recommended GitHub Action:** **`APPROVE`** (zero soundness defects in the certificates or exact checkers; all `5,488` certified boxes across `L880`, `L2288`, and `L12` independently proved from scratch in pure Python stdlib exact integer arithmetic with zero shared code; minor non-blocking polish items noted below for follow-up / journal submission `#22`).

---

## Ready-to-Post GitHub Review Body

### Summary & Verdict (`APPROVE`)

Independent clean-room review of commit `4d5089fa92535d3f58a8a67d1a30817f9c257c19` (`32` files, `0` workflow changes, `0` bare `assert` statements in all `12` PR-added Python files). All three certificates in this PR (`L880`, `L2288`, and `L12` — **`5,488` boxes total**) pass both the repository's exact checkers and a **completely independent, zero-shared-code pure-Python-stdlib exact-integer Krawczyk verifier** (zero `numpy`, zero `python-flint`, zero code shared with the repository).

No soundness defects were found. Below are the exact verification receipts, transparent environment boundaries, answers to the PR's *"For the owners"* notes, and a small set of non-blocking polish items worth tidying before journal submission (`#22`).

---

### 1. Independent Verification Receipts

#### A. Zero-Shared-Code Pure-Stdlib Exact-Integer Krawczyk Proof (All `5,488` Boxes)

Written from scratch using only Python `3.14.8` standard library (`json`, `math`, `fractions.Fraction` for parsing exact inputs, pure scaled `int` arithmetic with zero `gcd`/float calls inside the proof inequalities, and an untrusted pure-Python Gauss–Jordan float inverse solely as a preconditioner guess $Y$):

| Certificate (SHA-256 prefix) | Graph & Exhaustive Laman Check | Boxes Proved (Real Count) | Worst $\kappa_i < 1$ | Worst $\rho_i / r < 1$ | Min Pairwise $L_\infty$ Sep vs $2r$ | Wall Time |
|---|---|---|---|---|---|---|
| `l880_certificate.json` (`583fec35...`) | `10v/17e`, all $2^{10}-1$ subsets pass; `MSB=4778440734593` (reversal-iso to GKT LSB `4778440734593`); `2` rigid proper subgraphs | **`440/440`** (`880` w/ reflection) | `2.493e-04` | `1.279e-04` | `8.4374e-02 > 2.980e-08` | `1.10s` |
| `l2288_certificate.json` (`0d485d11...`) | `11v/19e`, all $2^{11}-1 = 2,047$ subsets pass; `MSB=18120782205838348` (reversal-iso to GKT LSB `18120782205838348`); `2` triangles `{3,9,10}` & `{6,8,11}`; exact pinned `v10=(126611/250000, 217757/250000)` | **`1,144/1,144`** (`2,288` w/ reflection) | `3.683e-06` | `1.843e-06` | `5.7305e-03 > 2.910e-11` (`653,796` pairs) | `7.25s` |
| `l12_certificate.json` (`b9a51880...`) | `12v/21e`, all $2^{12}-1 = 4,095$ subsets pass; `LSB=1514126886600097825` (`MSB=38911368239860318208`); **`0` triangles & `0` rigid proper subgraphs of size $\ge 3$** (independently confirms `l12-3904-real/PROOF.md:20`) | **`3,904/3,904`** (`3,904`, edge-pinned, mirrors are distinct boxes) | `1.588e-01` | `7.938e-02` | `1.1400e-04 > 2.910e-11` (`7,618,656` pairs) | `131.16s` |

Every number matches the committed `.out` files to all reported significant digits, and pairwise disjointness was checked via exact cross-multiplication (`sep * 2^k_r > 2 * 2^m_c`).

#### B. Exact Pure-Integer Growth-Rate Checks

Verified strictly in arbitrary-precision integers (zero floating-point trust):
- $1144^{1/8} \in (2.411588, 2.411589)$ (rounds to `2.4116`)
- $440^{1/7} \in (2.385811, 2.385812)$ (rounds to `2.3858`)
- $430^{1/7} \in (2.377988, 2.377989)$ (rounds to `2.3780`)
- $6180^{1/10} \in (2.393860, 2.393861)$ (rounds to `2.394`)
- $3904^{1/10} \in (2.286393, 2.286394)$ (rounds to `2.286`)
- Strict integer inequalities: $1144^7 > 440^8$ (`L2288` strictly beats `L880`) and $6180^4 < 1144^5$ (`L12` cannot beat `L2288` under bar-gluing even if all `6,180` realizations were real).

#### C. Repository Checkers, Unit Tests, Complex Counts & Manifests

- **Checksums:** Both `sha256sum -c SHA256SUMS` (root) and `(cd rigid_realizations_l880_pr_bundle && sha256sum -c SHA256SUMS)` **`PASS`**.
- **3-mode isolated `-I` replays (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_l2288_independent.py` (`66286056...`) on `l2288_certificate.json 18120782205838348 2288`: `rc=0` in all 3 modes; normalized stdout SHA-256 `35981cb6aa297e38...` bit-identical across all 3 modes and verbatim-consistent with `outputs/verify_l2288_independent.out`.
  - `verify_l2288_exact.py` (`c23a5247...`) on `l2288_certificate.json`: `rc=0` in all 3 modes; normalized stdout SHA-256 `6bfb685d183b7cd4...` bit-identical across all 3 modes.
  - `verify_l880_blind_recheck.py` (`601cf04b...`) on `l880_certificate.json`: `rc=0` in all 3 modes; normalized stdout SHA-256 `1fdfcab55ca37831...` bit-identical across all 3 modes.
- **Unit tests (`rigid_realizations_l880_pr_bundle/tests`):** `18/18` **`OK`** under both `python3 -I -B` and `python3 -I -O -B` (`test_l2288.py` 4/4, `test_l880_blind_recheck.py` 3/3, `test_verifiers.py` 11/11).
- **Exact Laman count recursion (`laman_count.py`, `94a24d36...`, `-I -O -B`):** Independently re-executed on `4778440734593` (`10v`, `is_laman=True`, **`880`**) and `18120782205838348` (`11v`, `is_laman=True`, **`2288`**).
- **Static & Hygiene Audit:** `0` bare `assert`s across all `12` PR-added `.py` files (`verify_capco_laman.py:349-351,359` bare asserts are pre-existing on `main`, accurately flagged by the PR author); `0` syntax/JSON/CRLF/`__pycache__`/secret findings across the repository.
- **Corroborated L880 code gaps (`notes/2026-11-15-l2288-and-12-vertex-results.md:35-38`):** Confirmed verbatim that `scripts/discovery/lp_push_880.py:6` loads uncommitted `fast_climb_best.npz` and `lp_push_880.py:130` sets `rhs = 0.25 * D0` vs `0.30` in the diagnostics note.
- **Environment Disclosure (not executed live):** `python-flint` and compiled `lnumber` are not installed in this review environment, so `verify_l2288_arb.py`, `verify_l12_arb.py`, and `laman_crosscheck_lnumber.py` were audited statically rather than executed live. Static audit confirms that in both `verify_l2288_arb.py:68-77` and `verify_l12_arb.py:77-85`, checking `abs(-YF + sum((I - Y*JX)*rad)).upper() < r` with symmetric `rad = arb(0, r)` rigorously implies $\|I - Y J(X)\|_\infty < 1$ as well as interior inclusion $K(X) \subset \operatorname{int}(X)$.

---

### 2. Non-Blocking Polish Suggestions (Follow-Up / Journal Submission `#22`)

1. **Lower-bound rounding precision for journal text (`PROOF.md:40,46`, `README.md:22`):**
   Because $1144^{1/8} = 2.411588\ldots$ rounds *up* to `2.4116`, writing `1144^(1/8) = 2.4116` is fine as a 4-decimal approximation (`≈ 2.4116`), but when stating a *strict lower bound* in a paper (`#22`), truncating downward (`> 2.41158` or `1144^(1/8) ≈ 2.4116`) avoids claiming `>= 2.4116`, which is false by $\approx 1.1 \times 10^{-5}$. (Similarly $430^{1/7} = 2.377988\ldots$.)
2. **Unclosed `json.load(open(...))` triggers `ResourceWarning` under `-W error`:**
   `verify_l2288_independent.py:25`, `verify_l2288_exact.py:39`, `verify_l2288_arb.py:17`, `verify_l880_blind_recheck.py:22`, `verify_edge_frame_independent.py:27`, `verify_l12_exact.py:31`, and `verify_l12_arb.py:23` all open the certificate without a context manager, emitting an ignored `ResourceWarning: unclosed file` traceback on GC under `python3 -I -B -W error`. Wrapping with `with open(..., encoding="utf-8") as fh: d = json.load(fh)` cleans all seven.
3. **Floor-division guard in `two_r` disjointness check:**
   `verify_l2288_exact.py:129-131` and `verify_l12_exact.py:98-100` guard `2 * SC % 2 ** k_r == 0` before floor-dividing `two_r = 2 * SC // 2 ** k_r`, whereas `verify_l2288_independent.py:98`, `verify_l880_blind_recheck.py:97`, `verify_edge_frame_independent.py:100`, `verify_l2288_arb.py:80`, and `verify_l12_arb.py:88` omit the guard. While exact for all three committed certificates (`center_scale_exp2 > box_radius_exp2`), comparing via exact cross-multiplication `sep * (1 << r_exp) <= 2 * cs` is exact for arbitrary exponents without ever truncating.
4. **Minor script hygiene:**
   - `verify_edge_frame_independent.py:7-8` still reads *"the 19 rational squared edge lengths, the pinned triangle and the 1,144 box centres"* (and `L54` error `"pinned set is not the triangle"`), carried over from `verify_l2288_independent.py`.
   - `verify_l2288_exact.py:128,132` construct unused `Ci` and `A_` NumPy arrays right before the pure-Python `C_` sweep.
   - `verify_l2288_arb.py:30` does not explicitly assert `s[i] > 0` (unlike `verify_l12_arb.py:46` and `verify_l2288_exact.py:74`), and `verify_l880_blind_recheck.py:24` does not explicitly check `lam[i] > 0` on non-triangle edges (all lengths in both committed certificates are strictly positive).
5. **MSB vs LSB integer-code convention note:**
   Under vertex reversal $v \mapsto n - v$ ($1 \dots n \leftrightarrow n-1 \dots 0$), MSB-first row-major encoding (`combinations(1..n, 2)`) equals LSB-first col-major GKT encoding (`bit i(i-1)/2 + j`) identically. That explains why `l2288_certificate.json` has `MSB == 18120782205838348` (`LSB == 5964650434658305`, reversal-isomorphic to GKT `18120782205838348`), whereas `l12_certificate.json` has `LSB == 1514126886600097825` (`MSB == 38911368239860318208`). Adding one sentence documenting this bijection in `PROOF.md` will help external reviewers verifying the graph codes directly.
