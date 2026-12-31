VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:11

## Method and execution limits

**Files read in full (all 9):** `MANUSCRIPT.md`, `README.md`, `verify_eim1_smith.py`, `independent_oracle.py`, `mutate_eim1_smith.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`. The certificate rows were displayed in full but only spot-checked.

**Re-derived by hand**
- **Setup:** conjugation, the sign test and the floor formula (including `b<0`), and the action `(a,b) → (b−qd, a+mb)`.
- **Theorem 1:**
  - Contraction to `J=[−β,1]`, strictness of both edges on cycles, and the `1−β` bound when `u≥c`.
  - The digit intervals and the cuts `v=−c−j`, whose conjugates are `β−j`. For `j<m` these are at least `1+c`. For `j=m` the point is `(c,−β)`, which is outside `D_m`.
  - Forward invariance, including the tight case `m=1`, where `−c=1−β`. Bijectivity and eventual entry both hold.
- **Boundary points:**
  - `x=0` gives `(0,0)`, which is included.
  - `x=1` and `y=1` both give `(1,1)`, which is excluded.
  - `x=c` and `y=−β` both give `(c,−β)`, which is excluded and maps to 0.
  - `y=1−β` gives `x=1+c`, which is excluded.
- **Theorem 2:** the floor step is `m` or `m+1`. In both cases the lower bound of `D_m` is equivalent to `y_{j−1}>1`, so each class has exactly one crossing. The count `q²` holds for all `m,q≥1`, including `q=1` and `gcd(q,m)>1`.
- **Theorem 3:**
  - `M^n`, the determinant `−L_n` for odd `n` and `2−L_n` for even `n`, and rank two throughout.
  - Termination of the reduction, `d₁=gcd(U_n,U_{n−1}−1)` and `d₂=|det|/d₁`.
  - The lattice `Λ` and its index, the kernel `Z/h₁⊕Z/h₂`, the rational specialization, and the period-one count `gcd(q,m)`.
- **Numbers:**
  - The golden examples at `n=4` and `n=24`.
  - The receipt totals 1818, 3378, 33280, 1872, 1860 and 2220.
  - The 34 semantic mutants, 15 certificate mutants and 14 AST controls.
  - The four large-modulus probes, plus about a dozen certificate rows and histograms.

**Inspected statically only**
- **Engine independence:** there are no shared imports and no floating-point operations. The algorithms differ as follows:

| Task | Primary | Oracle |
|:--|:--|:--|
| Ordering | Discriminant squares | Root-polynomial sign |
| Domain states | Rectangle enumeration | Height-1 crossing |
| Smith factors | gcd and determinant formula | Tracked integer reduction |
| Residue kernel | Checks that fixed classes satisfy both congruences | Brute-force enumeration |

- **Mutants:**
  - I checked that the edit anchors I traced occur exactly once, and traced a plausible `MathRejection` path for most mutants.
  - `verify()` never reads the certificate, so semantic kills are distinct from digest mismatches.
  - All six crash controls, including `OSError`, are injected inside `verify()`.
- **Guards:** the runner has a binary manifest comparison (so CRLF is rejected) and a component-wise `lstat` check before `.resolve()`. It also has the `TMPDIR` guard and rejects unlisted files, directories and dangling symlinks.

**Not executed (no shell):** I ran no Python and recomputed no SHA-256 digest. The replay, the 34/34 kill counts, `stdout_sha256`, identical output across modes, and runtime are therefore receipt claims that I did not confirm.

## P0

None.

## P1

None. I found no gap in the proofs and no error in the exact arithmetic. The tautological checks listed under P2 are backed by substantive checks elsewhere.

## P2

1. **Attribution is incomplete** (`MANUSCRIPT.md:162`).
   - *19:30 comes home after 24 years* and `PeriodLaw.lean` are cited with no author, URL or version, and neither is in the bundle. The formalization claim cannot be checked. No proof here depends on it.
   - Theorem 1 falls within known work on purely periodic β-expansions, but no prior work is cited. From memory, the relevant papers are Schmidt 1980, Hama–Imahashi 1997, and Ito–Rao on Pisot unit bases. Confirm these references, add them, and say what is new.

2. **An unexplained tracking-style prefix is public.** `eim1` appears in two filenames and in `README.md:20,22`, `verify_bundle.py:15,159,203`, `mutate_eim1_smith.py:180`, the receipt and the manifest. Nothing explains it. Rename the files, then reseal.

3. **There is no Python version or platform check.**
   - `README.md:9` requires Python 3.10 or newer, but no file tests `sys.version_info` or the platform.
   - `root_path` also rejects any symlinked ancestor directory, which refuses legitimate checkouts under a symlinked home or temp path. The README does not mention this.

4. **The symlink guard covers only `verify_bundle.py`.**
   - The other three scripts call `Path(__file__).resolve()` with no check (`verify_eim1_smith.py:285`, `independent_oracle.py:358`, `mutate_eim1_smith.py:238`).
   - `verify_eim1_smith.py --write` run through a symlink overwrites the target directory's certificate, with no inventory check. Add the guard, or restrict writing to the runner.

5. **Some primary checks cannot fail.**
   - At `verify_eim1_smith.py:262-263`, `count<=q*q` and `count % gcd(q,first)==0` always hold for a product of two gcds with `q`.
   - Line 229 follows from line 228.
   - Line 252 follows from the earlier cardinality check.
   - Remove these or replace them with a real kernel count.

6. **Large-modulus probes test the formula against itself.** At `q=180,240,720,1440`, both engines evaluate the two-factor product, and neither enumerates the kernel or orbits. The manuscript does say these use "group counts". A brute-force kernel at `q=1440` needs only about 2 million pairs and would give direct evidence.

7. **Some receipt fields do not carry evidence.**
   - `crash_as_kill` can never be reported as nonzero, because `mutate_eim1_smith.py:211-212` raises immediately after any increment. The test at `verify_bundle.py:162` is therefore unreachable for that field. The raise itself does enforce the property.
   - `"PYCACHE": 0` is a hard-coded literal (`verify_bundle.py:170`), although the inventory check does exclude `__pycache__`.
   - The check that killed each mutant is discarded. Seal those labels so a reader can see that each kill came from the relevant check.

8. **Crashes and rejections share an exit code.** Both engines return 1 for a mathematical or certificate rejection. An uncaught exception, such as a missing certificate, also exits with 1. Use distinct codes so callers can apply the same separation the mutation runner does.

9. **The nested timeout is tight.** `verify_bundle.py:138` gives 90 seconds to each child process. The outer `--replay` process gets the same 90 seconds, although it runs all three scripts in sequence. A slow machine could fail without any defect. Scale the outer limit.

10. **The exactness scan can be bypassed.** `exact_ast` accepts `(1).__truediv__(2)`, `eval(...)`, and `getattr`-based access to `float`. The current sources use none of these for arithmetic, so the result stands. Block these forms or describe the scan as a lint.

11. **Manuscript polish.**
    - **Replay scope:** line 176 says both programs test "additional starts outside the periodic domain" but omits that this runs only for `q≤4` (`verify_eim1_smith.py:210`, `independent_oracle.py:303`).
    - **Symbol reuse:**
      - `z` is a field element at line 83 and a column vector at line 137.
      - `v` is the nearest point in `J` at line 47 and an image conjugate at line 63.
      - `u` is twice a rational part at line 13 and an image coordinate at line 59.
      - `d` is a digit, a divisor of `n` at line 156, and the base symbol of `d₁,d₂`.
    - **Theorem statements:** Theorems 2 and 3 have headings but no displayed statement with hypotheses (`m,n,q≥1`) before their proofs begin.
