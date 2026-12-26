# Wave 4W — NEW PARALLEL RESEARCH REPO: `Foundation-0/elliptic-certs` (Exact-Q/Fp Elliptic-Curve Hasse-Weil Point Counts, CM j-Invariants, Tate Kodaira-Fiber Reduction & 2-Descent Rank Certifier)

You are an autonomous frontier arithmetic-geometry & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4w-elliptic-certs` (target new public repo: `Foundation-0/elliptic-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int`) + standalone C11 (`__int128`) elliptic-curve arithmetic-geometry certification engine (sibling to `stepanov-certs` and `diophantine-certs`):

1. **Exact-$\mathbb{F}_p$ Hasse–Weil Point-Count, Frobenius Trace $a_p$, Supersingularity & Group-Structure Certifier:**
   - For canonical elliptic curves over $\mathbb{Q}$ reduced modulo primes $p \ge 5$ (`11a1`, `32a1` $y^2=x^3-x$ CM $\mathbb{Z}[i]$, `27a1` $y^2=x^3+1$ CM $\mathbb{Z}[\omega]$, `37a1` rank `1`, `389a1` smallest conductor rank `2`, `5077a1` smallest conductor rank `3`!), certify exact `#E(F_p) = p + 1 - a_p` via TWO independent zero-shared-code exact methods: direct Legendre-symbol sum $\sum_x \left(\frac{f(x)}{p}\right)$ AND exact group-order / baby-step-giant-step generator verification ($[N]P = \mathcal{O}$ + prime-divisor non-identity check!).
   - Certify exact **Hasse bound** $a_p^2 \le 4p$ (pure integer inequality!), exact **Deuring/Gauss CM splitting laws** ($p \equiv 3 \pmod 4 \implies a_p = 0$ supersingular for $y^2=x^3-x$; $p \equiv 1 \pmod 4 \implies a_p = \pm 2u$ where $p = u^2+v^2$! And $p \equiv 2 \pmod 3 \implies a_p = 0$ for $y^2=x^3+1$!), and exact **anomalous curves** ($a_p = 1 \implies \#E(\mathbb{F}_p) = p$, Smart's $p$-adic attack boundary!).
2. **Exact-$\mathbb{Z}$ Weierstrass Minimal Models, $j$-Invariants (All 13 Rational CM $j$-Invariants!) & Tate's Algorithm Kodaira Fiber Classification:**
   - Certify exact Weierstrass invariants $(b_2,b_4,b_6,b_8,c_4,c_6,\Delta,j=c_4^3/\Delta)$ in exact $\mathbb{Q}$, verifying ALL **13 Heegner/rational CM $j$-invariants** (`0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375, -884736000, -147197952000, -262537412640768000` — exact integer factorization of $j$ and $j - 1728$!).
   - Implement and certify exact **Tate's algorithm** local reduction types at bad primes (`I_0`, `I_n` multiplicative split/non-split, `II`, `III`, `IV`, `I_n^*`, `IV^*`, `III^*`, `II^*`), exact Tamagawa numbers $c_p$, and exact Ogg–Saito conductor exponent $f_p = v_p(\Delta_{\min}) + 1 - m_p$ across a verified catalogue of curves spanning EVERY Kodaira fiber type!
3. **Exact-$\mathbb{Q}$ Mordell–Weil Rank-0 / Rank-1 / Rank-2 / Rank-3 Independent Generators & Exact 2-Isogeny Descent Certifier:**
   - Certify explicit rational points on `37a1` (rank 1: `(0,0)` infinite order via Lutz–Nagell non-integrality of $[n]P$!), `389a1` (rank 2: `(-1,1)` and `(0,0)` with exact rational height-pairing / non-torsion independence!), and `5077a1` (rank 3: `(1,0), (2,0), (0,2)`!), PLUS exact **descent via 2-isogeny** on congruent-number curves $E_n: y^2 = x^3 - n^2 x$ certifying:
     - **Non-congruent obstruction** (`n = 1, 2, 3`: exact Selmer-2 rank `0` certificate proving NO rational right triangle has area `1, 2, 3`, i.e., Fermat's right-triangle theorem $x^4 - y^4 = z^2$!),
     - **Congruent witness** (`n = 5, 6, 7`: exact rational right triangles `(3/2, 20/3, 41/6)`, `(3, 4, 5)`, `(35/12, 24/5, 337/60)` mapped bijectively to infinite-order rational points on $E_n$!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/elliptic_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying Hasse–Weil point counts & CM splitting, all 13 CM $j$-invariants, Tate Kodaira reduction / Ogg–Saito conductor exponents, Lutz–Nagell infinite-order certificates on `37a1/389a1/5077a1`, and 2-isogeny congruent-number obstructions (`n=1,2,3`) & witnesses (`n=5,6,7`)!
   - `WHY_ANALYSIS.md`: peel WHY local-to-global point counting ($a_p$ over $\mathbb{F}_p$), bad-prime fiber geometry (Tate/Kodaira), and global Mordell–Weil rank (2-descent / BSD) all organize around the $L$-function $L(E,s)$ and Galois cohomology $H^1(\mathbb{Q}, E[2])$, stopping cleanly at arithmetic bedrock (Weil Riemann hypothesis for curves, Mordell–Weil finite generation, Shafarevich–Tate obstruction to the Hasse principle). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4W_ELLIPTIC_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Hasse/CM-13/Tate-Kodaira/Mordell-Weil/congruent-number results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
