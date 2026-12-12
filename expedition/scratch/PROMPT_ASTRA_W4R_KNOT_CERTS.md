# Wave 4R — NEW PARALLEL RESEARCH REPO: `Foundation-0/knot-certs` (Exact-Z[q,q^-1] & C11 `__int128` Alexander-Conway, Kauffman-Jones Laurent, Fox p-Coloring & Mutant-Knot Separation Certifier)

You are an autonomous frontier low-dimensional-topology, algebraic-invariants & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4r-knot-certs` (target new public repo: `Foundation-0/knot-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-integer & Laurent-polynomial ($\mathbb{Z}[A, A^{-1}]$ / $\mathbb{Z}[t, t^{-1}]$) + standalone C11 (`__int128`) knot & link invariant certification engine:

1. **Exact Planar-Diagram (PD) & Braid-Word Topological Validity + Reidemeister-Invariance Certifier:**
   - Parse exact PD codes and Artin braid words $\sigma_{i}^{\pm 1}$, certify exact Gauss-code / 4-valent planar-graph Euler-characteristic validity ($V - E + F = 2$, exact link-component count via strand permutation cycles), AND certify exact Reidemeister I, II, III invariance on explicit nontrivial unknot diagrams (including Goeritz / Culprit / Ochiai hard unknot diagrams that require increasing crossing number before simplifying!).
2. **Exact-$\mathbb{Z}[A, A^{-1}]$ Kauffman Bracket, Writhe-Normalized Jones Polynomial $V_L(t)$ & Kauffman–Murasugi–Thistlethwaite Crossing-Number Sharpness:**
   - Compute and certify exact Laurent polynomials $V_L(t)$ (via independent state-sum AND skein-relation recurrence cross-check!) across ALL prime knots up to `8` crossings (including $0_1, 3_1, 4_1, 5_1, 5_2, 6_1, 6_2, 6_3, 7_1..7_7, 8_{19}, 8_{20}, 8_{21}$ non-alternating!) plus classic links (Hopf, Whitehead, Borromean rings — proving Borromean linking numbers are all `0` yet Jones polynomial strictly separates Borromean from the 3-component unlink!).
   - Certify **chirality** ($V_K(t) \ne V_K(t^{-1})$ for trefoil $3_1$, $5_1$, $8_{17}$ vs amphichiral symmetry $V_K(t) = V_K(t^{-1})$ for figure-eight $4_1$ and $6_3$!) AND the exact **Kauffman–Murasugi–Thistlethwaite theorem**: for reduced alternating diagrams, $\operatorname{span}(V_K) = c(K)$, whereas non-alternating $8_{19}$ (`(3,4)` torus knot) has strict gap $\operatorname{span}(V_{8_{19}}) = 5 < 8$!
3. **Exact-$\mathbb{Z}$ Seifert Matrix, Alexander Polynomial $\Delta_K(t)$, Determinant $\det(K)$, Signature $\sigma(K)$ & Fox $p$-Colorability Smith Normal Form:**
   - Certify exact Wirtinger / Fox coloring matrix Smith Normal Form (proving exact determinant $\det(K) = |\Delta_K(-1)|$, tricolorability $3 \mid \det(K)$, and exact $p$-coloring dimension over $\mathbb{F}_p$ via explicit integer unimodular $U M V = S$ certificates!).
   - **Constructive Invariant-Blindness & Separation Witnesses:**
     - Certify explicit **same-Jones / distinct-knot** and **Conway vs Kinoshita–Terasaka (`11n34` vs `11n42`) mutant pair** (or exact `8_8` / `10_129` same-Alexander-and-Jones / distinct-chirality or distinct-Seifert-genus witnesses — verify every PD code & invariant from scratch with zero hand-waving!): show exact integer proofs of BOTH where Alexander/Jones collide AND what finer invariant (Seifert genus / Alexander module / HOMFLY-PT skein check / signature) separates them!
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/knot_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently certifying EVERY PD/Gauss Euler validity, Kauffman-Jones Laurent polynomial, Murasugi span lower bound, chirality check, Fox $p$-coloring unimodular Smith Normal Form, Borromean pairwise-unlink separation, and invariant-collision witness!
   - `WHY_ANALYSIS.md`: peel WHY planar projection introduces Reidemeister redundancy, WHY the Kauffman bracket's $A^2 + A^{-2}$ loop value is forced uniquely by R2+R3 invariance (Temperley–Lieb algebra!), and WHY polynomial/skein invariants remain fundamentally incomplete (Conway mutation preserves Temperley–Lieb skein relations on 2-tangles!), stopping cleanly at algebraic-topological bedrock (Artin braid group / Hecke–Temperley–Lieb trace, Wirtinger presentation of $\pi_1(S^3 \setminus K)$, Thurston–Bennequin / Gromov simplicial volume). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan` (crossing-sign flips, broken writhe normalization, wrong loop value, corrupted Fox unimodular factor, bad PD strand orientation, wrong chirality/span claim).
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4R_KNOT_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified knot/link/Borromean/mutant/chirality results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
