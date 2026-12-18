ALETHEIA-SCOPE: pure-math

# Peer Portal Excavation, Turn-0 Interposition & Lean 4 Backbone Formalization: "DAZE" (Viktor Arvidsson, 25 Nov 2026)

## Source Material (Two Images Provided by Peer)
- `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/abs.jpg`: Page 1 (Title, Abstract, TOC lines 1–3) of *"DIGITAL ARITHMETIC ZERO ENCODING: A SOURCE-TO-STATE PROOF OF THE RIEMANN HYPOTHESIS"* by Viktor Arvidsson (Date: 25 November 2026).
- `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-17/bore.jpg`: 1-page plain-language summary (*"Why Every Prime Number Acts Like a Mirror Locking Zeros onto One Line"*).
- Note: Full manuscript (pages 2+) was NOT supplied. Do NOT fabricate missing definitions from the full paper, and NEVER claim or imply that the Riemann Hypothesis is proved! Apply Laws 2, 3, 4, and 5 strictly (steelman what is true, isolate exact obstructions honestly, zero smuggling).

## Tasks (Output Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/`)

1. **Check Public Availability of the Manuscript (Read-Only):**
   - Check briefly whether Viktor Arvidsson's *"Digital Arithmetic Zero Encoding"* (Nov 2026) is publicly indexed (arXiv / Zenodo / GitHub / PhilPapers / web). Record URL or `NOT_PUBLICLY_FOUND` honestly in `PORTAL_NOTES.md`.

2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip all poetic/domain labels ("cosmic", "mirror", "DAZE", "daze") to bare mathematical operators:
     (i) quadratic area law $\int_{r_0}^R 2\pi(1 - r_0/r) r\,dr = \pi(R-r_0)^2$ and unitary dilation half-density $\lambda(s) = -i(s - 1/2)$,
     (ii) Euler totient primitive-direction seam $\varphi(n)/n = \sum_{d\mid n} \mu(d)/d$, Dirichlet series $\zeta(s)/\zeta(s+1)$,
     (iii) conservative $2\times 2$ unitary Julia cell coupled to delay $z_p(s) = p^{1/2-s}$ giving Euler pivot $1 - p^{-s}$, local ratio $(1 - p^{-s-1})/(1 - p^{-s})$, and reflection norm-defect $\operatorname{sgn}(1 - |S_p(s)|^2) = \operatorname{sgn}(\Re s - 1/2)$,
     (iv) Schur-complement inlet-one state $(B-Q) x_s = E_0(s) b^*(s) e_0$, Redheffer/Cayley map $\eta = \mathcal{W} Z(\rho) \eta$, and diagonal contact form $\langle X_\delta \widehat{\eta}, \widehat{\eta}\rangle = 0$ with $X_\delta = \tanh(\delta \log p)$.
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "DAZE: Conservative Prime-Cell Cayley-Schur Scattering & Contact Form" --text "<bare operators>" --json`
   - Save JSON output to `daze_portal/interpose.json` and log exact-operator matches (especially to our `P538` $\mathbb{Q}[i]$ passive Cayley–Schur identity $I - S^\dagger S = 2(I+\tilde Y^\dagger)^{-1}(\tilde Y+\tilde Y^\dagger)(I+\tilde Y)^{-1}$ and `C1+C2+C8` Schur complement $\Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$).

3. **Formalize the 4 Unconditionally TRUE Mathematical Backbone Theorems in Lean 4 (`0 sorry`, `0` custom axioms):**
   Build a clean Lean 4 module (using the existing local Mathlib project — locate it cleanly, e.g. under `$HOME/Projects/expedition` or `full_solve_699/lean`, do NOT re-download Mathlib!) verifying:
   - **Theorem 1 (Quadratic Area Law):** For all $r_0, R \in \mathbb{R}$, $\int_{r_0}^R 2\pi (1 - r_0 / r) r\, dr$ (or algebraic integrand $2\pi(r - r_0)$ for $r > 0$) $= \pi (R - r_0)^2$ (prove BOTH the algebraic cancellation $(1 - r_0/r) \cdot r = r - r_0$ for $r \ne 0$ AND the exact definite integral $= \pi(R - r_0)^2$!).
   - **Theorem 2 (Totient Primitive Seam Identity):** For every $n \ge 1$, $\frac{\varphi(n)}{n} = \prod_{p \in n.\text{primeFactors}} (1 - 1/p)$ (and its Dirichlet convolution form $\sum_{d \mid n} \mu(d)/d = \varphi(n)/n$ in $\mathbb{Q}$).
   - **Theorem 3 (Single-Prime Conservative Julia Cell & Strict Sign-Gap Theorem):**
     For any real $r \in (0, 1)$ (specifically $r = p^{-1/2}$ for prime $p \ge 2$) and any complex $z \in \mathbb{C}$ with $1 - r z \ne 0$, define the conservative $2\times 2$ Julia matrix
     $$J(r) = \begin{pmatrix} -r & \sqrt{1-r^2} \\ \sqrt{1-r^2} & r \end{pmatrix}$$
     and its Redheffer/Schur reflection $S(r, z) = \frac{z - r}{1 - r z}$. Prove:
     (a) $J(r)$ is symmetric and orthogonal ($J(r)^2 = I_2$),
     (b) Exact norm-defect identity:
         $$1 - |S(r, z)|^2 = \frac{(1 - r^2)(1 - |z|^2)}{|1 - r z|^2},$$
     (c) Setting $z = p^{1/2 - s}$ ($r = p^{-1/2}$), the denominator is the Euler pivot $1 - p^{-s}$, and $1 - |S(p^{-1/2}, p^{1/2-s})|^2$ is strictly positive iff $\Re s > 1/2$, zero iff $\Re s = 1/2$, and strictly negative iff $\Re s < 1/2$!
     (d) Also exhibit the exact adjacent totient factor: for $z = p^{1/2 - s}$, $1 - r^2 z \cdot r^{-1} = 1 - p^{-s}$ and $1 - r^2 p^{-s} = 1 - p^{-s-1}$, giving $(1 - p^{-s-1})/(1 - p^{-s})$.
   - **Theorem 4 (Conditional Hilbert-Space / $\ell^2$ Contact-Form Confinement Theorem — Honest Scope!):**
     Let $I$ be a countable index set (primes $\mathbb{P}$), $w : I \to \mathbb{R}_{>0}$ with $w(i) = \log p_i > 0$, $\delta \in \mathbb{R}$, and $\eta : I \to \mathbb{C}$ a **nonzero square-summable** sequence ($\sum_i |\eta_i|^2 < \infty$, $\exists i, \eta_i \ne 0$).
     Prove that if $\sum_i e^{-2\delta w(i)} |\eta_i|^2 = \sum_i |\eta_i|^2$ (which holds whenever $\eta = \mathcal{W} Z(\rho) \eta$ for ANY Hilbert-space isometry $\mathcal{W}$ and $Z(\rho) = \mathrm{diag}(p^{1/2 - \rho})$, $\delta = \Re \rho - 1/2$), then:
     (a) Rewriting with $\widehat{\eta}_i = \sqrt{\frac{1 + e^{-2\delta w(i)}}{2}} \eta_i$ gives the exact contact normal form $\sum_i \tanh(\delta w(i)) |\widehat{\eta}_i|^2 = 0$,
     (b) Since $\tanh(\delta w(i))$ has the strict uniform sign of $\delta$ for every $i$ ($w(i) > 0$) and $\exists i, |\widehat{\eta}_i|^2 > 0$, we MUST have $\delta = 0$ (i.e. $\Re \rho = 1/2$)!
   - Verify with `lake build` and `leanchecker --fresh` (ZERO `sorry`, ZERO custom axioms!).

4. **Independent Exact-$\mathbb{Q}$ Verification + Adversarial Tomography Note (`ANALYSIS.md`):**
   - Write an exact-$\mathbb{Q}$ Python check (`0` floats, `0` bare `assert`s, `3/3` R4 parity) checking the rationalized Julia-cell identity, totient seam through $n \le 2000$, and **finite-prime counter-check** verifying that for any finite prime set $\mathbb{P}_N$, $b_N^*(s) = \prod_{p \in \mathbb{P}_N} (1 - p^{-s-1})/(1 - p^{-s})$ has zeros ONLY on $\Re s = -1$ (none on $\Re s = 1/2$).
   - Document clearly in `ANALYSIS.md` the **exact separation** between:
     - **Verified & Formalized (Theorems 1–4):** unconditional elementary/functional-analytic identities.
     - **Unverified Load-Bearing RH Chasms (requiring full manuscript pages 2+):**
       (C1) Existence of a **unitary/isometric** global coupling $\mathcal{W}$ reproducing $\Delta_{\mathrm{phys}}(s) = E(s) \zeta(s)/\zeta(s+1)$ with $E$ a nonvanishing holomorphic unit across $\Re s = 1$ and into $0 < \Re s < 1$ without circularly assuming RH,
       (C2) **$\ell^2$-normalizability** ($\eta_\rho \in \ell^2(\mathbb{P})$ with $\eta_\rho \ne 0$) of the analytically continued Schur state at an off-line zero $\rho$,
       (C3) **Beurling generalized primes / Davenport–Heilbronn falsification test** (where does the proof use true integer additivity so it fails for generalized primes with off-line zeros?).

5. **Living Ledger Registration (`SOP-12` + `SOP-7`):**
   - Append a concise entry for this peer portal (`LPI-130`) to `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`, `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl`, and `$HOME/Projects/expedition/cartography/frontier_portals.md` (do NOT touch `EXPERIMENTATION_QUEUE.md` WIP cap unless closing a stale row; keep it concise and clean).

6. **Receipt (`<=16` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_portal_receipt.txt`:**
   - `PORTAL=DAZE_ARVIDSSON_2026`
   - `FULL_PAPER_PUBLIC=<URL|NOT_PUBLICLY_FOUND>`
   - `LEAN4_BACKBONE=<VERIFIED_0_SORRY|PARTIAL|FAIL>`
   - `LEAN_THEOREMS_PROVED=<count and names>`
   - `AXIOMS_AUDIT=<STANDARD_ONLY|FAIL>`
   - `EXACT_Q_ORACLE=<PASS|FAIL>`
   - `R4_PARITY=<3/3|FAIL>`
   - `INTERPOSE_TOP_HITS=<1 concise line>`
   - `LEDGER_UPDATED=LPI-130`
   - `PYCACHE=0`
   - `REPORT_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/ANALYSIS.md`
