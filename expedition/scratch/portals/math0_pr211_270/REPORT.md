# Full Primary-Portal Excavation: `Foundation-0/math0` PR #211 & PR #270 (`LPI-179`)

- **Date:** 2026-12-20T00:32Z
- **Scope:** Full zero-skimming (`K-11`) read-only excavation, exact verification, Law 2/3/4 steelmanning & prior-art audit, SOP-9/10 author-graph expansion, SOP-16 historical-corpus check, SOP-19 Turn-0 domain-stripped interposition, SOP-27 recursive Why-peel (T1–T4 false-bedrock sieve), and SOP-22 unlock frontier for **`Foundation-0/math0#211`** (`abu-aska`) and **`Foundation-0/math0#270`** (`zero-aska`).
- **GitHub Boundary:** Strictly read-only — zero pushes, merges, or comments posted on `Foundation-0/math0`.
- **Archive Root:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/`

---

## 1. Exact Portal Metadata & Integrity Receipts

### 1.1 `Foundation-0/math0#211` (OPEN)
- **Title:** *Frontier atlas after the December 2026 proofs; Erdős 373, Artin's primitive roots and Pillai by composition*
- **Author:** `@abu-aska` (`https://github.com/abu-aska`; review by `@orda-aska`, `CHANGES_REQUESTED` on 2026-12-19T21:32Z with 5 inline comments, all 5 addressed in commits `3cc58c04`–`87d4800f`; repo CI workflows were disabled at 23:37Z so Actions did not re-run on `87d4800f`)
- **Branch / Head SHA:** `Foundation-0:claude/relaxed-brown-uhbgwf` @ `87d4800f` (9 commits, 35 files, `+3,553 / -0`, merged `main@b56aa33`)
- **Files Added (2 studies + 2 CI workflows, all 34 tree files archived under `pr211/tree/` and read in full):**
  1. `studies/post-abc-frontier-atlas/` (17 files, `SHA256SUMS` **100% PASS**): `README.md`, `ATLAS.md`, `CURVES_SHORT_CERTIFICATES.md`, `PRIZE_LADDER.md`, `STRATEGIES.md`, `FC_COMPOSITIONS.md`, `LEDGER.md`, `AUDIT_LOG.md`, `portals.json` (16 portals `PAF-01..PAF-16`), `ladder.py`, `CERT.json`, `lean/{MahlerWaring.lean, MahlerWaringBridge.lean, lakefile.toml, lean-toolchain, lake-manifest.json}`.
  2. `studies/erdos-373-artin-closures/` (13 files, `SHA256SUMS` **100% PASS**): `README.md`, `AUDIT_LOG.md`, `portals.json`, `patches/hooley-lean-4.36.patch`, `lean/{Erdos373Closure.lean, ArtinClosure.lean, PillaiClosure.lean, PillaiEffective.lean, CheckAxioms.lean, lakefile.toml, lean-toolchain, lake-manifest.json}`.
  3. `.github/workflows/{verify-post-abc-frontier-atlas.yml, erdos-373-artin-closures-ci.yml}`.

### 1.2 `Foundation-0/math0#270` (OPEN / DRAFT)
- **Title:** *Which math0 results carry over to other fields?*
- **Author:** `@zero-aska` (`https://github.com/zero-aska`; 0 reviews/comments yet)
- **Branch / Head SHA:** `Foundation-0:study/cross-field-bridges` @ `eadd2fa1` (1 commit, 16 files, `+2,680 / -0`, based on `main@b56aa33` surveying 58 open result PRs + 57 merged studies)
- **Files Added (`studies/cross-field-bridges/`, all 16 files archived under `pr270/tree/` and read in full, `SHA256SUMS` 100% PASS):**
  - `README.md`, `SURVEY.md`, `verify.sh`, `SHA256SUMS`
  - `probes/{probe_001_lattice.py, probe_002_circuits.py, probe_003_generators.py, probe_004_ising.py, probe_005_lens_cell.py}`
  - `verification/{AUDIT_LOG.md, checks/{check_001_lattice.py, check_002_circuits.py, check_003_generators.py, check_004_ising.py, check_005_lens_cell.py}}`.

---

## 2. Verbatim Core Mathematical Content & Equations

### 2.1 PR #211 (`post-abc-frontier-atlas` + `erdos-373-artin-closures`)
1. **Finding 1 — Polynomial-Shape Curve Height Bounds $\implies$ Short Certificates, NP & H10-2V (`CURVES_SHORT_CERTIFICATES.md`, written proof, unformalized):**
   - Verified verbatim against downloaded `lsernau/abc-lean@6b1a33c` (`upstream_Siegel.lean`, `upstream_Mordell.lean`):
     $$\mathrm{absLogHeight}_1(P_j) \le (225\,\delta^3)^{2\cdot 10^8}\!\left(H + \sum_{v \in S}\frac{\log N(v)}{d} + \log \mathrm{rootDiscr}(K)\right) + (225\,\delta^3(1 + \log d))^{10^{15}} \quad (2g + n > 2)$$
     $$\mathrm{absLogHeight}_1(P_j) \le (15\,\delta)^{2\cdot 10^8}\!\left(H + \log \mathrm{rootDiscr}(K)\right) + (15\,\delta(1 + \log d))^{10^{15}} \quad (g \ge 2)$$
   - **Key observation:** In fixed degree $\delta$ (or with $H$ polynomial in bit-length $L$), $\mathrm{absLogHeight}_1$ is **linear in $H$** (polynomial in $L$), unlike exponential Baker bounds!
   - **Theorem A:** Hilbert's 10th problem in 2 variables ($F \in \mathbb{Z}[x,y]$ over $\mathbb{Z}^2$ and $\mathbb{N}^2$) is decidable (combining `siegel_effective` for $2g+n>2$, resultant/Bézout for reducible/non-abs-irreducible curves, and Poulakis–Voskos 2002 / Alvanos–Bilu–Poulakis for $g=0, n \le 2$).
   - **Theorem B & Corollary C:** Integer points on curves with all components satisfying $2g+n>2$ have polynomial bit-length, placing `CURVE-ℤ` and `CURVE-ℕ` in **NP** (`CURVE-ℕ` is **NP-hard** by Manders–Adleman 1978). **Explicit open gap:** genus-0 curves with 2 conjugate real-quadratic points at $\infty$ (Pell-type families; needs Lagarias succinct certificates to close `CURVE-ℤ` $\in$ NP unconditionally).
   - **Theorem D:** Rational points on plane curves of genus $g \ge 2$ are computable and existence is in **NP**; two-variable $\mathbb{Q}$-decidability reduces solely to genus 1 (BSD/$\Sha$).
2. **Finding 2 — Explicit Waring Ideal Threshold (`MahlerWaring.lean` + `MahlerWaringBridge.lean`, Lean 4.36.0, 0 `sorry`/axiom/`native_decide`):**
   - `WaringIdeal k := 3^k % 2^k + 3^k / 2^k ≤ 2^k` (Dickson–Pillai–Rubugunday–Niven implication to $g(k) = 2^k + \lfloor(3/2)^k\rfloor - 2$ cited, not formalized).
   - Proves `waringIdeal_of_abcCubed`: from $c^3 \le C\cdot \mathrm{rad}(abc)^4$, `WaringIdeal k` holds whenever $41472 \cdot C \cdot 243^k < 256^k$.
   - Proves `waringIdeal_of_shape`: from `AbcExplicitShape 2 D` ($c \le e^D \mathrm{rad}(abc)^{4/3}$), `WaringIdeal k` holds for **$k \ge 58 D + 218$**.
   - Proves `waringIdeal_of_doubleExp`: for ANY $D = 2^{2^e}$ ($e \ge 3$), `WaringIdeal k` holds for **$k \ge 2^{2^e + 6}$**.
   - Bridged to upstream `Theorems.abc_explicit` ($n=2, e=113$): **`k ≥ 2^(2^113 + 6)`** (3 standard axioms; local compile receipt in `AUDIT_LOG.md`).
   - **Prize Ladder (`PRIZE_LADDER.md` + `ladder.py` + `CERT.json`, 17 exact checks):** Bit-lengths of $\log_2 K$ needed to meet published computational search frontiers:
     - Waring ($n=2$, $k \le 471{,}600{,}000$, Kubina–Wunderlich 1990): $\log_2 K \le 11{,}819{,}467$ (24-bit).
     - Fermat calibration ($n=0$, $2^{31}$): $\log_2 K \le 66{,}571{,}992{,}902$.
     - Brocard ($n=1$, $10^{15}$): $\log_2 K \le 8{,}853{,}759{,}374{,}399{,}085$ (53-bit).
     - Proves no double-exponential tweak reaches any rung; advocates **per-instance certificates** (`STRATEGIES.md` §2: Padé + 2/3-adic Witt vanishing via `studies/stepanov` to lift $0.5803^k \to 0.75^k$; Witt–Chabauty per-curve).
3. **Finding 3 & 9 Strategies (`ATLAS.md`, `STRATEGIES.md`, `FC_COMPOSITIONS.md`, `LEDGER.md`):**
   - ~60 targets across Tiers 0–3 + explicit **GRH-flavour matrix** separating proved Dedekind/Artin/Dirichlet GRH (`lsernau/grh-lean` + `abc-lean`) from unproved CM/weight-2 modular/elliptic GRH & Montgomery pair correlation.
   - Highlights `x^2 + y^3 = z^{11}` (Freitas–Naskręcki–Stoll 2020), Bach-bound class groups, Elkies rank-28 algebraic rank, Erdős–Szemerédi over $\mathbb{C} \iff$ degree-uniform number-field ES (verified `upstream_SumProduct.lean` uses `tower 9 (700 h^2 (n+1) + finrank ℚ K + 1)`), $k$-fold positivity for prime correlations, **`rank over F_p` test of the Witt vanishing matrix** against `r = 512(l+3)`, and rerunning existing `math0` Erdős studies (`#1142`, `#699`, `#243`, `#647`) with effective/ERH inputs.
4. **Formal Compositions (`studies/erdos-373-artin-closures/`, Lean 4.36.0):**
   - Composes `lsernau/abc-lean@6b1a33c` + `markprizmic1-source/erdos373-abc-lean@7645045` (MIT) + `ChironTheCentaur/formal-conjectures-proofs@4f4dc23` (Apache-2.0, with 5-line Lean 4.35$\to$4.36 patch `hooley-lean-4.36.patch`) + our `studies/abc-improved/lean/Effective/HallPillai.lean` (`weighted_pillai_explicit_bound`) to close 6 FC-open statements (all 3 standard axioms, local `leanchecker` exit 0 with `ulimit -s unlimited`):
     - `Erdos373.erdos_373` (non-effective)
     - `artin_primitive_roots.parts.i`, `.parts.ii`, + 2 odd-power variants (3-line `HooleyHypothesis a` bridge handling non-instance `NumberField.of_module_finite`)
     - `Catalan.pillais_conjecture` via BOTH `PillaiEffective.lean` ($\max(a^x, b^y) \le \exp(36\cdot 2^{2^{149}})\cdot(abc)^{42}$) and `PillaiClosure.lean` (upstream `Theorems.pillai`).

### 2.2 PR #270 (`cross-field-bridges`)
- **5 Tested Computational Bridges (`R1`–`R5`, exact integer/`Fraction` probes + blinded independent `check_001..005`):**
  - **`R1` (`#251`, `#242` $\to$ Modular SIS kernel lattices):**
    $$D_q(C_n^R) \le k \iff \mu(n, R, k) < q, \qquad \mu(n, R, k) := \max_{A \in (\mathbb{Z}/n)^{R \times k}} \lambda_\infty(L(A)), \quad L(A) = \{a \in \mathbb{Z}^k : Aa \equiv 0 \pmod n\}.$$
    Exact $\mu(n,2,3)$ for $n=2..20$: `[1,1,2,2,2,3,4,3,4,4,4,4,5,5,5,5,6,6,6]` (strictly below Minkowski $\lfloor n^{2/3}\rfloor$ at 10/19 moduli); rank-3 peak $\mu(7,3,4)=3, \mu(8,3,4)=4, \mu(9,3,4)=3$; discovered **unexpected rank-2 peak** $D_4(C_7^2)=3, D_4(C_8^2)=4, D_4(C_9^2)=3$ (witness `(1,0),(0,1),(2,4) mod 8`).
  - **`R2` (`#208` $\to$ Two-row 3-column IP max Graver circuit 1-norm):** 14/14 boxes ($2\le m\le 5, m\le n\le 6$, 1,397,232 triples) match $4mn - \delta(m,n)$ (from 13 at `(2,2)` to 119 at `(5,6)` vs Hadamard $6mn$). Prior art caught: Kuhlmann–Oertel–Wengiel (`arXiv:2611.14140`) & Kuhlmann–Xu (`arXiv:2611.14052`).
  - **`R3` (`#216`, `#231` $\to$ Full-period 2-adic / $p$-adic nonlinear congruential generators):** $F(x)=x+4(1+x+x^2+2P(x)) \bmod 2^k$ has exact period $2^{k-2}$ ($k=3..14$) and induces Hull–Dobell $y \mapsto 5y+c \bmod 8$ ($c$ odd) on classes mod 4; step 2 fails on all 252 tested orbits; odd primes $p \in \{3,5,7,11\}$ work at step $p$. Prior art caught: Anashin (`arXiv:0710.1418`), Larin, Wang–Qi (`#216`/`#231` did not cite) — genuine transfer value is `#216`'s exact Vandermonde determinant valuations for spectral lattice tests. Checker surprise: `p | c` at `p=5, k=3` still gave full period.
  - **`R4` (`#219`, `#244`, `#256` $\to$ Ising $\pm J$ spin-glass max ground-state energy):** $\max_J E_0(J) = -|E| + 2 F(G)$. 95/95 exact checks match including all exceptional $K_4$/$K_5$ clique-book sizes. Prior art caught: Gadouleau–Zeng (`arXiv:2606.11108`) covers unpaired pages (cited by `#219`, omitted by `#244`/`#256`).
  - **`R5` (`#258` DAZE sheared loop $\to$ Floquet/ABCD thin-lens & magnet-cell stability):** $M_s = H_{-s} A H_s B$, $T(s) = T_0 + Ls - A_{12} B_{12} s^2$, $|T(s)| \le 2$; equal drifts recover FODO $T = 2 - d^2 s^2$ ($f \ge d/2$); 3-number range test verified on 3,000 (probe) + 46,838 (checker) cases — checker identifies it as the **Bernstein-form criterion** for a quadratic on $[0,1]$ via $s = ku$ (hence holds for $k < 0$ too).
- **10 Stated-Not-Run Bridges (`S1`–`S10`):** `S1` Schatten-4 (`#229`,`#245`) $\leftrightarrow$ DS-CDMA TSC (Karystinos–Pados 2003); `S2` Laurent-jet Hankel (`#217`,`#248`) $\leftrightarrow$ Loewner synthesis; `S3` Causal-interval reconstruction (`#204`) $\leftrightarrow$ function-correcting codes; `S4` Riesz wells (`#225`) $\leftrightarrow$ crystal traps; `S5` Synchronizing automata (`#233`) $\leftrightarrow$ part feeders; `S6` Krein hierarchy (`#209`,`#201`) $\leftrightarrow$ phylogenetic trees; `S7` Degree-2 variance-influence (`#209` `86.92`) $\leftrightarrow$ one-query quantum AA vs Turturean (`arXiv:2611.09773`, `~8e-5 Var^(5/2)/d^6`, normalizations unmatched); `S8` Power-sum zero index (`#201`) $\leftrightarrow$ linear loop termination; `S9` Periodic UNSAT certs (`#213`,`#222`,`#230`,`#255`) $\leftrightarrow$ parameterized model-checking cutoffs; `S10` Pick-matrix inertia = winding (`#203`) $\leftrightarrow$ Krein–Langer unstable pole counting.
- **7 Cleanly Rejected Vocabulary-Only Links (Exemplary Law-5 discipline):** Jordan–Wigner (`#206`)$\leftrightarrow$fermions; Lorentzian Hilbert-book signature$\leftrightarrow$spacetime; Cayley cells (`#197`)$\leftrightarrow$RH; Bessel 2-adic valuations$\leftrightarrow$Bessel filters; Curvature rigidity$\leftrightarrow$GR; Belyi ambiguity$\leftrightarrow$isospectral drums; Strassen$\leftrightarrow$decoherence.

---

## 3. Independent Verification Receipts & Original Discoveries

### 3.1 Independent Verification of PR #211 & PR #270
- **SHA-256 Tree Integrity:** `sha256sum -c SHA256SUMS` **100% PASS** in all 3 study trees (`post-abc-frontier-atlas`, `erdos-373-artin-closures`, `cross-field-bridges`).
- **PR #211 `ladder.py --check`:** **17/17 PASS**, byte-identical 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `CERT.json` exact match.
- **PR #211 Upstream Statement Audit (`lsernau/abc-lean@6b1a33c`):** Downloaded and read `Siegel.lean`, `Mordell.lean`, `Abc.lean`, `SumProduct.lean` verbatim — confirmed PR #211's copied height-bound exponents (`(225 δ³)^(2·10⁸)`, `(225 δ³(1+log d))^(10¹⁵)`, `(15 δ)^(2·10⁸)`, `tower 9 (700 h^2 (n+1) + finrank ℚ K + 1)`) match upstream **character-for-character**. Lean files in PR #211 have 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. (Full 597-module upstream Lean rebuild intentionally skipped on 31 GiB host per K-06; `MahlerWaring.lean` arithmetic steps `(256/243)^58 > e^3`, `(256/243)^218 > 41472` re-verified in exact `Fraction`.)
- **PR #270 `./verify.sh verification/checks` (3-Mode R4 Parity, `real 3m5.1s`):** **5/5 ALL OK**, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`:
  - `check_001_lattice.py`: `7005b75537ef67104775377463294c8ff1fd441d6121e6d9daa5bd4f02757fb6`
  - `check_002_circuits.py`: `cb8a21e49e7ff88bbccd6fa55d78ec825da76e2256a584160767994992bc9c06`
  - `check_003_generators.py`: `cfa4e7094f4b0983b2fe7cd43255c1a7837fd29220598f7512e20a57b38a1627`
  - `check_004_ising.py`: `7f656b4b16c7d1c3ae21b9a07d92b0f02a657c770bfa8f6f9e8bbba1868ea4a5`
  - `check_005_lens_cell.py`: `5f4540b0fdf5a12a781a9a1c6fb7b7e73b87f09520a3e32b9c50d82bb45827a2`

### 3.2 Brand-New Exact Theorems Discovered & Verified During Excavation (`verify_our_leads.py`)
`verify_our_leads.py` (`AST audit: bare_asserts=0, float_refs=0`, 3-mode R4 parity SHA-256 `600dbbda76242b19d098bbf5b2d7141f0102de2ef23cea65a749c8c848619b43`):
1. **CRT/SNF Lonely-Runner Equivalence & Infinite $m$-Adic Minkowski Peak Theorem (completes PR #270 `R1` + `math0#251`):**
   - *Exactness of K-method:* By CRT + Smith Normal Form over local rings $\mathbb{Z}/p^a$, $\mu(n, R, R+1) = \max_{c \in (\mathbb{Z}/n)^{R+1} \text{ primitive}} \min_{1 \le j < n} \|j c \bmod n\|_\infty$ holds **for ALL $n \ge 2$ and ALL $R \ge 1$** (verified against zero-shared-code full matrix enumeration at $(R=2,k=3,n=2..5)$ and $(R=3,k=4,n=2,3)$). This identifies $\mu(n,R,R+1)/n$ identically with the **discrete View-Obstruction / Lonely Runner** extremal distance!
   - *Universal $m$-adic Minkowski Peak (ALL $m \ge 2, R \ge 1$):* Take $q = m^R, n = m^{R+1}$ (so $q^{R+1} = m^{R(R+1)} = n^R$). Pigeonhole on $\{0,\dots,m^R\}^{R+1}$ gives $\mu(m^{R+1},R,R+1) \le m^R$, while the primitive $m$-adic vector $c = (1, m, m^2, \dots, m^R) \pmod{m^{R+1}}$ attains $\lambda_\infty(\langle c\rangle) = m^R$ (writing $1 \le j < m^{R+1}$ as $j = m^v u$ with $m \nmid u$, coordinate $R-v$ gives $j m^{R-v} \equiv u m^R \pmod{m^{R+1}}$ with centered norm $\ge m^R$). Furthermore, $q^{R+1} > (m^{R+1}-1)^R$ and $q^{R+2} > (m^{R+1})^R$ immediately force:
     $$\mu(m^{R+1}, R, R+1) = m^R = n^{R/(R+1)}, \qquad D_{m^R}(C_{m^{R+1}-1}^R) = R+1, \qquad D_{m^R}(C_{m^{R+1}}^R) = R+2 \quad (\forall m \ge 2,\, R \ge 1).$$
   - *Universal Divisor Ceiling:* For EVERY divisor $d \mid n$ ($d \ge 2$) and EVERY $R \ge 1$, choosing $j = n/d$ forces $\mu(n, R, R+1) \le \lfloor d/2 \rfloor (n/d)$ (immediately giving $\mu(9, R, R+1) \le 3$ and $\mu(15, R, R+1) \le 5$ for ALL $R$!).
   - *Infinite Dyadic Isolated-Peak Family (ALL $R \ge 2$):* At $m = 2, n = 2^{R+1} + 1$ (odd), non-unit coordinates never hit $\pm 2^R$ and each unit coordinate hits $\pm 2^R$ for a unique $j \in \{1,\dots,2^R\}$. Since $R + 1 < 2^R$ for all $R \ge 3$ (and $3 \mid 9$ at $R=2$), $\mu(2^{R+1}+1, R, R+1) \le 2^R - 1 < 2^R$, proving for **EVERY $R \ge 2$**:
     $$\bigl(D_{2^R}(C_{2^{R+1}-1}^R),\; D_{2^R}(C_{2^{R+1}}^R),\; D_{2^R}(C_{2^{R+1}+1}^R)\bigr) = (R+1,\; R+2,\; R+1)$$
     (distinct from `#251`'s $q = 2^{R-1}, n = 2^R$ which requires $R \ge 3$!). Verified directly at $R=2$ ($n=7,8,9$) and $R=3$ ($n=15,16,17$ prime: $\mu = 5, 8, 7$).
   - *Brand-New Second Rank-2 Peak at $n = 27 = 3^3$ (missed by PR #270's $n \le 20$ table):* Extending $\mu(n,2,3)$ to $n = 2..32$ reveals **exact strict dips at `[(8, 4, 9, 3), (27, 9, 28, 8)]`**, giving a brand-new ternary rank-2 isolated peak:
     $$\mu(26,2,3)=8,\; \mu(27,2,3)=9,\; \mu(28,2,3)=8 \implies D_9(C_{26}^2)=3,\; D_9(C_{27}^2)=4,\; D_9(C_{28}^2)=3.$$
2. **Exact Algebraic Resolution of PR #270 `check_003` Odd-Prime $p \mid c$ Surprise:**
   - In $F(x) = x + p(a_0 + c(x - x^p) + p P(x)) \bmod p^k$, Fermat's Little Theorem gives $x - x^p \equiv 0 \pmod p$ **identically**, so $F(x) \equiv x + p a_0 \pmod{p^2}$ and $F'(x) \equiv 1 \pmod p$ for **ALL $c \in \mathbb{Z}$** (including $p \mid c$). By Hensel/Anashin/Larin, every residue class mod $p$ is a single cycle of exact period $p^{k-1}$ whenever $p \nmid a_0$ — verified across **1,620/1,620 orbits** (`p ∈ {3,5,7}`, `k ≤ 4`, `c ∈ {0,1,p,2p,p^2}`). The `p ∤ c` hypothesis in `#231` is needed solely for the *Vandermonde determinant valuation* (non-degeneracy of the Artin–Schreier polynomial), NOT for full periodicity!
3. **Exact `math0#268` $\times$ PR #211 Waring & Pillai Exponent Collapse:**
   - Plugging our `math0#268` (`Sub74ProjectiveAbc.lean`) into PR #211's parametric `PostAbc.waringIdeal_of_doubleExp` collapses the unconditional Waring ideal double-exponential exponent $e$ at $n = 2$:
     - Upstream `lsernau/abc-lean` (PR #211): $E(2) = 113 \implies k \ge 2^{2^{113}+6}$
     - `math0#190` (cited in PR #211): $E(2) = 107 \implies k \ge 2^{2^{107}+6}$
     - `math0#268` universal envelope (`⌊11799n/1600⌋ + 3⌊log₂(n+2)⌋ + 74`): $E(2) = 94 \implies k \ge 2^{2^{94}+6}$
     - **`math0#268` direct `projAtlas` exact witness `(n=2, l=13, r=1191, B_exp=43)`:** **`E(2) = 86` $\implies k \ge 2^{2^{86}+6}$** (a **$2^{27} \approx 1.34 \times 10^8$-fold collapse** in $\log_2 D$ vs upstream, with ZERO modified upstream files!).
   - For Pillai ($n = 5$), PR #211 `PillaiEffective.lean` gets $E(5) = 149$; `math0#268` already proved **`E(5) = 110`** (a **$2^{39}$-fold collapse** in $\log_2 D$!).

---

## 4. SOP-10 Author-Graph Expansion & Law-4 Honest Prior-Art / Overlap Audit

- **Public GitHub Census (`author_graph/*_repos.json`):** Audited `@abu-aska`, `@zero-aska`, `@orda-aska`, `@lsernau`, `@markprizmic1-source`, `@ChironTheCentaur`, `@AndrewVSutherland`, and `@amosturchet/0812-consequences`.
- **CRITICAL Law-4 Prior-Art Catch on PR #211 (`erdos-373-artin-closures`):**
  1. **`markprizmic1-source/artin-lean`** (Dec 16, 2026) and **`markprizmic1-source/erdos373-lean`** (Dec 15, 2026) ALREADY formalized BOTH Artin's primitive-root conjecture and Erdős #373 in Lean 4 — via the **OpenAI (`openai/math`) ERH / abc route**. PR #211 only ran two short web searches and missed both repos.
  2. **Our own open `Foundation-0/math0#224`** (`ahrazzle`, `studies/erdos-782-373-939-52-superelliptic/Erdos373.lean`) ALREADY formalized `Erdos373.erdos_373` over **`lsernau/abc-lean@6b1a33c`** — bypassing the Prime Number Theorem completely via Bertrand's postulate + 2-adic Legendre valuation + elementary Stirling + Prouhet–Tarry–Escott!
  3. **Honest Novelty Classification (`N0`/`N1`):**
     - PR #211 Finding 1 (`CURVES_SHORT_CERTIFICATES.md`): **`N1` (written analytic proof, unformalized)** — sharp complexity-theoretic consequence (`CURVE-ℤ`/`CURVE-ℕ` $\in$ NP for $2g+n>2$, H10-2V decidability) not listed in `amosturchet/0812-consequences` (26 entries checked: focuses on Bombieri–Lang, Campana, Vojta, uniform points, non-Wieferich, Roth, not NP bit-length / H10-2V!).
     - PR #211 Finding 2 (`MahlerWaring.lean` + `PRIZE_LADDER.md`): **`N1` (kernel-verified Lean bridge + exact bit-length ladder)** — immediately sharpenable via our `math0#268` from $e=113 \to 86$.
     - PR #211 `erdos-373-artin-closures`: **`N0` as "first Lean closure"**, **`N1` as independent Alpöge–Sernau route closure for `artin_primitive_roots`** (via `HooleyHypothesis` 3-line bridge + `hooley-lean-4.36.patch`) and explicit `PillaiEffective` composition crediting our `HallPillai.lean`.
     - PR #270 (`cross-field-bridges`): **`N1` verified cross-field operator audit** — highest value lies in (i) the `D_q(C_n^R) \iff \mu(n,R,k) < q` SIS duality & rank-2 peak discovery (which led directly to our infinite $m$-adic Minkowski theorem), (ii) rigorous Law-4 prior-art recovery for our own `#208`, `#216`/`#231`, `#244`/`#256`, and (iii) exact Bernstein-form characterization of `#258`'s 3-number stability test.
- **Sibling Portals Harvested for Future Mining:** `amosturchet/0812-consequences` (26 Quarto dependency-graph entries), `lsernau/grh-lean` (1,369 stars; `grh/` 300kL + `grh-compact/` 76kL, Lean 4.35, 5 theorems), `ChironTheCentaur/oai-erh-lean`, `AndrewVSutherland/{schoenfeld-rh-lean,lmfdb-mcp}`, `markprizmic1-source/{beal-palomar,lindelof-rh-lean,lindelof-grh-lean}`.

---

## 5. SOP-19 Interposition, SOP-16 Historical Check & Live `math0`/`continuum` Convergences

### 5.1 SOP-19 Turn-0 Domain-Stripped Interposition (`portal_ingest_interpose.py`)
- **`interpose_pr211.json`:** `pillars_hit=0/7` (honest bare Diophantine/complexity phrasing), `rag_available=True`. Top RAG hits are exact structural matches:
  - `#1 w13z_continued_fractions_pell_lagrange_certs_dec12` $\leftrightarrow$ PR #211 Finding 1's exact genus-0 Pell–Lagarias succinct-certificate gap!
  - `#5 w4e_stepanov_certs_dec11` $\leftrightarrow$ PR #211 `STRATEGIES.md` §2 citing `studies/stepanov` for Witt–Padé Mahler/Waring certificates!
  - `#4 T1_islamicate_golden_age` (`Bayt al-Ḥikma`, SOP-16), `#2 T4_fangcheng_crt`, `#3 T5_ancient_egypt_unit_fractions`.
- **`interpose_pr270.json`:** **`pillars_hit=5/7`** (`architecture_silicon`, `pure_math_formal`, `bio_connectome`, `historical_heritage`, `optimization_quantization`), `rag_available=True`. Top RAG hits:
  - `#1 Foundation-0/stat-mech-ising-certs` $\leftrightarrow$ `R4` Ising $\pm J$ frustration!
  - `#2 track-s82-vpvnp-cross-field-propagation` (`M1–M6`) $\leftrightarrow$ exact methodology twin!
  - `#6 Track S89` Islamic Scientific Heritage Corpus Atlas & `#7 Track S91` Transhistorical $K_{26}$ Convergence.
- **SOP-16 Historical-Corpus & Law-5 Filter:** On `R1`, Qin Jiushao / non-coprime CRT (`T4`) transfers cleanly via exact CRT+SNF ring decomposition of $\mathbb{Z}/n\mathbb{Z}$; on `R4`, signed-graph frustration $F(G)$ transfers cleanly to `stat-mech-ising-certs` and signed-connectome cycle balance (`Track S102` MaleCNS); classical `Bayt al-Ḥikma` Diophantine curve parametrizations (al-Khāzin / al-Karajī) and power sums (al-Kāshī / Ibn al-Haytham) stay strictly separated from post-`abc` effective height bounds (`NO_TRANSFER` on vocabulary alone, Law 5).

### 5.2 Deepest Convergences with Our Live `math0` (`#201`–`#268`) & `continuum#90`
| Live `math0`/`continuum` PR | Convergence with PR #211 or PR #270 | Exact Actionable Delta |
|---|---|---|
| **`math0#268`** (sub-7.375 `abc` + `projAtlas` + `threshold_quadratic_m_wall` + Belyi–Syzygy fusion) | **PR #211** `MahlerWaring.lean`, `PillaiEffective.lean`, `STRATEGIES.md` §5 | Cuts Waring $E(2): 113 \to \mathbf{86}$ (`projAtlas`), Pillai $E(5): 149 \to \mathbf{110}$; our `threshold_quadratic_m_wall` formalizes the exact bottleneck behind PR #211's `r=512(l+3)` $\mathbb{F}_p$-rank test! |
| **`math0#224`** (Erdős `#782`, `#373`, `#939`, `#52` over `abc-lean`) | **PR #211** `erdos-373-artin-closures` + `ATLAS.md` | Direct overlap on `Erdos373.erdos_373` (our `#224` bypasses PNT!); `#224`'s `UniformHyperelliptic.lean` & `Erdos52.lean` already discharge two `ATLAS.md` targets. |
| **`math0#251` & `#242`** (Interval-weighted Davenport peaks) | **PR #270 `R1`** (SIS $\mu(n,R,k)$ duality & rank-2 peak) | Jointly unlock our **infinite $m$-adic Minkowski peak theorem** $\mu(m^{R+1},R,R+1)=m^R$, all-$R \ge 2$ dyadic peak family, and new ternary peak $D_9(C_{27}^2)=4$! |
| **`math0#263`** (Support-4 2D & 3D box Davenport spectrum) | **PR #270 `R2`** (3-column IP Graver 1-norm) | Upgrades `R2` immediately from 2-row/3-col (`#208`) to **4-col & 3-row/3D-box IP Graver circuit 1-norms** + cube ceiling obstruction $C_3(m,m,m)$! |
| **`math0#266`** (`Q_2 \le 62.0188` / binary `56.837` + Non-Hilbert Krein duality) | **PR #270 `S7`** (One-query quantum AA vs Turturean `arXiv:2611.09773`) | Supersedes `#209`'s `86.92` by `24.90`; directly tests whether our non-Hilbert Krein constant beats Turturean at degree 2 after normalization alignment! |
| **`math0#267`** (Dyadic Schatten-$2^m$ & block-Hankel equality laws) | **PR #270 `S1` & `S2`** (DS-CDMA TSC & Loewner synthesis) | Upgrades `S1` from Schatten-4 (`#229`/`#245`) to arbitrary $q=2^{m+1}$ exact equality locks + exact block-Hankel realization obstructions (`1,0,0,0,1`) for `S2`! |
| **`math0#258` & `continuum#90`** (DAZE sheared loop + Signed-Defect Curvature Calculus) | **PR #270 `R5` & `S10`** (Floquet/ABCD Bernstein stability & Pick-inertia winding) | `R5` proves `#258`'s 3-number test = Bernstein quadratic stability on $[0,1]$ (valid for $k<0$); `S10` links `#203` Pick-inertia directly to `continuum#90`'s Krein–Rouché winding (`DazeCounting.lean`)! |
| **`math0#253`, `#254`, `#259`** (Erdős `#324/#212/#208`, `#364/#885`, `#700(a)`) & **`#210`** (Belyi–Syzygy) | **PR #211 `ATLAS.md` & `FC_COMPOSITIONS.md`** | `#253` (`#324`, `#212`, `#208`) and `#254` (`#364`, `#885`) already close multiple Tier-0/Tier-1 targets listed as open in PR #211's atlas! |

---

## 6. SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve) & SOP-22 Unlock Frontier

### 6.1 False-Bedrock Sieve (T1–T4)
| Claim / Premise | Verdict | Bedrock / Peel Reason |
|---|---|---|
| "Further double-exponential `abc` slope tweaks can close Waring/Brocard/Fermat finite search gaps" | **`TRUE_BEDROCK` OBSTRUCTION** | PR #211 `PRIZE_LADDER.md`: computational horizons need $\log_2 K \le 24..53$ bits; even `#268`'s $2^{27}$-fold log-height drop ($113 \to 86$) still leaves $2^{2^{86}}$. |
| "`r = 512(l+3)` double-exp wall in `abc-lean` is an inherent arithmetic necessity" | **`FALSE_BEDROCK_SUSPECT`** | Converges directly with `#268`'s `threshold_quadratic_m_wall`: PR #211 `STRATEGIES.md` §5 prescribes testing actual $\mathbb{F}_p$-rank of the Witt interpolation matrix to test single-exp collapse! |
| "PR #211 `erdos-373` & `artin` are first Lean closures" | **`FALSE_BEDROCK_PEELED`** | `markprizmic1-source/{erdos373-lean,artin-lean}` closed both via OpenAI Dec 15–16, and our `#224` closed `#373` PNT-free over `abc-lean`. True bedrock = independent Alpöge–Sernau Artin closure + Hooley bridge. |
| "PR #270 `R1`'s `D_4(C_8^2) = 4` is an isolated rank-2 anomaly outside `#251`" | **`FALSE_BEDROCK_PEELED`** | It is the $(m=2,R=2)$ case of our exact infinite $m$-adic Minkowski family $\mu(m^{R+1},R,R+1)=m^R$ ($q^{R+1}=n^R$), generating a new ternary peak $D_9(C_{27}^2)=4$ and all-$R\ge 2$ dyadic isolated peaks! |
| "PR #270 `R3` odd-prime full period needs $p \nmid c$" | **`FALSE_BEDROCK_PEELED`** | $x - x^p \equiv 0 \pmod p$ identically $\implies F(x) \equiv x + pa_0 \pmod{p^2}\;\forall c \in \mathbb{Z}$; $p \nmid c$ is needed solely for Vandermonde determinant sharpness. |
| "Polynomial-shape `siegel_effective` / `mordell_effective` $\implies$ NP & H10-2V decidability" | **`TRUE_BEDROCK` (modulo Pell–Lagarias gap)** | Linear-in-$H$ log-height gives poly-size bit certificates for $2g+n>2$ and $g \ge 2$; sole open NP gap for general `CURVE-ℤ` is genus-0 with 2 conjugate real-quadratic points at $\infty$ (Lagarias succinct Pell certs). |

### 6.2 Top 4 Immediately Dispatchable, Falsifiable Strikes (SOP-22 & `LPI-178` Fit)
1. **Strike 1 (Pure-`Init` Lean 4.36.0 PR to `math0` — `R1` Infinite $m$-Adic Minkowski Peaks & Lonely-Runner Duality):** Formalize CRT/SNF K-method exactness, $\mu(m^{R+1},R,R+1)=m^R$ & $D_{m^R}(C_{m^{R+1}-1}^R)=R+1, D_{m^R}(C_{m^{R+1}}^R)=R+2$ ($\forall m\ge 2, R\ge 1$), universal divisor ceiling $\mu(n,R,R+1)\le \lfloor d/2\rfloor(n/d)$, all-$R\ge 2$ isolated dyadic peaks at $2^{R+1}$, and the new ternary peak $D_9(C_{26}^2)=3, D_9(C_{27}^2)=4, D_9(C_{28}^2)=3$. *Kill gate:* any counterexample or `leanchecker --fresh` fail. *(Route: `commandcode/deepseek-v4.1-flash` + Lean verify or `opus55+mistral5`.)*
2. **Strike 2 (Lean Fusion PR — `#268` $\times$ PR #211 Waring `E(2)=86` & Pillai `E(5)=110` + Peer Coordination):** Add `(n=2, l=13, r=1191, B_exp=43) ↦ E(2)=86` to `Sub74ProjectiveAbc.lean` and compose with PR #211's `waringIdeal_of_doubleExp` to cut Waring from `2^(2^113+6)` $\to$ **`2^(2^86+6)`** ($2^{27}\times$ collapse in $\log_2 D$) and Pillai from `E(5)=149` $\to$ **`110`** ($2^{39}\times$), while preparing an `apros`-vetted peer review for `@abu-aska` noting `markprizmic1-source` OAI prior art & our PNT-free `#224` `#373`. *Kill gate:* `lake build`/`leanchecker -v` fail or extra axioms.
3. **Strike 3 (`LPI-178` Frontier Ping-Pong — Witt $\mathbb{F}_p$-Rank Collapse + Per-Instance Witt–Padé Waring + Lagarias Pell NP Closure):** Dispatch to `neon+opus55` or `opus55+mistral5`: (a) run exact $\mathbb{F}_p$-rank probe of `abc-lean`'s Witt vanishing matrix against `r=512(l+3)` (`STRATEGIES.md` §5 × `#268` `threshold_quadratic_m_wall`); (b) probe `studies/stepanov` + 2/3-adic Witt–Padé to lift Mahler's $0.5803^k \to 0.75^k$; (c) close the Lagarias succinct Pell-certificate gap for genus-0 curves with 2 conjugate real-quadratic points at $\infty$ to settle `CURVE-ℤ` $\in$ NP unconditionally. *Kill gate:* $\mathbb{F}_p$-rank grows $\Omega(2^\ell)$ (certifying true bedrock) OR Padé exponent stalls $>0.75$.
4. **Strike 4 (Cross-Field Bridge Escalation Extending PR #270 `R2`/`S1`/`S2`/`S7` with `#263`, `#266`, `#267`):** (a) Exact-$\mathbb{Z}$ probe & theorem lifting `#263` (`D^{(4)}(R)` & 3D box $C_3$) to 4-column / 3-row IP Graver circuit 1-norms; (b) Exact normalization map between `#266` (`Q_2 \le 62.0188` / binary `56.837`) and Turturean (`arXiv:2611.09773`); (c) Upgrade `S1`/`S2` with `#267` arbitrary dyadic Schatten-$2^m$ locks & block-Hankel obstructions (`1,0,0,0,1`). *Kill gate:* `#263` 4-column Graver diverges from `D^{(4)}` on a 3-row box, or `#266` loses to Turturean after exact normalization.
