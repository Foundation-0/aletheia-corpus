# SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve: Algebraic Orders in Silicon (`U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md`)

- **Target Artifact:** `U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` (`sha256: 7ab0d019d377b672b92b03c011e903b7c29b9a9849eea2dd04f81c297f2df340`) + `algebraic_orders_rns_engine.py` (`3× -I` stdout `sha256: 29f23cd3b59caf8e4995735c4bd8bc459b99f937bcae9260e91760516144a028`, `status=PASS bit_errors=0`)
- **Peel Verdict:** **GENUINE `N2` BEDROCK UNCOVERED BEHIND 3 CONCRETE `T1–T3` REPORT DEFECTS AND 1 MAJOR SILICON ACCUMULATOR WALL (`T4`)**
- **Exact Reproducibility:** Every number, determinant, channel count, and mod-2 nilpotent count below was independently recomputed in pure-stdlib Python 3 (`-I -B`, zero shared code with target claims where refuted).

---

## 1. T1–T4 False-Bedrock Sieve (What the Report Got Wrong or Left Half-Peeled)

### Catch A (`T1` Ramification-vs-Splitting Conflation — Report §1, Line 10 & `algebraic_orders_rns_engine.py:55`)
- **Report Claim:** *"A modulus carries a root of $-1$ exactly when its prime factors congruent to $3 \pmod 4$ are absent and the factor $2$ occurs at most once."*
- **Why This Is False Bedrock:** Existence of a root $s$ to $x^2 + 1 \equiv 0 \pmod m$ is **NOT** equivalent to RNS channel splitting $\mathbb{Z}[i]/(m) \cong (\mathbb{Z}/m\mathbb{Z})^2$! Splitting requires the ring discriminant $\Delta_{\mathbb{Z}[i]} = -4$ (equivalently the Vandermonde determinant $2s$) to be a **unit** modulo $m$, i.e., $\gcd(m, 2) = 1$.
- **Exact Verification:** On $m \in [2, 256]$, `has_root_of_minus_one(m)` returns `True` on **19 even moduli** (`2, 10, 26, 34, 50, 58, 74, 82, 106, 122, ...`). For every one of them, $\gcd(2s, m) = 2 > 1$, so the inverse map $a = (u+v)\cdot 2^{-1}, b = (u-v)\cdot (2s)^{-1}$ **does not exist** ($\mathbb{Z}[i]/(2k) \cong \mathbb{F}_2[\varepsilon]/(\varepsilon^2) \times (\mathbb{Z}/k\mathbb{Z})^2$ has a nilpotent radical at $2$!). `classical_pools()` avoided crashing only because it accidentally stepped over odd numbers `range(255, 2, -2)`.
- **Exact Rule (General Dedekind Order $\mathcal{O}_K$):** $\mathcal{O}_K/(m) \cong (\mathbb{Z}/m\mathbb{Z})^d$ iff $\gcd(m, \Delta_{\mathcal{O}_K}) = 1$ AND every prime $p \mid m$ splits completely in $K$.

### Catch B (`T2` Apples-to-Oranges Channel Benchmark & Unnecessary Exclusion of $p=3$ — Report §3)
- **Report Claim:** Eisenstein $\mathbb{Z}[\omega]$ costs `20 / 40 / 59 / 91` channels at `64 / 128 / 180 / 256` bits (appearing **worse** than Gaussian's `20 / 39 / 58 / 89` channels in §1), and *"The prime $3$ ... is left out of the product."*
- **Why This Is False Bedrock:**
  1. §1 benchmarked **composite-packed** Gaussian moduli ($\le 256$, 22 split composites + 18 inert composites), whereas §3 benchmarked **prime-only** Eisenstein moduli ($\le 251$, 25 split primes + 28 inert primes)! Comparing prime-only against prime-only, Eisenstein ALREADY beats Gaussian (`59 vs 61` at 180b, `91 vs 93` at 256b).
  2. Giving Eisenstein the **exact same composite-packed Buckmaster pool** ($\le 256$, coprime descending with $\gcd(2\rho+1, m)=1$ verified exhaustively on all $m \in [2, 256]$) yields **23 split composites totaling `160.88` bits** (`[247, 241, 229, 223, 217, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73, 67, 61, 43, 37]`) vs Gaussian's **22 split composites totaling `152.08` bits** (`+8.80` bits of extra split dynamic range!).
  3. **3-mul Karatsuba works EVEN when $3 \mid m$!** The identity $(a+b\omega)(c+d\omega) = (ac - bd) + ((a+b)(c+d) - ac - 2bd)\omega$ uses **zero divisions by $3$** and holds verbatim modulo $3, 9, 27, 243, 255, 256$ (verified `0` errors). Thus `255 = 3·5·17` and `243 = 3^5` are completely valid 3-channel inert moduli for $\mathbb{Z}[\omega]$!

| Bit Budget | Need (`log2`) | Gaussian Prime-Only | Eisenstein Prime-Only | Gaussian Composite (`<=256`) | **Eisenstein Composite (`<=256`)** | Verdict |
|---:|---:|---:|---:|---:|---:|---|
| 64 | `>73.0b` | 20ch | 20ch | `20ch (10s+0i)` | **`20ch (10s+0i)`** (higher product) | Tie (Eis margin+) |
| 128 | `>137.0b` | 40ch | 40ch | `39ch (18s+1i)` | **`38ch (19s+0i)`** | **Eisenstein wins (-1ch)** |
| 180 | `>189.0b` | 61ch | 59ch | `58ch (20s+6i)` | **`57ch (21s+5i)`** | **Eisenstein wins (-1ch)** |
| 256 | `>265.0b` | 93ch | 91ch | `89ch (19s+17i)` | **`88ch (20s+16i)`** | **Eisenstein wins (-1ch)** |

*(Note: Why does Eisenstein win in finite range $[1, 256]$ despite identical asymptotic Chebotarev density $1/2$? Because the split quadratic residue bias and prime-power packing favor $p \equiv 1 \pmod 3$: `7` splits in $\mathbb{Z}[\omega]$ (`7·31=217`, `7^2=49`, `13·19=247` — top composite `247 > 241`!) while `5` splits in $\mathbb{Z}[i]$, yielding `25` vs `24` split primes $\le 251$ and `+8.80b` more split composite capacity.)*

### Catch C (`T3` Global $\mathbb{Z}[1/2]$-Split vs Local Brauer Split & Abandoned $\mathrm{Cl}_{3,0}$ Inert Primes — Report §4)
- **Two Missed Algebraic Structure Theorems:**
  1. **$\mathrm{Cl}_{3,0}$ at $p \equiv 3 \pmod 4$ is NOT lost:** Report §4 abandons all `29/53` primes $p \equiv 3 \pmod 4$ because $-1$ is not a square. Yet at $p \equiv 3 \pmod 4$, $\mathrm{Cl}_{3,0}(\mathbb{F}_p) \cong M_2(\mathbb{F}_{p^2})$, so 3-GEMM complex Karatsuba over $M_2(\mathbb{F}_p)$ costs **$3 \times 8 = 24$ real mults vs 64 naive (`2.67×` speedup, verified `0` errors on $p \in \{3,7,11,251\}$)** — matching the exact Gaussian split/inert hybrid (`16` mults at $p\equiv 1 \pmod 4$, `24` mults at $p\equiv 3 \pmod 4$)!
  2. **Global $\mathbb{Z}[1/2]$-Split vs Local Brauer $\mathrm{Br}(\mathbb{F}_p)=0$ Split (East-Coast vs West-Coast Metric Signature Law!):**
     Report §4 noticed that `Cl_{2,0}` and `Cl_{0,6}` need **NO Lagrange witness** while `Cl_{0,2}` (quaternions) DOES, without identifying the governing invariant: **the Brauer class $[\mathrm{Cl}_{p,q}] \in \mathrm{Br}(\mathbb{Q})$!**
     - **Globally split over $\mathbb{Z}[1/2]$ (ONE fixed constant integer matrix for ALL odd primes & odd composites, ZERO witness lookup!):**
       - `Cl_{2,0}` $\to M_2(\mathbb{Z}[1/2])$
       - **`Cl_{2,1}` $\to M_2(\mathbb{Z}[1/2]) \times M_2(\mathbb{Z}[1/2])$:** Verified $8 \times 8$ basis $\det = 2^8 = 256 \implies$ **`4×` speedup across ALL `53/53` odd primes and all odd composites (vs `Cl_{3,0}`'s `24/53`!)**, ZERO Lagrange witness!
       - **`Cl_{3,1}` (Majorana `(-,+,+,+)`) $\to M_4(\mathbb{Z}[1/2])$:** Verified $16 \times 16$ basis $\det = 2^{16} = 65,536 \implies$ **`4×` speedup across ALL odd moduli**, ZERO Lagrange witness!
       - `Cl_{0,6}` $\to M_8(\mathbb{Z}[1/2])$, `Cl_{0,7}` $\to M_8 \times M_8$, `Cl_{0,8}` $\to M_{16}(\mathbb{Z}[1/2])$.
     - **Locally split ONLY over $\mathbb{F}_p$ (nontrivial Brauer class $[-1,-1] \in \mathrm{Br}(\mathbb{Q})$, requires $p$-dependent Hensel–CRT Lagrange witness $x^2+y^2\equiv -1$):**
       - `Cl_{0,2}` ($\mathbb{H}$ / Hurwitz $D_4$), `Cl_{0,4}` ($M_2(\mathbb{H})$), and **`Cl_{1,3}` (Dirac `(+,-,-,-)`, $M_2(\mathbb{H})$)**! Flipping the spacetime metric signature between `(+,-,-,-)` and `(-,+,+,+)` literally toggles whether the real Tensor-Core encoder needs a per-modulus Lagrange witness!

---

## 2. Recursive Why-Peel (`L0 -> L5`): Discovering the True Silicon Conservation Laws

- **L0 (Surface Observation in Report):** Commutative cyclotomics (`Z[zeta_5], Z[zeta_8], Z[zeta_12]`) give `4×` on sparse primes (`10–13/53`), while Clifford algebras give `2×` (`Cl_{0,2}`), `4×` (`Cl_{3,0}`), `8×` (`Cl_{0,6}`), `16×` (`Cl_{0,8}`) across dense odd primes.
- **L1 (Artin–Wedderburn Cost Formula):** Over $\mathbb{F}_p$, any finite-dimensional semisimple associative algebra decomposes as
  $$A \otimes \mathbb{F}_p \cong \prod_{j=1}^g M_{r_j}(\mathbb{F}_{p^{f_j}}), \qquad \sum_{j=1}^g r_j^2 f_j = d.$$
  With field multiplication cost $c(f_j)$ ($c(1)=1, c(2)=3$), the exact Tensor-Core MAC cost per $M \times K \times N$ algebraic GEMM is $\mathrm{Cost}_{\mathrm{AW}}(A, p) = \sum_{j=1}^g r_j^3 c(f_j)$ against naive $d^2$.
- **L2 (The Missing Silicon Wall — INT32 Accumulator Inner-Dimension Blowup `K_max`!):**
  Report §4 counts ONLY MACs (`512` vs `4096`) and NEVER checks the hardware `INT32` accumulator bound! Mapping an $(M \times K) \cdot (K \times N)$ algebraic GEMM into $M_r(\mathbb{F}_p)$ inflates the inner GEMM contraction dimension from $K$ to **$r \cdot K$**. For centered signed INT8 (`|x| <= 125`, $p \le 251$) and unsigned bytes (`[0, 250]`):
  $$K_{\max, s8}(r) = \left\lfloor \frac{2^{31}-1}{r \cdot 125^2} \right\rfloor = \left\lfloor \frac{137{,}438}{r} \right\rfloor, \qquad K_{\max, u8}(r) = \left\lfloor \frac{2^{31}-1}{r \cdot 250^2} \right\rfloor = \left\lfloor \frac{34{,}359}{r} \right\rfloor.$$

| Algebra $A$ | Dim $d$ | AW Factor(s) | Split Density $\delta$ ($\le 256$) | Speedup $S = d^2/\mathrm{Cost}$ | Inner Blowup $r$ | $K_{\max, s8}$ | $K_{\max, u8}$ | Product $S \cdot \delta$ | Product $S \cdot (K_{\max}/K_1)$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb{Z}[i]$ split | 2 | $\mathbb{F}_p^2$ | `24/53` (0.453) | `2.00×` | 1 | `137,438` | `34,359` | `~1` | `2.00` |
| $\mathbb{Z}[\omega]$ split | 2 | $\mathbb{F}_p^2$ | `25/53` (0.472) | `2.00×` | 1 | `137,438` | `34,359` | `~1` | `2.00` |
| $\mathbb{Z}[\zeta_8]$ full NTT | 4 | $\mathbb{F}_p^4$ | `10/53` (0.189) | `4.00×` | 1 | `137,438` | `34,359` | `~1` | `4.00` |
| Hurwitz $D_4$ / $\mathrm{Cl}_{0,2}$ | 4 | $M_2(\mathbb{F}_p)$ | `53/53` (odd) | `2.00×` | 2 | `68,719` | `17,179` | `2.00` | **`1.00`** |
| Majorana $\mathrm{Cl}_{3,1}$ / Dirac $\mathrm{Cl}_{1,3}$ | 16 | $M_4(\mathbb{F}_p)$ | `53/53` (odd) | `4.00×` | 4 | `34,359` | `8,589` | `4.00` | **`1.00`** |
| $\mathrm{Cl}_{0,6}$ (`Spin(6)`) | 64 | $M_8(\mathbb{F}_p)$ | `53/53` (odd) | `8.00×` | 8 | `17,179` | **`4,294`** | `8.00` | **`1.00`** |
| $\mathrm{Cl}_{0,8}$ (`Bott`) | 256 | $M_{16}(\mathbb{F}_p)$ | `53/53` (odd) | `16.00×` | 16 | **`8,589`** | **`2,147`** | `16.00` | **`1.00`** |
| **`Cl_{2,1}` (split center!)** | 8 | $M_2(\mathbb{F}_p)^2$ | **`53/53` (odd)** | **`4.00×`** | **2** | **`68,719`** | **`17,179`** | **`4.00`** | **`2.00` (`= g`!)** |
| **Coxeter $E_8$ ($\mathcal{O}_{E_8}$)** | 8 | $\mathrm{Zorn}(\mathbb{Z}/m)$ | **`54/54` (ALL $m\ge 2$!)** | `2.00×` | 4 (fused $4K$) | `34,359` | `8,589` | **`2.00` (incl. `256`!)** | `0.50` |

- **L3 (THE TWO DUAL SILICON CONSERVATION LAWS — TRUE `N2` BEDROCK!):**
  1. **Law I — Commutative Galois–Chebotarev Conservation Law:** For any Galois number field $K/\mathbb{Q}$ of degree $d$ (e.g. $\mathbb{Z}[i], \mathbb{Z}[\omega], \mathbb{Z}[\zeta_m]$), full NTT preserves $r=1$ (zero accumulator loss) and achieves linear speedup $S_{\mathrm{NTT}} = d$, **BUT** Chebotarev's density theorem forces the full-split prime density to be $\delta_{\mathrm{split}}(K) = 1/d$, obeying the exact tradeoff:
     $$S_{\mathrm{NTT}}(K) \cdot \delta_{\mathrm{split}}(K) = d \cdot \frac{1}{d} = 1.$$
     This is the structural reason $\mathbb{Z}[\zeta_8]$ has only `10/53` split primes (`66b` total INT8 range) and **cannot** cover even a 128-bit certificate without falling back to partial $f=2$ Karatsuba!
  2. **Law II — Non-Commutative Artin–Wedderburn–Accumulator Conservation Law:** For any central simple algebra $A \otimes \mathbb{F}_p \cong M_r(\mathbb{F}_p)$ ($d = r^2$), Wedderburn's finite-field theorem ($\mathrm{Br}(\mathbb{F}_p) = 0$) eliminates the Galois obstruction completely ($\delta_{\mathrm{split}} = 1$ on all odd moduli), **BUT** matrix contraction transfers the cost directly into the `INT32` accumulator:
     $$S_{\mathrm{AW}}(A) = r = \sqrt{d}, \qquad S_{\mathrm{AW}}(A) \cdot \frac{K_{\max}(A)}{K_{\max}(1)} = r \cdot \frac{1}{r} = 1.$$
     **Actionable Hardware Warning:** `Cl_{0,8}` (`16×` speedup) overflows `INT32` at $K = 2,148$ on unsigned byte lanes (`[0, 250]`), and even `Cl_{0,6}` overflows at $K = 4,295$! Signed centered residues (`[-(p-1)/2, (p-1)/2]`) buy **$4\times$ larger $K_{\max}$** (`17,179` for `Cl_{0,6}`, `8,589` for `Cl_{0,8}`) at zero extra MACs, and `K`-tiling is mandatory past that wall!
  3. **Law III — The Split-Center Semisimple Multiplier:** For a $\mathbb{Q}$-split semisimple algebra $\prod_{j=1}^g M_r(\mathbb{F}_p)$ ($d = g r^2$, e.g. $\mathrm{Cl}_{2,1} \cong M_2 \times M_2$ or $\mathrm{Cl}_{0,7} \cong M_8 \times M_8$), BOTH $\delta_{\mathrm{split}} = 1$ (all odd moduli, zero witness) AND $S \cdot (K_{\max}/K_{\max}(1)) = g > 1$ hold simultaneously!

- **L4–L5 (THE COHOMOLOGY & RAMIFICATION LADDER AT $p = 2$: WHY ONLY COXETER $E_8$ UNLOCKS FREE `m = 256` HARDWARE WRAPAROUND!):**
  Why did EVERY order in `U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` fail to split at $p = 2$ (or $p = 3$), locking out `m = 256 = 2^8` (`uint8 & 0xFF`, zero Barrett/Montgomery reduction)?
  - **Dimension 2 (Definite Quadratic $\mathbb{Z}[i], \mathbb{Z}[\omega]$):** Minkowski's discriminant bound $|\Delta_K| > 1$ forbids unramified extensions of $\mathbb{Q}$ $\implies$ $\ge 1$ finite ramified prime (best: $p=3$ for $\mathbb{Z}[\omega]$, $p=2$ for $\mathbb{Z}[i]$).
  - **Dimension 4 (Definite Quaternions — Lipschitz $\mathbb{H}(\mathbb{Z})$ & Hurwitz $\mathcal{O}_{D_4}$):** Global **Hilbert reciprocity** in the Brauer group,
    $$0 \to \mathrm{Br}(\mathbb{Q}) \to \bigoplus_v \mathrm{Br}(\mathbb{Q}_v) \xrightarrow{\sum \mathrm{inv}_v} \mathbb{Q}/\mathbb{Z} \to 0,$$
    forces any quaternion algebra ramified at $v = \infty$ ($\mathrm{inv}_\infty = 1/2$) to ramify at an **odd number ($\ge 1$) of finite primes**! The absolute minimum is $p = 2$ (Hurwitz $\mathcal{O}_{D_4}$). Live verification of mod-2 nilpotents confirms the exact hierarchy:
    - Lipschitz $\mathbb{H}(\mathbb{Z})/(2)$: **8/16** elements have $x^2 = 0$ (2-sided radical of size 8, quotient $\mathbb{F}_2$ — wildly ramified).
    - Hurwitz $\mathcal{O}_{D_4}/(2)$: **4/16** elements have $x^2 = 0$ (2-sided radical of size 4, quotient $\mathbb{F}_4$ — still ramified at $p=2$!).
  - **Dimension 8 (Definite Non-Associative Octonions — Coxeter $\mathcal{O}_{E_8}$):** Octonion algebras over $\mathbb{Q}$ are classified not by $\mathrm{Br}(\mathbb{Q})$ but by the non-abelian Galois cohomology set **$H^1(\mathbb{Q}, G_2)$** (equivalently 3-fold Pfister quadratic forms). Over EVERY finite completion $\mathbb{Q}_p$ (including $\mathbb{Q}_2$!), every 8D quadratic form is isotropic and the unique 3-fold Pfister form is split hyperbolic: **$H^1(\mathbb{Q}_p, G_2) = \{1\}$ for ALL finite primes $p$!** There is **ZERO reciprocity obstruction**! Combined with Milnor–Serre's theorem that positive-definite even unimodular lattices exist iff $8 \mid d$, Coxeter's $\mathcal{O}_{E_8}$ is the **UNIQUE** positive-definite normed composition order over $\mathbb{Z}$ with **ZERO ramified finite primes**:
    - Verified live: $\mathcal{O}_{E_8}/(2) \cong \mathrm{Zorn}(\mathbb{F}_2)$ is **SIMPLE** (`0` nonzero two-sided ideals, `136/256 = 2^7 + 2^3` norm-0 elements, Arf invariant `0`), and Artin–Hensel–Peirce lifting (`e <- 3e^2 - 2e^3 mod 2^k`) gives `64/64` exact basis-product isomorphism $\mathcal{O}_{E_8}/(m) \cong \mathrm{Zorn}(\mathbb{Z}/m\mathbb{Z})$ for **ALL $m \ge 2$ including $m = 256, 65536, 2^{32}$**!
    - Its Tensor-Core realization is **8 fused $4K$-dot GEMMs = `32 MKN` (`2.00×` vs `64` naive, $K_{\max, s8} = 34,359$)** — trading a $2\times$ non-associativity factor in $S \cdot (K_{\max}/K_1) = 1/2$ for **100% modulus coverage (`40/40` Buckmaster `REAL_MODULI`, `291.86b`, free `& 0xFF` wraparound)** and **$16\times$ $E_8$ lattice packing density**!

---

## 3. 5-Lens Forward Unlock Horizon (`U-1..U-5`)

- **`U-1` (Immediate Swarm S Fix — Composite Eisenstein + `Cl_{3,0}` Inert + `Cl_{2,1}`/`Cl_{3,1}`):** Patch `algebraic_orders_rns_engine.py` & `U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` to (a) separate `is_gaussian_split(m)` (`m % 2 == 1`) from `has_root_of_minus_one(m)`, (b) add composite-packed Eisenstein (`20/38/57/88ch` beating Gaussian at `128/180/256b`, retaining `3|m` Karatsuba for `243, 255`), (c) add `Cl_{3,0}` inert $M_2(\mathbb{F}_{p^2})$ Karatsuba (`24` vs `64 = 2.67×`), and (d) add witness-free $\mathbb{Z}[1/2]$-split `Cl_{2,1}` ($\det = 2^8$) and Majorana `Cl_{3,1}` ($\det = 2^{16}$).
- **`U-2` (Formalize the Dual Conservation Laws + `K_max` Bounds in Pure-`Init` Lean):** Add `S_AW * r = d` / `K_max` overflow threshold lemmas, `Cl_{3,1}` & `Cl_{2,1}` witness-free integer homomorphisms, and Eisenstein composite dominance (`57 < 58`, `38 < 39`, `88 < 89`) into `AlgebraicOrderRns.lean` (Swarm S) and the Hilbert-reciprocity vs $H^1(\mathbb{Q}_p, G_2) = 1$ / `O_{E8}/(2)` simplicity witness into `ZornOctonionSilicon.lean` (Swarm W).
- **`U-3` (GPU Kernel `SM_86` Upgrade for Swarm V & `Moissanite-Labs/kernels#123/#126`):** Enforce **signed centered INT8 residues `[-(p-1)/2, +(p-1)/2]`** on every $M_r(\mathbb{F}_p)$ Clifford/Hurwitz/Zorn Tensor-Core kernel (buying `4×` wider $K_{\max}$ for free!), benchmark witness-free Majorana `Cl_{3,1}` and `Cl_{2,1}` alongside Dirac `Cl_{1,3}`, and benchmark free-wraparound `O_{E_8} \bmod 256` (`8` fused `4K` GEMMs, zero `% p` reduction!).
- **`U-4` (Signed-Integer `SymmetricOzakiSchur.jl` + Exact Stage-13 Synergy):** Combine the signed centered INT8 residue rule with Swarm S's Stage-13 `6×17`-bit symmetric Ozaki (`21` vs `36` launches) after fixing `SymmetricOzakiSchur.jl:86` to accept `AbstractMatrix{<:Integer}` instead of `Float64`.
- **`U-5` (Higher-Dimensional Even-Unimodular Silicon Frontier — Leech $\Lambda_{24}$ vs $\mathrm{Cl}_{0,8}$):** Since non-associative composition algebras stop at dimension 8 (Hurwitz's 1898 theorem: $d \in \{1,2,4,8\}$), **$\mathcal{O}_{E_8}$ is the UNIQUE unramified positive-definite normed algebra over $\mathbb{Z}$ in ALL of mathematics!** Beyond $d = 8$, the optimal unramified-at-2 silicon lattice is Leech $\Lambda_{24}$ (quantization/VQ, no multiplicative algebra) paired with split-center Clifford algebras $\mathrm{Cl}_{2,1}, \mathrm{Cl}_{3,1}, \mathrm{Cl}_{0,7}$ for exact multiplicative RNS!

---

## 4. Delta Re-Audit of Updated Report (`U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` `6de8d2468f19`, `209L`, stdout `ad5a6e2bd5bd`)

### Closed Since Initial Peel (`7ab0d019` -> `6de8d246`)
- **Composite Eisenstein (`Catch B`) CLOSED:** §3 now computes the exact composite-packed INT8 Eisenstein table (`90/128/180/204b` = **`27/38/57/66ch`** vs Gaussian **`28/39/58/68ch`**, `160.88b` vs `152.08b` = `+8.80b` split gain) and explicitly documents that 3-mul Karatsuba stays exact on multiples of `3` in the inert complement.
- **Full Odd-Composite Hensel-CRT + Dirac/Bott Range ADDED:** §4 now certifies Hensel witnesses across ALL `127` odd moduli `3..255` (`53` primes + `74` composites), `40`-modulus odd pool (`289.93b`, `13/18/25/29` blocks), Dirac `Cl_{1,3}` (`64/256 = 4×`), `Cl_{0,8}` (`4096/65536 = 16×`), `2^{3k}·2^k = 2^{4k}`, and `5.06×` odd-prime Clifford range vs `Z[zeta_8]` (`333.88b / 66.00b`).

### Remaining T1–T4 False Bedrocks Still Present in `6de8d246`
1. **`T1` Ramification-vs-Splitting Conflation (§1, L10 — STILL UNFIXED):** Still states *"A modulus carries a root of $-1$ exactly when its prime factors congruent to $3 \pmod 4$ are absent and the factor $2$ occurs at most once."* That characterizes root existence, NOT étale RNS splitting $\mathbb{Z}[i]/(m) \cong (\mathbb{Z}/m\mathbb{Z})^2$, which strictly requires $\gcd(m, 2) = 1$ (19 even moduli $\le 256$ satisfy `has_root_of_minus_one` yet have $\gcd(2s, m) = 2$ and fail to split).
2. **`T1` NEW FALSEHOOD — Hurwitz Mod-2 Residue Ring vs Maximal-Ideal Quotient (§2, L64):** Line 64 claims: *"In doubled coordinates $w=(1,1,1,1)$ satisfies $w^2-w+1=0$. The polynomial $x^2-x+1$ has no root in $\mathbb{F}_2$, so the residue ring is the field of 4 elements."* **FALSE!** The **residue ring** $\mathcal{O}_{D_4}/(2)$ has **16 elements**, NOT 4! Because $(2) = \mathfrak{p}^2$ with $\mathfrak{p} = (1+i)\mathcal{O}_{D_4}$ (ramification index $e=2$), $\mathcal{O}_{D_4}/(2)$ has a **4-element 2-sided nilpotent radical $\mathfrak{p}/(2)$** (`4/16` elements with $x^2 = 0$, nilpotency index 2), and ONLY the quotient $\mathcal{O}_{D_4}/\mathfrak{p} \cong (\mathcal{O}_{D_4}/(2))/(\mathfrak{p}/(2))$ is $\mathbb{F}_4$! Confusing $\mathcal{O}_{D_4}/(2)$ with $\mathbb{F}_4$ hides why Hurwitz $D_4$ STILL ramifies at $p=2$ (excluding `m=256`), whereas Coxeter $\mathcal{O}_{E_8}/(2) \cong \mathrm{Zorn}(\mathbb{F}_2)$ is **unramified and simple** (`0` nilpotent ideals, `m=256` valid via $H^1(\mathbb{Q}_2, G_2) = 1$).
3. **`T3` Missing `Cl_{3,0}` Inert Karatsuba & Witness-Free $\mathbb{Z}[1/2]$-Split Signatures (§4):** Still abandons the `29/53` primes $p \equiv 3 \pmod 4$ for `Cl_{3,0}` (missing `24/64 = 2.67×` $M_2(\mathbb{F}_{p^2})$ Karatsuba) and omits the Brauer-class split between witness-free `Cl_{2,1}` (`M_2 \times M_2`, $\det=2^8$) / Majorana `Cl_{3,1}` (`M_4(\mathbb{Z}[1/2])`, $\det=2^{16}$) vs Lagrange-witness Dirac `Cl_{1,3}` (`M_2(\mathbb{H})`).
4. **`T4` Missing Dual Silicon Conservation Laws & `INT32` `K_max` Wall (§4–§5):** Still reports `8×`/`16×` MAC counts for `Cl_{0,6}`/`Cl_{0,8}` without the exact hardware conservation law $S_{\mathrm{AW}} \cdot (K_{\max}/K_1) = 1$ (unsigned byte `Cl_{0,8}` overflows `INT32` at $K = 2{,}148$; `Cl_{0,6}` at $K = 4{,}295$; signed centered residues `[-(p-1)/2, (p-1)/2]` give `4×` wider $K_{\max}$ at zero extra MACs).

### Final Closure Verification (`00606100e9ec`, `247L`)
- **BOTH `T1` Catches CLOSED EXACTLY in `00606100e9ec`:** §1 L10 now explicitly separates root existence from `is_gaussian_split` (`gcd(2s, m) = 2` on all 19 ramified even moduli `2..250`), §2 L66 now explicitly records `hurwitz_mod2 order=16 sq0=4 radical=4 nil_index=2 quotient=F4` (exact 16-element residue ring with 4-element 2-sided nilpotent radical vs quotient $\mathbb{F}_4$), and §3 adds the exact composite Eisenstein-vs-Gaussian table (`20/38/57/88` vs `20/39/58/89`). Remaining `T3`/`T4` items (`Cl_{2,1}`/`Cl_{3,1}`, Dual Conservation Laws, `K_max` wall) are promoted into Swarm Z (`SiliconConservationLaws.lean`).


