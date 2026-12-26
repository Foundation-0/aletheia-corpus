# Build & Self-Publish `aska-physical/optics-fresnel-stokes-mueller-certs` (Exact Stokes–Mueller–Jones Purity, Cloude Realizability Obstruction, Fresnel/Brewster Energy Conservation & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/optics-fresnel-stokes-mueller-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/optics-fresnel-stokes-mueller-certs`.

## Mathematical & Optical Physics Core (Zero-Shared-Code Exact Rational/Gaussian-Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / Gaussian-rational $\mathbb{Q}(i)$ algebraic certificates and physical-realizability obstructions for **polarized optics, Mueller–Stokes calculus, and Fresnel interfaces**:
1. **Exact Stokes Light-Cone & Jones-to-Mueller Purity Certificates:**
   - Represent polarization states via exact rational Stokes 4-vectors $S = (S_0, S_1, S_2, S_3) \in \mathbb{Q}^4$ certifying the exact **Lorentz light-cone realizability inequality** $S_0 \ge 0 \land S_0^2 \ge S_1^2 + S_2^2 + S_3^2$ (equality iff pure/fully polarized!).
   - For exact rational/Gaussian-rational $2\times 2$ Jones matrices $J \in \mathbb{Q}(i)^{2\times 2}$ (linear polarizers, half-wave plates, quarter-wave plates, rotators, diattenuators at exact Pythagorean angles $\cos\theta, \sin\theta \in \mathbb{Q}$!), construct exact $4\times 4$ Mueller matrices via $M_{ab} = \frac{1}{2}\operatorname{tr}(\sigma_a J \sigma_b J^\dagger)$ and certify:
     - Exact **Jones–Mueller homomorphism** $M(J_2 J_1) = M(J_2) M(J_1)$ (`0` residual!),
     - Exact **Gil–Bernabeu purity identity** $\operatorname{tr}(M^\top M) = 4 M_{00}^2$ for EVERY non-depolarizing Mueller–Jones element vs strict inequality $\operatorname{tr}(M^\top M) < 4 M_{00}^2$ for convex-combination depolarizers,
     - Exact **Malus's Law** ($I = I_0 \cos^2\theta$) and **three-polarizer cascade** ($0^\circ \to 45^\circ \to 90^\circ$ transmitting exact `1/8` of unpolarized intensity vs `0` for crossed $0^\circ \to 90^\circ$!).
   - **Exact Cloude Coherency Obstruction (Unphysical Mueller Matrix Witness):** Construct explicit $4\times 4$ matrices $M$ that satisfy naive gain bounds ($M_{00} \le 1$, $\operatorname{tr}(M^\top M) \le 4 M_{00}^2$) YET violate **Cloude's Hermitian coherency PSD condition** $H(M) \succeq 0$ (negative Sylvester principal minor in exact $\mathbb{Q}$!) and produce an explicit over-polarized output Stokes vector with $S_0'^2 < S_1'^2 + S_2'^2 + S_3'^2$!
2. **Exact Fresnel Reflection/Transmission Conservation, Brewster Zero & TIR Obstruction:**
   - Construct exact rational Snell-law triples $(n_1, n_2, \sin\theta_i, \cos\theta_i, \sin\theta_t, \cos\theta_t) \in \mathbb{Q}^6$ satisfying $n_1 \sin\theta_i = n_2 \sin\theta_t$ and $\sin^2 + \cos^2 = 1$ (ZERO trig floats!):
     - Certify exact **Fresnel energy conservation** $R_s + T_s = 1$ and $R_p + T_p = 1$ with exact `0` rational residual across normal, oblique, and dense-to-rare interfaces!
     - Certify exact **Brewster's Angle Theorem**: whenever $n_1 \cos\theta_t = n_2 \cos\theta_i$ (equivalently $\theta_i + \theta_t = \pi/2$, exact rational Pythagorean pairs $(n_1, n_2)$!), prove $r_p = 0, R_p = 0, T_p = 1$ identically while $R_s > 0$!
     - Certify exact **Total Internal Reflection (TIR) critical-angle obstruction**: when $n_1 > n_2$ and $n_1^2 \sin^2\theta_i > n_2^2$, prove $\cos^2\theta_t < 0$ (no real refracted ray) and exact unimodular reflection $|r_s|^2 = |r_p|^2 = 1$ in $\mathbb{Q}(i)$ with nonzero Fresnel phase shift!
3. **Exact Binary32 / Binary64 Over-Polarization Drift Witness:**
   - Exhibit explicit near-pure Stokes cascades in binary32 where rounding yields spurious unphysical degree-of-polarization $\mathrm{DoP}^2 > 1$ ($S_0^2 - S_1^2 - S_2^2 - S_3^2 < 0$, causing `NaN` in $\sqrt{1 - \mathrm{DoP}^2}$!) while exact $\mathbb{Q}$ / integer-scaled Mueller composition preserves $S_0^2 - (S_1^2 + S_2^2 + S_3^2) \ge 0$ identically!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched $4\times 4$ Mueller-matrix × Stokes-vector optical-train cascades & Lorentz light-cone margin $S_0^2 - S_1^2 - S_2^2 - S_3^2$ verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched $4\times 4$ Mueller–Mueller composition & Gil–Bernabeu purity defect $4 M_{00}^2 - \operatorname{tr}(M^\top M)$ checking (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/optics-fresnel-stokes-mueller-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/optics-fresnel-stokes-mueller-certs` (`gh repo create aska-physical/optics-fresnel-stokes-mueller-certs --public --description "Exact rational, Stokes-Mueller-Jones purity, Cloude realizability, Fresnel/Brewster, and AVX-512F optics certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8W_OPTICS_FRESNEL_STOKES_MUELLER_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
