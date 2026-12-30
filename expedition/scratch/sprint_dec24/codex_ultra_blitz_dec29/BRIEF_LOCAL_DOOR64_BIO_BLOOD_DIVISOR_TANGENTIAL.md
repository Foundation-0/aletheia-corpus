# Door 64 — Tangential Aperture Frontier Triad: Exact High-Dimensional Divisor Bounds (`Ben-Aroya–Ta-Shma` & Scaled Kannan), Abstract-Interpretation IR Verification (`anomalyco/blood`) for Non-Lean Tensor/Continuum Invariants, and Computational Biology Portal Audit (`bioRxiv 2026.05.12.724527v2`)

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT run `lake build` or `leanchecker` here (any Lean 4 companion file must be written cleanly as pure-`Init` `uncompiled_source` for later compilation).
- **Exact-Operator & Honest Accounting (Laws 2, 3, 4, 5):** Never smuggle vocabulary across domains. Strip every portal to its exact mathematical operator (Stage A -> B), verify exact theorems in `int`/`fractions.Fraction`/`SymPy` with zero float trust, verify empirical/algorithmic claims against matched nulls and mutation suites, and tag every result `N0` / `N1` / `OBSTRUCTION` / `UNREACHABLE` (if a web portal returns a paywall/CAPTCHA/403 — NEVER bypass CAPTCHAs or anti-bot gates; record exact HTTP status and pivot cleanly to the reachable pillars!).
- **R4 Parity & Zero Bare Asserts:** Every verification script must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `0` bare `assert`s and a negative mutation suite proving tampered witnesses fail.

---

## Mission: Three Orthogonal High-Payoff Portals (`SOP-28` Tangential Aperture)

### Pillar A — Exact High-Dimensional Divisor Bounds (`kolinhuang0427/open-math-results` `ben-aroya-ta-shma-toc2013` + `math.hawaii.edu/~bjoern/scaled-kannan.pdf`)
1. **Portal Excavation (Full Primary Text):**
   - Inspect live (or via `curl`/`git clone --depth 1` into a local subdirectory `sources/`, never `/tmp`) BOTH:
     - `https://github.com/kolinhuang0427/open-math-results` (specifically `targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound` and sibling targets!)
     - `https://math.hawaii.edu/~bjoern/scaled-kannan.pdf` (Bjoern Kjos-Hanssen / Scaled Kannan / lattice-basis / complexity theorem — extract exact theorem statements, parameters, and open gaps).
2. **Exact-Operator Pushing (`N1` Target):**
   - For the **high-dimensional divisor bound** (Ben-Aroya & Ta-Shma, *Theory of Computing* 2013, v009a005 — counting integer lattice points / divisors in high-dimensional boxes / norm-bounded ideals / multiplicative number theory bounds used in explicit extractors & coding theory):
     - Reproduce every published/repo bound in exact rational / interval arithmetic (`Fraction` + exact integer primes/binomials).
     - Test whether sharper **exact Rankin-trick / saddle-point / convex-LP / finite-prime-cutoff exact rational certificates** strictly tighten the explicit constants or exponent for the open target ranges in `kolinhuang0427/open-math-results`, OR prove an exact tightness obstruction (exact extremal integer/divisor witnesses matching the upper bound asymptotically or finitely)!
   - For **`scaled-kannan.pdf`**: extract the exact theorem, check its quantitative constants/bounds via exact arithmetic, test exact-operator connections to shortest-vector/covering-radius/Cohn–Elkies/lattice-packing bounds, and check if any explicit constant or finite-dimension base case can be sharpened or certified.

### Pillar B — Abstract-Interpretation IR Verifier (`anomalyco/blood`) for Non-Lean Tensor, Dynamical, and Continuum Invariants
1. **Portal Excavation:**
   - Fetch/clone `https://github.com/anomalyco/blood` (shallow clone in `sources/blood`, checking branches and open PRs too!). Excavate its actual IR, type/effect system, algebraic effects, linear/affine/region discipline, and abstract-interpretation / verification passes (do NOT guess from the name — read the real source code!).
2. **Exact-Operator Synthesis & Prototype Verifier (`N1` Target):**
   - Build a self-contained, exact-rational **Abstract-Interpretation IR Verifier** (`tensor_continuum_absint.py`) inspired by the exact structural mechanisms extracted from `anomalyco/blood` (and clearly noting any gap where `blood` lacks a feature), targeting mathematical structures notoriously awkward in dependent type theory (Lean 4) yet critical to neural networks, tensor kernels, and continuum physics:
     1. **Exact Rational Zonotope / Affine-Form + Interval-Newton Enclosure Domain** (pure `fractions.Fraction`, zero floating-point rounding unsoundness!) for certifying:
        - Exact unit-sphere / $S^2$ / $S^3$ norm-preservation & Lipschitz contraction envelopes on `LLG` / `BAOAB` / Cayley-retraction discrete dynamical steps,
        - Exact **algebraic effect / aliasing / conservation-law tracking** (inspired by `blood`'s effect/ownership discipline): statically proving zero NaN/Inf, exact mass/energy/norm invariant preservation, and causal non-interference across tensor-IR graphs,
        - Exact **continuum PDE/ODE flux & horizon positivity invariants** (e.g., certifying strict sign/bound enclosures of metric functions $f(r)$ and curvature invariants on rational intervals without floating-point trust!).
     2. Prove soundness of the abstract-interpretation lattice transfer functions (Galois connection $\gamma(\alpha(S)) \supseteq S$, monotone join/meet, sound widening/narrowing) via BOTH an exact Python property/mutation suite AND a clean pure-`Init` Lean 4 `uncompiled_source` module `RationalAbsIntSoundness.lean` (`0 sorry`, `0 axiom`) certifying soundness of the rational interval & affine-form transfer operators!

### Pillar C — Computational Biology Portal Audit (`bioRxiv 2026.05.12.724527v2`)
1. **Strict Zero-CAPTCHA Access Check:**
   - Attempt a single clean HTTP GET of `https://www.biorxiv.org/content/10.64898/2026.05.12.724527v2.full.pdf` and its abstract/HTML metadata page (`https://www.biorxiv.org/content/10.64898/2026.05.12.724527v2` or EuropePMC/bioRxiv API `https://api.biorxiv.org/details/biorxiv/10.64898/2026.05.12.724527`).
   - **CRITICAL RULE:** If bioRxiv returns a Cloudflare/anti-bot/CAPTCHA challenge or 403, STOP immediately on that URL (NEVER bypass anti-bot gates!), log the exact HTTP status & reachable metadata (if any via the official public JSON API `api.biorxiv.org`), and invest the full remaining compute budget into deepening Pillars A & B!
   - If the full paper IS cleanly accessible via the official API/PDF without any bot challenge: excavate its exact biological/mathematical mechanism (Stage A -> B operator extraction), verify its quantitative claims or model equations independently via exact/numerical checks + matched nulls, and check exact-operator transfers to our physics/coding/inference pillars (zero vocabulary smuggling!).

---

## Deliverables (write ALL inside current working directory)
1. `DOOR64_TANGENTIAL_PORTALS_REPORT.md` — concise, rigorous report covering all three pillars with exact `N0`/`N1`/`OBSTRUCTION`/`BLOCKED_ANTIBOT` verdicts, exact operator extractions, tables, and `file:line` pointers.
2. Exact verifiers & implementation:
   - `verify_divisor_kannan_exact.py` (exact-rational divisor bound certificates, sharpest constants, extremal witnesses + mutation suite)
   - `tensor_continuum_absint.py` (zero-float exact-`Fraction` abstract-interpretation IR verifier + real verification benchmarks on `LLG`/`BAOAB` Cayley steps, tensor-graph effect/conservation checks, and continuum metric-positivity enclosures + mutation suite)
   - `verify_biorxiv_audit.py` (if accessible; otherwise clean API-only receipt)
   - `run_r4_all.py` -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
3. `RationalAbsIntSoundness.lean` (`uncompiled_source`, pure-`Init` Lean 4.37.1, `0 sorry`, `0 axiom`).
4. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`; exclude raw cloned third-party `sources/` trees from `SHA256SUMS` or keep only our clean scripts/results/receipts).
