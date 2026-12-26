# Wave 3U — `aska-physical/funi-floors` Exact-Rational & C11 Multi-Mode Structural Certifier (Issues `#1`, `#2`, `#7`)

You are an autonomous frontier structural-mechanics & exact-verification engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-27).

## Mission
Clone `https://github.com/aska-physical/funi-floors.git` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3u-funi-floors` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

1. **Full Repository & Branch/Issue Excavation (`SOP-9`):**
   - Inspect ALL remote branches (`git branch -a`), git history, existing code/tests/studies, and read open issues `#1`, `#2`, `#3`, and `#7` (`gh issue view <N> -R aska-physical/funi-floors`) completely before writing code.
2. **Exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) Multi-Mode Solver & Certifier (`feat/checkerboard-seismic-cert` branch off `main`):**
   - Directly address **Issues `#1`, `#2`, and `#7`** with ZERO float64 smuggling — every governing inequality, equilibrium check, thrust line, shear-key transfer, MEP-web diagonal bracing force, carbon end-interlock bearing/pull-out envelope, and seismic diaphragm chord-shear + ACI 318 §18.14.5 2.0% story-drift punching compatibility check MUST be formulated in exact rational / integer arithmetic (`Fraction` / `int`, exact squared inequalities for any radicals!).
   - Specifically build & certify:
     - **(a) Asymmetric Half-Span Checkerboard Live-Load (`15 kPa / 0 kPa`) Funicular Arch Thrust-Line Eccentricity & Bending Solver (`#1`, `#7`):** Compute exact thrust-line offset $e(x)$, kern-limit exceedance / tensile-zone onset, exact rational critical asymmetric load ratio $q_{\text{crit}} / g$ where the symmetric-only check passes while the asymmetric checkerboard load violates kern / bending / inter-cassette shear-key limits, and minimal integer counterexamples to uniform-load-only checking!
     - **(b) Inter-Cassette Shear-Key, MEP-Web Diagonal Bracing & Carbon End-Interlock Exact Force Envelopes (`#1`, `#3`, `#7`):** Exact equilibrium and bearing/shear/pull-out rational brackets across the actual panel geometry defined in the repo (honestly stating all material/constitutive assumptions and what physical anchor/panel tests remain open per `#3`–`#6`!).
     - **(c) Seismic Diaphragm In-Plane Chord Shear & ACI 318 §18.14.5 2.0% Story-Drift Punching Compatibility Certifier (`#2`):** Exact rational formulation of gravity shear ratio $v_g / (\phi v_c)$ vs drift compatibility threshold at `2.0%` story drift (`0.02`), chord shear/tension envelope, and sharp rational switchover brackets isolating which mode governs first!
3. **`SOP-27` Recursive "Why?" Peeling (Zero Metaphysics):**
   - Peel Layer 1 → Bedrock on the governing failure-mode switches (why asymmetric half-span loading breaks funicularity at exact rational threshold $e/h$ while uniform loading stays purely compressive; exact algebraic invariant tying funicular rise-to-span $f/L$, dead-to-live ratio $g/q$, and shear-key transfer demand; exact bedrock equilibrium/kinematic limit).
4. **Independent Zero-Shared-Code C11 `__int128` Verifier & R5 Mutation Suite:**
   - Write an independent standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked including intermediate products, `ASan+UBSan` clean!) verifying the JSON/exact-integer certificates from scratch without sharing Python code.
   - Write a `>=50`-mutant R5 adversarial mutation suite where BOTH the Python verifier and C11 verifier accept all valid certificates and reject `100%` (`50+/50+`) of structural/numerical/boundary mutants.
   - Verify ALL existing repo tests + new tests pass cleanly across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s!), with `3×` byte-identical stdout!
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene (Direct PR Ready!)
- Commit cleanly on branch `feat/checkerboard-seismic-cert` off `main` (do NOT push or open PR — another publisher handles GitHub pushes).
- ZERO internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave 3*`, `#7xxx`), ZERO host home paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/vendor names, ZERO secrets, ZERO bare `assert`s, ZERO fabricated physical test measurements (mark physical hinge/anchor/fire/mould items `#3–#6` honestly as untested physical scope!).
- Write a concise (`<=30`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3U_FUNI_FLOORS_DEC11.md` with checkout path, branch, commit SHA, exact critical ratios & minimal counterexamples, mutant kill counts (Python + C11), `ASan/UBSan` + `-Werror`, `3×` determinism, peak RSS, and `SHA256SUMS` count/digest.
