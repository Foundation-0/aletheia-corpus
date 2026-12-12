# Wave 4A — `aska-physical/funi-frame` Exact-$\mathbb{Q}$ & C11 `__int128` Datacenter Funicular Shell Certifier

You are an autonomous frontier structural-mechanics & exact-verification engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-27).

## Mission
Clone `https://github.com/aska-physical/funi-frame.git` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4a-funi-frame` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

1. **Full Repository, Branch & Issue Excavation (`SOP-9`):**
   - Inspect ALL remote branches, open issues (`gh issue list -R aska-physical/funi-frame`), open PRs (`gh pr list -R aska-physical/funi-frame`), and every existing file/calc/test in `funi-frame`.
2. **Exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`) Multi-Mode Shell & Frame Certifier (branch `feat/exact-shell-envelope-cert` off `main`):**
   - Build a rigorous, zero-floating-point exact-rational study & certifier advancing the highest-leverage open structural/thermal/geometric issues in `funi-frame` (orthogonal to any open PR!):
     - Full funicular shell thrust-line & membrane-vs-bending equilibrium under symmetric AND asymmetric (half-span snow/wind/equipment-rack) loads,
     - Exact rational buckling / snap-through / column-base tie-thrust / foundation horizontal reaction & lateral seismic-drift envelope,
     - Exact minimal integer/rational counterexamples showing where uniform-load-only or Euler-only screening gives a false PASS while an asymmetric, snap-through, tie-tension, or drift-compatibility mode FAILS!
     - Sharp rational switchover brackets separating governing failure modes, honestly noting all unverified physical/material/connection scope.
3. **`SOP-27` Recursive "Why?" Peeling:**
   - Peel Layer 1 → Bedrock on the governing shell/frame failure-mode switches (exact algebraic invariant linking shell rise-to-span $f/L$, asymmetric load ratio, tie stiffness, and snap-through / bending transition; stop at mechanical bedrock, zero metaphysics).
4. **Independent Standalone C11 `__int128` Verifier & `>=100`-Mutant R5 Adversarial Suite:**
   - Independent zero-shared-code standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked including intermediate products, `ASan+UBSan` clean!).
   - Both Python (`int`/`Fraction`) and C11 verifiers accept all valid certificates and reject `>=100` (`100%`) distinct structural/numerical/boundary/overflow mutants across `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s!), with `3×` byte-identical stdout and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene
- Commit cleanly on `feat/exact-shell-envelope-cert` off `main` (NO pushes or remote PRs).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets, ZERO fabricated physical test measurements.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4A_FUNI_FRAME_DEC11.md` with checkout path, branch, commit SHA, exact governing switchovers & counterexamples, Python+C11 mutant counts, `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest.
