# Stage-1 Frontier Discovery: Exact Competing Branch Above rho = 1.37 in `mgpai22/math` `groemer-disks`

Working directory: `$HOME/Projects/expedition`
Read-only portal tree: `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/groemer-disks/`

## Open Frontier Question (`math-sprint/PROGRESS.md` Snapshot 13, line 328)
Shishir Pai's `groemer-disks/branch` proves the unrestricted minimum for planar unit-separation disks through `rho = 1.37` (where for exceptional sizes above `R = (1+sqrt(3))/2 ≈ 1.366025`, single 120-degree corner deletions from `n+1` optimal Groemer packings are the unique minimizers), and `groemer-disks/lattice` gives the exact formula under the full packing lattice hypothesis through `G = sqrt(3)/(2*(1+sqrt(3)-sqrt(7))) ≈ 10.03511537`.
`PROGRESS.md` explicitly notes: **"The unrestricted range above 1.37 and the general parameter problem remain unresolved here."**

## Goal (Pure Exact Arithmetic — Stdlib Only, ZERO Floats in Proofs!)
1. Inspect `math-sprint/results/groemer-disks/branch/README.md`, `branch/REVIEW.md`, `critical/README.md`, and `lattice/README.md` (plus any exact Python witness/formula scripts in `branch/`, `critical/`, `lattice/`).
2. Extract the EXACT closed-form hull-area objective `A(rho) = pi*rho^2 + 2*sqrt(3)*(n-1) + (2*rho - sqrt(3))*P_inner + ...` (using exact `Q(sqrt(3), sqrt(7))` arithmetic!) for competing candidate packings as `rho` increases above `R = (1+sqrt(3))/2`:
   - (a) Optimal Groemer packing of `n` disks (0 corner deletions)
   - (b) Single 120-degree corner deletion from `n+1` (beats Groemer at exceptional sizes for `rho > R`)
   - (c) Double / multi-corner deletions (removing 2, 3, ..., k corners or deeper triangular cuts of depth `c >= 2`, i.e. 3-disk triangular corner cut vs 1-disk corner cut, and comparing against the lattice formula `a*k - delta*r_k` in `lattice/README.md`!)
   - (d) Non-lattice / sheared / perturbed boundary configurations (e.g., sliding a boundary chain or opening a 90-degree/square notch vs hexagonal lattice — test exact closed-form geometric area & perimeter over `Q(sqrt(3), sqrt(2))` or exact rational intervals!).
3. Determine in exact algebraic arithmetic:
   - What is the EXACT next critical threshold `rho_2 > 1.37` where a second competing lattice OR non-lattice branch overtakes the single 120-degree corner deletion (or where `n`-dependent multi-corner cuts first overtake)?
   - Specifically test small and medium sizes `n = 3..250` (including exceptional sizes `K = L+1` and `n = 120, 121`!) to find the MINIMUM `rho > R` where ANY packing beats the single-corner-deletion benchmark, and express that threshold as an EXACT algebraic number (minimal polynomial + exact rational bracket)!
   - Also check whether the `1.37` cutoff in `branch/` is merely a proof-certificate artifact (with the true next transition much higher, e.g. `3/2 + sqrt(3) ≈ 3.232` or `sqrt(3)` or `1 + sqrt(3)/2` or a square-notch transition!) OR if a genuine non-lattice / multi-corner transition occurs close above `1.37`!
4. Write a self-contained pure-stdlib Python verifier `$HOME/Projects/expedition/scratch/mgpai22_groemer_above137/verify_groemer_transitions.py` (ZERO bare `assert`s, ZERO floats in exact algebraic comparisons, `3x -I` clean), generate `$HOME/Projects/expedition/scratch/mgpai22_groemer_above137/TRANSITION_CERT.json` with SHA-256, and run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
5. Write a concise `<=18`-line summary receipt to `$HOME/Projects/expedition/scratch/mgpai22_groemer_above137_receipt.txt` with exact algebraic thresholds, winning competing geometries, minimal `n`, `CERT_SHA256`, and whether the finding is a genuinely novel contribution worth posting to `mgpai22/math`!
