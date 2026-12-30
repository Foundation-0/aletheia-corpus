ALETHEIA-SCOPE: pure-lean

# Surgical Finisher: Kernel-Check & Independently Verify the World-Record Infinite 2D Doped Hubbard Bound (`-0.864008912617 > -0.867`)

## Context — Breakthrough Already Achieved!
In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/`, the previous run ALREADY shattered Han's `-0.867` floating-point $K=7$ bootstrap on the infinite 2D doped Hubbard model ($U=8, n=7/8$):
- `cert_main80.json.gz` (163 KB, 40-bit integer-scaled exact certificate) ALREADY certifies:
  **`exact bound (own arithmetic) = -0.864008912617`** (`slack charge = 9.51e-09` rigorously absorbed, `mu = 1.827396`, `909` Ward identities) — beating Han's `-0.867` by **`+0.00299`** with ZERO floating-point trust!
- `lean/Hubbard/{Algebra.lean, State.lean, Check.lean, Data.lean}` were ALREADY generated just before the 3600s timeout!

Your surgical mission (do NOT re-run the SDP search — `cert_main80.json.gz` is ALREADY a world-record exact bound!):

## Exact Tasks
1. **Finish, Compile & Kernel-Check the Pure-`Init` Lean 4.37.1 Formal Proof (`lean/`):**
   - Inspect `lean/Hubbard/{Algebra.lean, State.lean, Check.lean, Data.lean}` and `lean/lakefile.toml` and `lean/c.sh`.
   - Complete the top-level theorem file (e.g. `lean/Hubbard.lean` or `lean/Hubbard/Main.lean`) connecting `Algebra.lean` + `State.lean` + `Check.lean` + `Data.lean` to the explicit thermodynamic-limit lower bound theorem (e.g., `e_0(U=8, n=7/8) >= -86401 / 100000` or the exact rational bound `>= -21601 / 25000 = -0.86404` or exact `cert_main80` rational!).
   - **CRITICAL PERFORMANCE & HOST GUARD CHECK:**
     * Check whether `Data.lean` (`2.4 MB`) compiles and passes `timeout 300 $HOME/.local/bin/leanchecker --fresh` cleanly within `< 8 GiB` RAM and `<= 300s`!
     * If `Data.lean` is too slow or too RAM-heavy for the Lean kernel (`> 180s` or `> 6 GiB`), optimize the Lean checker representation (e.g., shard `Data.lean` cleanly, use `UInt64`/efficient byte/chunk evaluation, or—if the full 909-Ward `main80` cert exceeds kernel budget even after optimization—prove the full **universal soundness theorem** (`Cert.run C num den = true -> lower_bound ...`) in pure `Init` Lean AND kernel-evaluate the tightest exact rational certificate that builds & `leanchecker --fresh`-passes cleanly in `< 180s` — ideally beating `-0.867` right inside the Lean kernel itself! Be 100% honest per Law 4 about what the Lean kernel directly evaluates vs what the zero-float Python verifier checks).
     * **ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`!** Pure `import Init` ONLY!
     * **NEVER run `leanchecker --help` or `leanchecker --version`!** (15+ GiB RAM-leak bug in Lean 4.37.1!)
     * **ALWAYS wrap `lake build` and `timeout 300 $HOME/.local/bin/leanchecker --fresh <Module>` in `flock "$HOME/.cache/aletheia-pools/lean.lock"`** after checking `MemAvailable >= 12 GiB` and GPU idle (`< 200 MiB`).
     * Run `#print axioms` on ALL main theorems (confirm ONLY standard axioms `propext`, `Classical.choice`, `Quot.sound`, or axiom-free!).
2. **Write an Independent, Zero-Shared-Code, Zero-Float Exact Python Verifier (`verify_hubbard_doped_beat_han.py`):**
   - Must live at the study root (`verify_hubbard_doped_beat_han.py`) and import **Python stdlib ONLY** (`json`, `gzip`, `fractions`, `math`, `hashlib`, `sys`, etc.) — **ZERO imports from `search/`**, **ZERO float literals** in verification logic (use `int` and `fractions.Fraction` ONLY; decimal display via exact integer division!), **ZERO bare `assert`s** (explicit `if not ...: raise ValueError(...)`).
   - Independently reconstructs the fermionic/CAR algebra multiplication rules, $D_4 \times \mathbb{Z}_2$ orbit symmetries, Ward identities, and exact sum-of-squares ($L^\top L$ / $L D L^\top$) expansion from `cert_main80.json.gz` from scratch!
   - Computes the exact rational lower bound $B = p/q \in \mathbb{Q}$ (verifying `B > Fraction(-867, 1000)` and exact match to `-0.864008912617...`!), checks that EVERY PSD block is manifestly positive semidefinite (exact integer/rational square factors or strictly positive LDL^T pivots), checks exact Ward-identity cancellation & rigorous $\ell_1$ slack absorption on every monomial!
   - Includes an **adversarial mutation suite (`>= 40` mutations)**: perturbing $B \to B + 10^{-8}$, flipping signs in $L$, corrupting Ward coefficients, dropping orbits, breaking spin-flip/CAR signs — ALL must be cleanly rejected!
   - Cross-checks exact diagonalization on small periodic clusters (e.g. $2\times 2$ / 4-site Hubbard at $U=8$) confirming our bound never exceeds any finite exact eigenvalue / variational upper bound (note honest thermodynamic-limit vs finite-size comparison!).
   - Run **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): all RC=0, empty stderr, byte-identical stdout + SHA-256!
3. **Write Final Report (`OPUS09_HUBBARD_BEAT_HAN_REPORT.md`):**
   Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/OPUS09_HUBBARD_BEAT_HAN_REPORT.md` with:
   - Exact rational lower bound $B = p/q$ (and exact decimal to 12 digits), exact margin over `physics0#31` (`-0.88336`) and over Han's floating-point $K=7$ bootstrap (`-0.867`), plus honest comparison to Zheng et al. (Science 2017) variational/AFQMC energy,
   - Progression table of relaxations (`e1..p2`, `main80`), symmetry sectors, operator basis sizes, Ward identity count (`909`), slack charge (`9.51e-09`),
   - Independent zero-float Python verifier results (exact 3x R4 SHA-256, mutation count rejected),
   - Pure-`Init` Lean 4.37.1 summary (exact theorem names & count, `#print axioms`, `lake build` RC=0, `leanchecker --fresh` RC=0 + timing, and honest Law-4 scope of what the Lean kernel evaluates directly!),
   - Exact file list ready for immediate `Foundation-0/physics0` PR packaging!
