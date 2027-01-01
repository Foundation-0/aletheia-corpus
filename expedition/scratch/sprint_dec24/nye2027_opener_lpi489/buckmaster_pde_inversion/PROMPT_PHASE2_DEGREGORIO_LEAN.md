# Phase-2 Lean 4.37.1 Formalization & PR Staging: Periodic De Gregorio Excited-State Spectral Index (N2)

## Verified Theorem Package (Already Cleared Zero-Shared-Code Cross-Family Audit!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/BUCKMASTER_PDE_INVERSION_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/verify_pde_barrier.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/NEON_AUDIT_DEGREGORIO_AND_MOTIVES.md` (CRITICAL: incorporate the minor polish note justifying $h_k' \le C'$ via quotient rule from $h_k \ge 1, h_k' \ge 0$, NOT $h_k \le C$, and include $F_k' \le -0.5192 < 0$ on $[0, 0.30]$!)

## Staging Target
Create a clean, self-contained PR staging directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/math0_pr_stage/`
with inner path `studies/degregorio-excited-spectral-index/` for a public PR to `Foundation-0/math0`.

## Deliverables Inside `math0_pr_stage/`
1. **`studies/degregorio-excited-spectral-index/DeGregorioSpectralIndex.lean`** (Pure `Init`, ZERO Mathlib imports, Lean `4.37.1`!):
   - Formalize and machine-check ALL exact algebraic & rational pillars of the periodic De Gregorio excited-state $-\sin(nx)$ ($n \ge 2$) spectral-index proof with **ZERO `sorry`, ZERO `admit`, ZERO custom axioms**:
     - Exact Fourier tridiagonal links $o_s, b_s$ and the exact diagonal skew-weight cancellation identity $w_{s+1} o_s + w_s b_{s+1} = 0$ for $w_s = (s-1)^2 (s+1)$ for ALL $s \ge 2$!
     - Exact polynomial positivity on $(0,1)$ ensuring $\Re(Q/z) < 0$ on $i\mathbb{R}$ (ruling out imaginary-axis / Hopf crossings cleanly!).
     - Exact shifted barrier polynomial identity at $s = 4+t$ ($t^9\dots t^{18}$ exact cancellation to $0$, strict positivity of $t^0\dots t^8$) AND exact 16-term Laurent identity $P(s)/32768$!
     - Exact $H^{3/2}$ index formula $n-1$ and exact $H^2$ unstable dimension arithmetic $n - 1 - 2\lfloor n\theta_*\rfloor$ from the exact 18-digit rational enclosure $222056183900900592/10^{18} < \theta_* < 222056183900900593/10^{18}$ (plus exact rational interval sign certification of the 128-step continued-fraction / recurrence endpoints in pure-`Init` Lean if fast, else verify the key algebraic recurrence identities in Lean and full 128-step exact `Fraction` interval certificate in the R4 verifier!).
   - Verify with `lean` + standalone `leanchecker --fresh` (**NEVER call `leanchecker --help` or `-h`!**) + `#print axioms` audit (only standard Lean axioms or none!).
   - MANDATORY K-06 GUARD: Wrap ALL `lean` / `leanchecker` commands with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`
   - Delete `.olean` files AFTER `leanchecker --fresh` passes (do NOT leave binary `.olean`s in the stage dir!).
2. **`studies/degregorio-excited-spectral-index/verify_degregorio_index.py`** (Pure Python stdlib, ZERO floats, ZERO bare `assert`s, R4 3-mode parity!):
   - Must pass ALL 3 modes identically:
     - `python3 -I -B verify_degregorio_index.py`
     - `python3 -I -O -B verify_degregorio_index.py`
     - `python3 -I -B -W error verify_degregorio_index.py`
   - Independently certifies exact skew-weight cancellation, 16-term Laurent identity, $s=4+t$ barrier polynomials, quotient-rule bound on $h_k'$, AND the exact 128-step `Fraction` interval enclosure of all 18 digits of $\theta_*$ (`222056183900900592/10^18 < \theta_* < 222056183900900593/10^18`) and resulting $H^2$ unstable dimensions `[1,2,3,2,3,4,5,6]` for $n=2..9$!
3. **`studies/degregorio-excited-spectral-index/README.md`**, **`PROOF.md`**, and **`math0_pr_stage/PR_BODY.md`**:
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Include honest prior-art differentiation (Jia-Stewart-Sverak 2019 $n=1$, Guo-Jiu `2506.02800` $n=2$, Pascual-Caballo `2610.03287` single real $\lambda_n$).
   - British English, strict ASCII punctuation (`-`, `--`, `'`), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `Buckmaster inversion`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names, and standard automated-posting disclaimer blockquote in `PR_BODY.md`!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PROOF.md`, AND `PR_BODY.md` — MUST PASS `0/0`!
4. **`studies/degregorio-excited-spectral-index/SHA256SUMS.txt`** covering `DeGregorioSpectralIndex.lean`, `verify_degregorio_index.py`, `README.md`, `PROOF.md` (`sha256sum -c SHA256SUMS.txt` PASS!).
5. **`math0_pr_stage/STAGE_RECEIPT.md`** (<=35 lines): theorem count, `lean` + `leanchecker --fresh` RC=0, `#print axioms`, R4 3-mode parity, `apros --dupes --strict` 0/0 on all 3 markdown files, `sha256sum -c` 4/4 OK, leak scan = 0.
