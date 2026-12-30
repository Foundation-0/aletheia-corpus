ALETHEIA-SCOPE: pure-lean
# OPUS-7 (INVERT-OP v1 `[FIBER-SPLIT]`): Doped 2D Hubbard (U=8, n=7/8) Non-8-Site Patch SDP & Pure-Init Lean Certification

## Background & Exact Frontier to Beat
- **Baseline 1 (`Foundation-0/physics0#28`):** Proved exact rational thermodynamic-limit ground-state energy lower bounds, hitting a twisted-torus ceiling at **`-0.8495`** for doped 2D Hubbard ($U=8, n=7/8$) using 8-site clusters.
- **Baseline 2 (`Foundation-0/physics0#30`):** Using mirror-half reflection-positivity cones, strictly tightened half-filled 2D Hubbard ($U=8, n=1$) from `-0.76892250` to **`-517073/800000 = -0.64634125`** (`+0.1226` gain, within `4.5e-7` of `4x4` torus ceiling!), 2D $J_1$-$J_2$ Heisenberg to `-10451/20000 = -0.52255`, and square Heisenberg to `-4307/6250 = -0.68912`.
- **Honest Obstruction from `physics0#30`:** Mirror-half reflection positivity fails on doped 2D Hubbard ($U=8, n=7/8$), giving only `-1.146` because doping breaks particle-hole symmetry and splits reflection sectors.
- Reference files on disk (read directly):
  - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door80_manybody_thermodynamic_sdp/`
  - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/OPUS_STRIKE03_REPORT.md`

## Mission (`[FIBER-SPLIT]` Assumption Inversion — Shatter `-0.8495` at $U=8, n=7/8$!)
1. **Invert the Hidden Assumption:** Why did the 8-site twisted-torus relaxation stall at `-0.8495` on 2D Hubbard ($U=8, n=7/8$)? Because 8-site translation-invariant patches force $N=7$ electrons (odd total spin / mismatched stripe period) and ignore hybrid $k$-space / multi-patch / $N$-representability 2-RDM (`P`/`Q`/`G` + `T1`/`T2`) + non-8-site (e.g., 10-site, 12-site, 16-site, or bipartite $3\times 4$ / $4\times 4$ sub-cluster) decomposition!
2. **Design & Solve the Tightest Exact Rational Relaxation:**
   - Construct a genuine thermodynamic-limit lower bound $e_0(U=8, n=7/8) \ge E_{\text{LB}} \in \mathbb{Q}$ strictly improving `-0.8495` (target `-0.80` or tighter; benchmark honestly against AFQMC/DMRG literature ceiling `~ -0.74..-0.76` so we NEVER cross a known variational upper bound — if a bound exceeds any variational upper bound, that proves a bug!).
   - Explore (a) hybrid $k$-space kinetic + real-space $U$ fiber-split SDP, (b) non-8-site overlapping patches (e.g., $2\times 4$ + $3\times 3$ / 10-site / 12-site tilted tori with translation-invariant convex coefficients), and (c) explicit 2-RDM $P, Q, G$ (+ $T_1, T_2$ if needed) + Anderson/fragmentation SOS certificates.
3. **Zero-Float Exact Rational `LDL^T` Certification (3x R4):**
   - Round the dual SDP certificate to an **EXACT integer/rational positive-semidefinite certificate** (`H_cluster - E_LB * I = sum_k c_k L_k D_k L_k^T` with strictly positive rational pivots $D_k > 0$, or exact SOS rational identity) verified with ZERO floating point (`int` / `fractions.Fraction`) under 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
   - Verify on exact small-cluster ED ground states that $E_{\text{LB}} \le E_{\text{exact}}$ (zero false tightness!).
4. **Pure-`Init` Lean 4.37.1 Formalization (`--pool lean`):**
   - Write a standalone pure-`Init` Lean 4.37.1 module `HubbardDopedLowerBound.lean` (imports ONLY `Init`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) proving the thermodynamic-limit operator-splitting reduction theorem + kernel-checking the exact rational `LDL^T` positivity & energy bound.
   - Build & certify `leanchecker --fresh HubbardDopedLowerBound` RC=0 under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`.
5. **Deliverable:** Write `OPUS07_HUBBARD_DOPED_REPORT.md` in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus07_hubbard_doped_patch_sdp/` with exact rational bound, gain over `-0.8495`, variational-ceiling sanity check, 3x R4 hashes, Lean theorem count & `leanchecker --fresh` RC, and exact file manifest (do NOT push to GitHub; terminate all child processes cleanly on exit).
