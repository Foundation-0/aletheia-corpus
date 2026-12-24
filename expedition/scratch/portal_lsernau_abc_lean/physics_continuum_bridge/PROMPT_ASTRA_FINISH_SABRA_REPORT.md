# Fast Finish (`LPI-157`): Fix `SabraPrime.lean` Line 45 Heartbeat & Finish Sections 2–6 of `REPORT_NT_TO_PHYSICS_CONTINUUM.md`

You ALREADY wrote `verify_lpi157.py` (passes cleanly across all 6 seams!), Section 1 of `REPORT_NT_TO_PHYSICS_CONTINUUM.md` (lines 1–58), and `SabraPrime.lean` (`Sabra.cancel` compiled cleanly with `[propext, Quot.sound]`).

Move fast (~90s total):
1. **Fix `SabraPrime.lean` line 45 `whnf` timeout:**
   - Error from `bash check_sabra.sh`: `/tmp/.../SabraPrime.lean:45:33: error: (deterministic) timeout at whnf, maximum number of heartbeats (200000) has been reached` inside `Sabra.prime_bound`.
   - Fix line 45 cleanly (e.g., avoid heavy `whnf` unfolding of `shell`/`neighbor`/divisibility — use explicit `have` / `rw [← cancel n]` / `Nat.maxPrimeFac_mul` / `Nat.Prime.dvd_mul` lemma cleanly so it compiles within default heartbeats with ZERO `sorry`, ZERO warnings!), and re-run `bash check_sabra.sh` confirming **exit 0 and `#print axioms Sabra.prime_bound` = `[propext, Classical.choice, Quot.sound]`**!
2. **Complete `REPORT_NT_TO_PHYSICS_CONTINUUM.md` (append Sections 2–6 + Stage-1 Strikes):**
   - Append concise, razor-sharp Sections 2–6 matching all exact numbers already verified in `verify_lpi157.py`:
     * §2 Splitting-Ray Projection (`SPD(n)` affine-invariant `20 = 2 + 18` exact; **Bures fails $\mathrm{CAT}(0)$ midpoint test $\sqrt{82} > 9$**; AeST det signs `-, 0, +`),
     * §3 Tripod 4-Point Obstruction (`-3`, `det = -4`, Cayley–Menger `4/3`, `-32` — exact transfer into `continuum`),
     * §4 Gibbs Scale-Invariance (KILLED — scale cancellation inside counting bound, first levels vary),
     * §5 Compact Triples / GHZ (3,375 interval triples, disjoint segment $I_3 \in \{-1, 0, 1\}$, exact planar perimeter + signed overlap, universal MMI & RT killed),
     * §6 Arithmetic (`SabraPrime.lean` compiled `Sabra.prime_bound` for `Foundation-0/fractals#69` equal-flux dyadic Sabra numerator $(2^n - (-1)^n)/3$ + restricted spin denominator family; Kerr unit selection, generic KAM small divisors & $k=8$ inference killed),
     * §7 Top 2 Concrete Stage-1 Lean PRs (`Foundation-0/continuum` Tap Theorem + Tripod obstruction; `Foundation-0/fractals` `SabraPrime.lean` rational-coefficient prime-factor corollary).
3. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/SUMMARY_NT_TO_PHYSICS_CONTINUUM.md` (`<=30 lines`):**
   - 6-seam verdict table, `SabraPrime.lean` exit=0 + axioms receipt, `verify_lpi157.py` exact counts, and top 2 concrete Stage-1 Lean targets.
