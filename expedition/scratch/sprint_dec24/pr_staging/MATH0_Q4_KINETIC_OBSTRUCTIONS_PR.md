Adds `studies/q4-kinetic-obstructions/`, a zero-import Lean 4.37.1 formalization (25 public theorems, 27 total with 2 private helpers) and an exact Python rational verifier certifying algebraic obstructions across `SO(3)` Hurwitz `5^k` shell snapping, Burgers ALE moving charts, and endpoint-matched positional phase warps.

## Changes

- `studies/q4-kinetic-obstructions/Q4KineticObstructions.lean`: 319 lines, 25 public theorems (27 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Hurwitz `5^k` shells: proves Jacobi shell counts (`geomSum5_closed`, `r4Shell5_closed`, `r4Shell5_recurrence`), identity-gap separation (`even_shell_neighbor_sq`, `two_pow5_sub1_mod8_ne7`, `identity_gap_gt_min_sep`), and 5-adic non-square descent (`odd_pow5_not_square`).

  - Cayley poles and RNS aliasing: proves Hurwitz prime-2 cancellation (`hurwitz_prime2_cancellation`), Cayley mod-5 pole (`cayley_pole_mod5`), exponential `5^T` growth (`norm5_exp_growth`), and RNS aliasing thresholds (`rns_alias_62bit_witness`, `rns_alias_10e54_pool_witness`, `rns_alias_180bit_witness`).

  - Burgers ALE and `SDiff` shears: proves `cond(Phi') = (1+t)/(1-t) > 1/(1-t)` (`burgers_cond_gt_slope`, `burgers_t999_witness`), characteristic velocity cancellation (`ale_zero_velocity_on_char`), area-preserving shear normal contraction (`sdiff_shear_area_vs_normal_cfl`), `N^4` quadratic diffusive scaling (`quad_diffusive_penalty_n4`), and cubic-fold exponent divisibility (`whitney_cubic_vs_quad_exponent`).

  - Endpoint-matched positional phase warps: proves discrete telescoping (`warp_telescoping`), near-boundary burst vs older-tail budget conservation (`warp_burst_tail_conservation`), and tail-margin compression (`warpSum_ge_mul`, `warp_tail_margin_compression`).

- `studies/q4-kinetic-obstructions/check_axioms.lean`: 27 lines, standalone axiom audit for all 25 public theorems.

- `studies/q4-kinetic-obstructions/q4_kinetic_obstructions_r4.py`: 127 lines, Python standard library (`int`, `fractions.Fraction`, zero floats, zero bare `assert` statements).

- `studies/q4-kinetic-obstructions/README.md` and `SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Formalizes exact algebraic obstruction bounds explaining why `SO(3)` shell snapping freezes small steps, why unreduced rational Cayley aliases fixed-width RNS pools, why area-preserving shears keep normal-direction CFL limits, and why scalar endpoint-matched warps trade older tail margin for near-boundary burst density.

- Does not claim a production shell-snap integrator or YaRN replacement, and does not modify any existing repository files.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o Q4KineticObstructions.olean Q4KineticObstructions.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 25 public theorems (prelude only) |
| `LEAN_PATH=. leanchecker --fresh Q4KineticObstructions` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 25 public theorems) | 0 | 5 zero-axiom, 20 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `q4_kinetic_obstructions_r4.py` | 0 | Byte-identical stdout `3f404ff92bca` (`Q4_KINETIC_OBSTRUCTIONS_R4_PASS`, empty stderr) |
| `sha256sum -c SHA256SUMS.txt` | 0 | 4/4 OK |

> Automated posting by agentic team with human oversight.
