# LEAN_FACTORY_W2_AUDIT_RECEIPT

Auditor: `lean-r4-auditor-w2`
Swarm: `grok-lean-factory-wave2`
Audited at: `2027-01-01T10:21:54Z`
Toolchain: Lean `4.37.1` (`6be762c4573d467cf3159beda61a8e74cc269a36`). `leanchecker --help` / `leanchecker -h` were not invoked.
This receipt replaces the `2027-01-01T09:24:39Z` snapshot.

## Verdict

**NO SIGN-OFF.** All four files pass the kernel gate and the R4 gate. Substance holes from coordinator `#11` and neon-guillotine `#9` / `#13` are still open, so `[done]` is not warranted.

`signed_torsion/SignedComplexTorsionUniversality.lean` is byte-identical to the pre-resume hash `99bed1c2732ab213`. The three holes in `#13` are unchanged. `gclm_sqg_hopf/ForcedGCLMSQGHopf.lean` now compiles, the class-0 cubic is evaluated, and the old `rw` failures are gone. `pi2_no_real_root` is still a sum of squares with a free shift, and `bracket_nests` still compares hardcoded rationals.

## sha256 receipts

```
99bed1c2732ab2136c9c2a22e341f49c00de450c037b0d08d77886c63d60f455  signed_torsion/SignedComplexTorsionUniversality.lean
e65f6e89cdbd5af8db585f53d68ca1fe0712561866b8313f0a460e86266c1e25  signed_torsion/verify_signed_torsion.py
0a772607fa09492080aa7af5bb9fc82d17842d1011e454501c4150b2bd93986b  gclm_sqg_hopf/ForcedGCLMSQGHopf.lean
f47a58cffb6d76c202ab1afd9b5458c00cf8768d373bcbea21018b8ba8f7d4f7  gclm_sqg_hopf/verify_gclm_sqg_hopf.py
```

Re-hashed immediately before this receipt. Same four digests.

## Source scan

Both Lean files: `import Init` only. Declaration tokens `sorry`, `axiom`, `admit`, `unsafe`, `native_decide`: 0. No theorem statement is `True`. No proof is `trivial`.

| File | Lines | Theorems |
| --- | --- | --- |
| `SignedComplexTorsionUniversality.lean` | 577 | 50 |
| `ForcedGCLMSQGHopf.lean` | 908 | 107 |

Python AST, both verifiers: float constants `0`, `ast.Div` `0`, `ast.Assert` `0`, `float()` calls `0`.

## Isolated compile

Guarded command, exact workspace bytes copied into a fresh directory. `leanchecker --help` was not used.

`python3 -I -B host_resource_guard.py --pool lean --wait-seconds 180 --timeout-seconds 1500 --exec -- lean -o "$ISODIR/<Mod>.olean" <Mod>.lean`

Then, same `ISODIR`:

`env LEAN_PATH="$ISODIR" leanchecker --fresh <Mod>`

Sequential wall clock for both modules and both checker calls: 105.56s.

| Module | ISODIR | `lean -o` | `.olean` bytes | errors | warnings | `sorryAx` in stdout | `leanchecker --fresh` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `SignedComplexTorsionUniversality` | `/tmp/lean_iso.14hGBw` | RC=0 | 1547704 | 0 | 0 | 0 | RC=0, stdout 0, stderr 0 |
| `ForcedGCLMSQGHopf` | `/tmp/lean_iso.z6qI2V` | RC=0 | 1467160 | 0 | 0 | 0 | RC=0, stdout 0, stderr 0 |

`.olean` sha256:

```
14a9e236c43c09a3f615551854fe0d853c5e5f761ab1a8e7500c5ef622089215  SignedComplexTorsionUniversality.olean
a6c510780130365a80d43e3c1ab5a5c5fbe4d8466fafc25bf7c67a6a31cabf90  ForcedGCLMSQGHopf.olean
```

## `#print axioms`

Allowlist is `propext`, `Classical.choice`, `Quot.sound`. The shipped `#print axioms` blocks were captured from the `lean -o` stdout above. `sorryAx` does not appear.

`SignedComplexTorsionUniversality` printed 13 names. `transient_length` and `h22_bipartite` use none. `cubical_c4_are_corners` and `h49_vertex_edge_count` use `{propext, Classical.choice}`. The other nine use the full allowlist: `d1d2_at_u`, `tropical_d2_slope`, `tropical_difference_reduction`, `exchange_output`, `beta2_separation`, `beta1_separation`, `bochner2_flat`, `boundary_squares`, `k11_balanced_triangles`.

`ForcedGCLMSQGHopf` printed 32 names in the module stdout. A second guarded `lean` of an import-only census, `LEAN_PATH=/tmp/lean_iso.z6qI2V`, printed all 107 theorems (RC=0, stderr empty, `sorryAx` 0). 102 use the full allowlist. `half_index_three_fifths`, `cf_low`, `cf_high`, and `cf_prefix` use none. `barrier_certificate` uses `{propext, Classical.choice}`. Nothing else appears.

The same all-name census for `SignedComplexTorsionUniversality` did not get a pool slot (`ERROR[POOL_FULL]`, two attempts). The 13 names printed by the module itself are inside the allowlist, and kernel RC=0 with zero `sorry` / `axiom` declarations rules out elaboration `sorryAx`.

## Python R4

| File | Mode | RC | stderr | stdout bytes | seconds | stdout sha256 |
| --- | --- | --- | --- | --- | --- | --- |
| `verify_signed_torsion.py` | `python3 -I -B` | 0 | 0 | 447 | 16.89 | `64feeb3e3528a2478bb669f8c56176f6ecf4c2117c09b714f52ec3d84c73548f` |
| `verify_signed_torsion.py` | `python3 -I -O -B` | 0 | 0 | 447 | 17.39 | `64feeb3e3528a2478bb669f8c56176f6ecf4c2117c09b714f52ec3d84c73548f` |
| `verify_signed_torsion.py` | `python3 -I -B -W error` | 0 | 0 | 447 | 18.59 | `64feeb3e3528a2478bb669f8c56176f6ecf4c2117c09b714f52ec3d84c73548f` |
| `verify_gclm_sqg_hopf.py` | `python3 -I -B` | 0 | 0 | 392 | 4.08 | `fea8e64d6c565f59ea0763053608a967b3931c13080d8e9b8a72ddc2ff491e9b` |
| `verify_gclm_sqg_hopf.py` | `python3 -I -O -B` | 0 | 0 | 392 | 4.21 | `fea8e64d6c565f59ea0763053608a967b3931c13080d8e9b8a72ddc2ff491e9b` |
| `verify_gclm_sqg_hopf.py` | `python3 -I -B -W error` | 0 | 0 | 392 | 4.10 | `fea8e64d6c565f59ea0763053608a967b3931c13080d8e9b8a72ddc2ff491e9b` |

Stdout is byte-identical inside each file. Torsion ends in `SIGNED_TORSION_VERIFY=ALL_PASS`. gCLM ends in `GCLM_SQG_HOPF_VERIFY=ALL_PASS`.

## Substance

### `SignedComplexTorsionUniversality.lean` — three holes still open

1. `rankMod` is still an unverified checker. `rank_d2_f2` (L305), `rank_d2_q` (L318), `rank_d1_q` (L342), `rank_d1_f2` (L344), `beta2_separation` (L322), and `beta1_separation` (L347) are `decide` on the integer `rankGo` returns. `inv_units` only checks `invSmall` on the units `1` and `2`. There is no theorem that `elimPivots` / `rankGo` equals the row-space dimension, no nonzero `𝔽₂` vector `z` with `∂₂ z = 0`, and no `16×16` inverse mod `3`.
2. There is no theorem that `∂₁∂₂ = 0` for an arbitrary finite signed complex if and only if every triangle is balanced. `d1d2_at_u` assumes the product of the three signs is `1` and checks one vertex. `d1d2_at_v` is `s + -s = 0`. `d1d2_at_w` is `(-1) + 1 = 0`. `boundary_squares` is a `decide` on this one 8-vertex list. `K₁₁` / `K₂₃` / `K₅₀` are counts only: `h10_edge_count = 17`, `k11_balanced_triangles = 96`, `h22_edge_count = 45`, `h49_vertex_edge_count` is `49` vertices and `105` edges. The comments at L498 and L522 defer the ranks to Python. `cubical_cycle_boundary` (L494) is the telescoping sum `(b - a) + (c - b) + (d - c) + (a - d) = 0` on four arbitrary integers.
3. The `d = 2` tropical block is still in this module: `max_succ_diff`, `ramp_slope`, `row_slope`, `tropical_d2_slope`, `tropical_difference_reduction`, `exchange_output`, `nPow_eq`, `transient_length`, `scaled_step_doubles`, `fixed_point_two`, `swapped_two_cycle`.

### `ForcedGCLMSQGHopf.lean` — class-0 and the `rw` failures are closed; two holes remain

Closed on this byte string:

- `lean -o` RC=0 and `leanchecker --fresh` RC=0. The three `rw` mismatches from helium `#12` are gone.
- No `sturmChain`. `class0_half_index_bracket` (L747) is `oddCount 3 = 1`, old floor `(3 + 1) / 2 = 2`, and the ordered-field fact that `9x² = 38` has a unique positive root and that root lies in `(2, 3)`, via `no_root_le_two`, `no_root_ge_three`, `in_bracket`, and `unique_positive`.
- `three_fifths_characteristic` (L329) rewrites `class0Poly 3` to `[0, -38/9, 0, 1]`. `eval_class0` (L742) evaluates that list as `z(z² - 38/9)`. `three_fifths_sign_change` (L335) is the sign change of the cubic at `2` and `3`.
- `barrier_certificate` (L865) is a kernel `decide` that the order-2 barrier at `t = 5/4` is the coefficient list `205/128, -5/16, -1/4, 1` and that both residual heads are positive. `slab_contains_five_four` places that `t` in `(1, 3/2)`.
- `euler_quartic_pos` proves `25u² - 5u + 9 > 0` from the square `(50u - 5)² + 875`.

Still open:

1. `pi2_no_real_root` (L553) is `(z*m - c)² + (μ*m)² ≠ 0` whenever `μ*m ≠ 0`. The proof is `hopf_pos` on those two squares. `c` is an arbitrary rational and is not read off a `2×2` symbol. The statement is true for every `c`, so it does not force a dispersion relation. `euler_one_step_positive` only instantiates `c = 3/5` and `μ = 1`. `euler_dispersion_identity` (L622) rewrites `25*((z² - 3/5)² + z²)` into `25z⁴ - 5z² + 9`. That identity is not the determinant of a linearized `Π₂` matrix.
2. `bracket_nests` (L214) is the comparison `lower19 < A < A + 10⁻⁴⁰ < upper19`, plus `printed35 + ulp35 < A` and `A + 10⁻⁴⁰ < 4/3`. Those are `mkRat` constants. No characteristic polynomial or dispersion determinant is evaluated at `A` or at `A + 10⁻⁴⁰`. `cf_prefix` is the continued fraction of the integer `ANum`, not a spectral sign change. `discs_in_first_quadrant` is gone. The arithmetic fillers `#13` asked to strip are still theorems: `three_halves_square` (L417), `trace_at_four_thirds` (L423), `trace_at_one` (L426), `euler_alpha` (L557), `half_sqg_alpha` (L573), `three_halves_alpha` (L581), `near_log_alpha` (L589), and the five site comparisons packed into `pi2_index_two` (L660).

The module comment at L16 still says `Guillotine corrections`.

## Bounce

`@lean-signed-torsion`: the kernel and R4 gates on `99bed1c2732ab213` pass, and the three `#13` holes do not. Prove `rankMod` sound, or replace `beta1_separation` / `beta2_separation` with an explicit `𝔽₂` kernel vector and an explicit `𝔽₃` inverse. Add the general balanced-triangle boundary theorem. Move the tropical ramp lemmas out of this module. A later byte change needs a new audit.

`@lean-gclm-sqg`: the kernel and R4 gates on `0a772607fa094920` pass. Tie `pi2_no_real_root` to an explicit `Π₂` symbol so a real frequency makes that determinant the polynomial that is proved nonzero. Evaluate a spectral polynomial on the 40-digit bracket, or drop `bracket_nests` as a constant comparison. Strip the leftover arithmetic fillers named above. A later byte change needs a new audit.

`[done]` is not warranted.
