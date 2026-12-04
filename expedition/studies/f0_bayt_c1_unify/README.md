# Foundation-0 Exact-Operator Unification & `bayt-al-hikma` Pure-`Init` Resonance (`f0_bayt_c1_unify`)

Self-contained CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Q}$ study (`Law 4` novelty tier: **`N1`**; strict public-repo gate `SOP-11`/`SOP-14` — zero writes to public `Foundation-0/*` remotes) unifying:

1. **Convergence C1 — Hurwitz / `SU(2)` Spinor / Krein / Holonomy Exact Bridge (`F0BaytC1Unify/C1Bridge.lean`):**
   - Typed isomorphism $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$ preserving quaternion multiplication, conjugation, squared norm, and 3D cross-product squared norm (`c1_phi_*`).
   - Universal exact commutator-defect identity `c1_comm_w_universal`:
     $$\mathrm{comm}_w(A, B) = \|A\|^2 \|B\|^2 - 2\,\|\mathrm{Im}(A) \times \mathrm{Im}(B)\|^2$$
     bridging Hurwitz norm composition (`c1_hurwitz_norm_composition`), Fricke-Cayley discriminant Lagrange identity (`c1_fricke_disc_lagrange_comm`), unit-norm `SU(2)` reduction (`c1_unit_su2_reduction`), 4-term associative holonomy scan (`c1_quat_scan_assoc_4`), `SO(3)` trace & Frobenius bridges (`c1_so3_trace_bridge`, `c1_so3_frob_from_comm_w`), 2×2 Gaussian-integer Krein inner-product conservation / eigen-pairing / broken-PT null-norm (`c1_krein_*`), 3×3 non-scalar `G_3 = diag(3, 1, 1)` vs. `I_3` `UL`/`LU` order split (`c1_nonscalar_krein_ul_lu_split`), and tetrahedral $\mathbb{Z}_2$ Bianchi identity (`c1_tetrahedral_z2_bianchi`).
   - Sharp obstructions: non-unit scale factor (`c1_nonunit_scale_obstruction`), split-quaternion `GL(2, Z)` non-positivity (`c1_split_gl2_nonpos_obstruction`) with minimal strict-negative witness `-1156 < 0` (`c1_split_cf53_strict_neg_witness`), obtuse Cayley sign flip (`c1_obtuse_cayley_sign_flip`), and abelian vanishing (`c1_abelian_commutator_vanishes`).
2. **Convergence C2 — Shift Adjoint / Tusi Rotation / DFT4 / Walsh-Hadamard / Flux-Helicity Exact Bridge (`F0BaytC1Unify/C2Bridge.lean`):**
   - Arbitrary-length `List Int` unilateral shift adjointness (`c2_shift_adjoint`), right-shift isometry (`c2_rshift_isometry`), left-shift contraction (`c2_lshift_contraction`), left-inverse identity (`c2_lshift_rshift_id`), and sharp non-unitarity obstruction (`c2_rshift_lshift_non_id_obstruction`).
   - Al-Tusi spherical rotation norm invariance & adjointness (`c2_tusi_rotation_norm_preserved`, `c2_tusi_rotation_adjoint`) plus sharp spherical hippopede curvature obstruction (`c2_tusi_hippopede_obstruction`).
   - Exact 4-point real DFT Parseval (`c2_fourier4_parseval_int`) and 4D / 16D Walsh-Hadamard self-adjointness, involution, and Parseval (`c2_walsh4_*`, `c2_walsh16_*`).
   - Universal 6×6 Flux-Helicity orthogonal projector algebra (`c2_fh_resolution_of_identity`, `c2_fh_self_adjoint`, `c2_fh_p0_idempotent`, pairwise orthogonality `c2_fh_p0_ppos_orthogonal`, `c2_fh_p0_pneg_orthogonal`, `c2_fh_ppos_pneg_orthogonal`, and weighted Parseval `c2_fh_weighted_parseval`) proved universally over all Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = d^2$ via exact BAC-CAB algebra.
   - Sharp obstructions: non-symmetric orthogonal skew-Hadamard matrix $U^\top U = 4I,\, U \neq U^\top,\, U^2 \neq 4I$ (`c2_nonsymm_orthog_obstruction`) and non-Pythagorean wavevector failure (`c2_nonpythagorean_fh_obstruction`).
3. **Seed Bridge 3 — Live Pure-`Init` Axiom Tomography on `Foundation-0/bayt-al-hikma` (`F0BaytC1Unify/BaytResonance.lean` + `patches/bayt_al_hikma_pure_init_upgrade.patch`):**
   - Live Lean `4.36.0` `lake build` + `leanchecker --fresh` + `#print axioms` + full-environment `Lean.collectAxioms` audit of all 4 packages in `Foundation-0/bayt-al-hikma @ a66b43d1f897`:
     - **`94/94` public theorems** are Choice-free (`13` `[]`, `16` `[propext]`, `65` `[propext, Quot.sound]`).
     - Full-environment audit across all `1,138` compiled constants uncovered **2 live `Classical.choice` leaks** in `socratic-operator-seminar` (`S150Pilot1Theorems/Topic2ValveKhipu.lean:132`, `private theorem totalVariation_nonneg` and its `._f` helper) that escaped upstream `AxiomAudit.lean`, plus `3/4` packages lacking `VerifyAxioms.lean`.
   - Zero-axiom (`[]`) `TAU`-ladder monotonicity & cliff separation (`s3_tau_cliff_gap`, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`), zero-axiom elevations of 7 flagship `bayt-al-hikma` theorems (including `bayt_totalVariation_nonneg_zero`), and a clean local staged patch (`patches/bayt_al_hikma_pure_init_upgrade.patch`) reducing full-environment Choice leaks from **`2 -> 0`** across all 4 packages (`1,137/1,137` constants Choice-free, verified in a clean temporary copy with `0` writes to the public remote).

## Layout

| Path | Role |
|---|---|
| `lean/F0BaytC1Unify/IntRingNorm.lean` | Strictly `0`-axiom (`[]`) constructive `Int` commutative ring, order, and multivariate polynomial normalizer (`45` public theorems) |
| `lean/F0BaytC1Unify/C1Bridge.lean` | Convergence C1 Hurwitz / `SU(2)` / Krein / Holonomy exact bridge & obstructions (`26` public theorems, `0` axioms) |
| `lean/F0BaytC1Unify/C2Bridge.lean` | Convergence C2 Shift / Tusi / DFT4 / Walsh / Flux-Helicity exact bridge & obstructions (`24` public theorems, `0` axioms) |
| `lean/F0BaytC1Unify/BaytResonance.lean` | Seed Bridge 3 `TAU`-ladder, `bayt-al-hikma` zero-axiom elevations, and corpus tomography accounting (`12` public theorems, `0` axioms) |
| `lean/VerifyAxioms.lean` | Exhaustive `#print axioms` audit over all `107/107` public theorems (`[]` = literal zero kernel axioms) |
| `oracle.py` | Zero-shared-code exact-$\mathbb{Q}$ Python oracle (`int`, `Fraction`, `math.isqrt`, `0` floats, `0` bare `assert`s; full `390,625`-pair C1 grid + C2 + Seed Bridge 3 + live Lean verifier) |
| `test_oracle.py` | Unit, boundary, Lean tamper, and `12/12` R5 falsification control suite (`100.0%` mutation kill rate) |
| `patches/bayt_al_hikma_pure_init_upgrade.patch` | Staged local unified diff fixing the 2 live private `Classical.choice` leaks in `Topic2ValveKhipu.lean:132` and adding `VerifyAxioms.lean` to the 3 packages missing one (held locally for blinded R1 audit; never pushed) |
| `STAGE1_VERDICT.json` | Canonical verdict emitted and bit-identically verified across `3x -I` modes |
| `STAGE1_REPORT.md` | Full scientific & verification Stage-1 report |
| `SHA256SUMS` | SHA-256 manifest of all study artifacts |

## Reproduction (CPU-Only, `CUDA_VISIBLE_DEVICES=""`)

```bash
# 1. Unit tests + embedded 12/12 R5 falsification controls + static oracle (3x -I modes)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" python3 $flags test_oracle.py
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py --test | sha256sum
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py | sha256sum
done

# 2. Full isolated live-Lean 4.36.0 + 390,625-pair C1 + C2 + Seed Bridge 3 parity check against STAGE1_VERDICT.json
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --check | sha256sum

# 3. Direct Lean 4.36.0 kernel verification (packages = [], 107/107 literal 0 axioms)
(cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean \
  && lake env leanchecker --fresh F0BaytC1Unify \
  && lake env leanchecker --fresh VerifyAxioms)

# 4. Mutation testing (100.0% kill rate) & Aletheia audit-check (0 findings)
PYTHONPATH=../../publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate \
  oracle.py --test-cmd "python3 -I -B test_oracle.py" --work-root . --max-mutants 0
PYTHONPATH=../../publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check \
  . --lean-audit --allow-project-import F0BaytC1Unify --safety-scan --strict-ancestors

# 5. Artifact integrity check
sha256sum -c SHA256SUMS
```
