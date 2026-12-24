/- Reading edition
Repeats the conductor-bound lemmas inside a gathering structure, then combines
definability, reduction, and relation axioms under that structure to derive box growth
bounds and equivariance of the pair relation.
-/

import P.PureShimura.H.HeightConductorBoundLevelLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.ForwardStepUniquenessAndIntegrality
import P.PureShimura.G.GroupTranslatesOfPairData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N} {P P' Q Q' : CoordinateFamily e}
namespace GatheringStructure
open PureShimura2.LatticeModel.X.PairDeformationHypotheses
variable (κ : GatheringStructure e)
include κ
theorem frame_of_forwardStep (formRelation_main_properties : holdsAt (rfl : FormalNeighborRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (congruent_to_one_in_group : CongruentToOneInGroup e) (otherFactor : IntegralDescent e) (secondFactor : conjugationProp e) (f : Frame2 P 𝔞.h 𝔞.b)
    {a a' : GaussianRayAgreement e.w 𝒞 e.s 3} {x x'} (s : 𝔞.ForwardStep a a' x x' P Q) : Frame2 Q (e.iteratedTwist 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.frame_base_mem_group formRelation_main_properties f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, hE0, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.hDecompose4 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.main_of_components5 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (frobeniusGauge_iff.1 F).1
  have A' := (frobeniusGauge_iff.1 F').1
  have wf := κ.transcendenceRank2 r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := secondFactor _ α _ _ hk (level_three_of_congruent_hom (L := 1) hk c (levelSet_mul_mem m' (levelSet_inv_mem κ.monic_relation_bound m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.approxData.inner_frame_apply_eq_matrix_sum _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := mul40 (scaledMem_map (κ.scaledMem_of_pair congruent_to_one_in_group b).1 (r.φ₁ ^ N)) (scaledMem_iterate2 (φ := r.φ₁) (κ.scaledMem_of_pair congruent_to_one_in_group b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := κ.mem_group_of_congruent congruent_to_one_in_group (map_ringHom2 A _) (map_ringHom2 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, hE3, w₃⟩ := frame_of_height_bound κ.monic_relation_bound t₃ m
      obtain ⟨g, hg, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum _ _ a ha c₃ t₃.1 _ _ _ _ _ _ hE0 hE3
      exact κ.mem_group_of_mul_left j (G_map e.K.subtype eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) wf.2.1.1) ((mul_right_cancel3 hE0 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (C_mul6 _ _ _) ▸ mul_mem (G_map e.K.subtype eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) u) hg))
  obtain ⟨hYMem, hYSpec⟩ := κ.transport_weight_and_congr ha' R.pd n ty
  have hYEvMapMem : (Y.map ev).map e.w.V.subtype ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := κ.mem_group_of_congruent congruent_to_one_in_group (map_ringHom2 hYMem _) (map_ringHom2 isLatticeAutomorphism_one ev)
    (fun s s' => map_sub ev _ _ ▸ span_le_comap_of_mem ev (R.ev t ev v).1 (hYSpec s s') : ∀ s s', ev (Y s s') - ev ((1 : SquareMatrix _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := mul_right_cancel3 o q
  simp only [Matrix.map_mul] at q
  rw [show (((frobTwist r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have hAPrimeMem := κ.mem_group_of_congruent congruent_to_one_in_group (map_ringHom2 (nonsing_inv A') (e.ι.comp constantCoeff)) (map_ringHom2 (nonsing_inv A') (ev.comp i)) (fun _ _ => congMod_symm (R.ev t ev v).2.2 _)
    (κ.mem_group_of_mul_right j m₃ (κ.mem_group_of_mul_right j m₄ (κ.mem_group_of_mul_left j hYEvMapMem (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 fact_prime.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, hPhi, A₀, B₀, G₁, fb, cm⟩ := frobeniusGauge_map F' constantCoeff (frobenius_comp_constantCoeff r)
  have hSubringProp := G_map e.W.subtype (κ.slotDegree (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.mem_group_of_mul_left (.id _) (h := k'.map constantCoeff)
    (otherFactor _ (map_ringHom2 (nonsing_inv A') constantCoeff).1 hAPrimeMem) (by rw [inv_map (bounded_det2 A'), nonsing_inv_mul _ (bounded_det2 A₀)]; exact one_mem _))
  have wf := canRoute_lift b wf.2.2 N
  exact ⟨_, hSubringProp, isWeightTriangular_map B₀ _, mul_mem wf.1 (mem_G_top_of_integral hSubringProp), a', _, ⟨ha', ⟨W'.elim fun _ h => hgIntegrable h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, hPhi, fb,
    twisted_relation_mul wf.2.2 (constantCoeff_map_frobenius_pow r _ N ▸ cm)⟩
theorem bound_translate_of_mem_levelSet (h : 𝔞.FieldInequalityAt M P Q) {k} (m : k ∈ levelCongruenceSet D p (3 * M ^ 2)) : 𝔞.FieldInequalityAt M P (Q.rightMulA k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, act6 t k, κ.forward_step_scale_level_three w m⟩
variable (exs : holdsAt (rfl : PairWitnessExists = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (f : Frame2 P 𝔞.h 𝔞.b) (m : P.a ∈ levelCongruenceSet D p 3) (c : M.Coprime p)
include exs f m c
theorem exists_bound10 : ∃ Q : CoordinateFamily e, Q.a ∈ levelCongruenceSet D p 3 ∧ 𝔞.FieldInequalityAt M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.approxData.cover _ _ (c.pow_left 2) (bounds_of_frameMatrix f).1
  obtain ⟨x, -, rfl, -⟩ := κ.exists_integral_point_and_gauge f (κ.transcendenceRank2 r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.hOrderAux N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ levelCongruenceSet D p 3)
include m'
theorem dropUnit (c' : d.Coprime p) (h : 𝔞.FieldInequalityAt (M * d) P Q) {α α' θ} (k : IsBoundedIsogeny D D d α) (k' : IsBoundedIsogeny D D d α') (n : P'.a ∈ levelCongruenceSet D p 3)
    (n' : Q'.a ∈ levelCongruenceSet D p 3) (u : P'.y = translateWitt α P.y ∧ P'.a = auxWidth p α * P.a * θ ∧ P'.E * ratMatrixToComplex α = P.E)
    (v : Q'.y = translateWitt α' Q.y ∧ Q'.a = auxWidth p α' * Q.a * θ ∧ Q'.E * ratMatrixToComplex α' = Q.E) : 𝔞.FieldInequalityAt M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.approxData.cover _ _ cp (e.rowSchedule _ _ _ k (bounds_of_frameMatrix f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.approxData.cover _ _ cp (e.rowSchedule _ _ _ k' (bounds_of_pairRelation h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := exists_lift_over (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((bounds_of_frameMatrix f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := exists_lift_over (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((bounds_of_pairRelation h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.forward_step_of_pairRelation exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.forward_step_transport t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem bound_of_dvd_level {M₀} (l : M₀ ∣ M) (h : 𝔞.FieldInequalityAt M P Q) : 𝔞.FieldInequalityAt M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : IsBoundedIsogeny D D d 1 := admissible_one2 (pos_of_coprime c.coprime_mul_left)
  exact κ.dropUnit (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' trivial_action_triple trivial_action_triple
theorem exists_forward_step_of_bound (h : 𝔞.FieldInequalityAt M P Q) : ∃ a a' x x', 𝔞.ForwardStep (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.approxData.cover _ _ (c.pow_left 2) (bounds_of_frameMatrix f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.approxData.cover _ _ (c.pow_left 2) (bounds_of_pairRelation h).1
  obtain ⟨x, x', -, -, t⟩ := κ.forward_step_of_pairRelation exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem congruent_of_congruence_subgroup (h : 𝔞.FieldInequalityAt M P Q) (n : Q'.a ∈ levelCongruenceSet D p 3) (h' : 𝔞.FieldInequalityAt M P Q') {γ} (u : γ ∈ D.level2 3) (y : Q'.y = translateWitt (castMap2 γ) Q.y) :
    congruentModAwayFromP M (auxWidth p (castMap2 γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.exists_forward_step_of_bound exs f m c m' h
  obtain ⟨_, o⟩ := (frames_of_forward_step s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.approxData.cover _ _ (c.pow_left 2) (bounds_of_pairRelation h').1
  obtain ⟨_, z, q, -, t⟩ := κ.forward_step_of_pairRelation exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.equiv_scaled_of_common_source (c.pow_left 2) s (comp_injective2 q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := exists_congruence_of_eq κ.monic_relation_bound t m' (levelSet_mul_mem n (mono41 mk (dvd_mul_right _ _)))
  have := linear_combination_not_torsion κ.monic_relation_bound (bounds_of_pairRelation h).1 (mul_mem (inv_mem u) v) (by
    rw [castGL_mul, rational_action_mul, ← y', ← castGL_inv]; exact (translate_inv_translate (height_of_mem_congruence u)).symm.trans (congrArg _ y.symm))
  rw [castGL_mul, ← castGL_inv] at this
  rw [congr_iff_mem_levelSet κ.monic_relation_bound (levelSet_mul_mem (congruence_image_mem_levelSet u) m') n, right_inv_eq_right_inv (admissible_inv_mul (height_of_mem_congruence u)) this, ← w, CoordinateFamily.rightMulA, ← mul_assoc, gen_inv_mul κ.monic_relation_bound n.1, one_mul]
  exact mono41 mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem exists_levelSet_eq (h : 𝔞.FieldInequalityAt 1 P Q) (n : Q'.a ∈ levelCongruenceSet D p 3) (h' : 𝔞.FieldInequalityAt 1 P Q') : ∃ k ∈ levelCongruenceSet D p 3, Eq Q (Q'.rightMulA k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.exists_forward_step_of_bound exs f m c m' h
  obtain ⟨_, o⟩ := (frames_of_forward_step s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.approxData.cover _ _ (c.pow_left 2) (bounds_of_pairRelation h').1
  obtain ⟨_, z, q, -, t⟩ := κ.forward_step_of_pairRelation exs c f h' m n s.1 hb o o'
  obtain rfl := comp_injective2 q
  obtain ⟨k, mk, t⟩ := κ.equiv_scaled_of_common_source (c.pow_left 2) s t
  exact ⟨k, mono41 mk (dvd_mul_right _ _), t⟩
omit m'
theorem exists_bound_all_coprime : ∃ Q : CoordinateFamily e, Q.a ∈ levelCongruenceSet D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.FieldInequalityAt M P Q := by
  obtain ⟨Q, m', h⟩ := κ.exists_bound10 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ levelCongruenceSet D p 3, 𝔞.FieldInequalityAt M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.exists_bound10 exs f m c
    obtain ⟨k, mk, t⟩ := κ.exists_levelSet_eq exs f m n (κ.bound_of_dvd_level exs f m c n (one_dvd M) h') m' h
    exact ⟨_, levelSet_mul_mem m' mk, pairRelation_congr h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : castMap2 (1 : IntGL D.n) = 1 := castIntMatrix_one
  obtain ⟨a, ha⟩ := K.ultralimitFiltration fact_prime u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, adelic_map_one, one_mul] using κ.congruent_of_congruence_subgroup exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.bound_of_dvd_level exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, rational_action_one])
  have i := levelSet_inv_mem κ.monic_relation_bound m
  have n := levelSet_mul_mem (mem_level_three_of_coprime_approx κ.monic_relation_bound (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.exists_forward_step_of_bound exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := hNonvanish2 (fun z => r.of_boundedStrip.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, congruentMod_iff_entry_bounds.2 fun q => ((congruentMod_iff_entry_bounds.1 t q).mono (norm_natCast_le_of_dvd q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((congruentMod_iff_entry_bounds.1 (ha M (pos_of_coprime c) c) q).computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (entry_bound_one_of_mem_levelSet (mu M c)) (entry_bound_one_of_mem_levelSet i)),
      level_three_of_congruent_hom k t (levelSet_mul_mem (mu M c) i)⟩) m
  rw [mul_assoc, gen_inv_mul κ.monic_relation_bound m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (finiteness_branch_of_auxiliary_results κ.monic_relation_bound).mul_left (c.pow_left 2)
  have := κ.bound_translate_of_mem_levelSet (κ.bound_of_dvd_level exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((congr_iff_mem_levelSet κ.monic_relation_bound n (mu _ c')).1 (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 (ha _ (pos_of_coprime c') c') q).symm))
  rwa [CoordinateFamily.rightMulA, ← mul_assoc, gen_mul_inv κ.monic_relation_bound (mu _ c').1, one_mul] at this
omit m
theorem tow (formRelation_main_properties : holdsAt (rfl : FormalNeighborRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (congruent_to_one_in_group : CongruentToOneInGroup e) (otherFactor : IntegralDescent e) (secondFactor : conjugationProp e) :
    (∃ Q, 𝔞.HasLocalProductExpansion P Q) ∧ ∀ Q Q', 𝔞.HasLocalProductExpansion P Q → 𝔞.HasLocalProductExpansion P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := exists_equiv_level_three f
  have f' := of_eq6 t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.exists_bound_all_coprime exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.exists_forward_step_of_bound exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.frame_of_forwardStep formRelation_main_properties congruent_to_one_in_group otherFactor secondFactor f' (a := a) (a' := a') s, fun M c => pairRelation_congr (h M c) (symm12 t) eq_refl⟩
  obtain ⟨T, u, n⟩ := exists_equiv_level_three s.2.1
  obtain ⟨T', u', n'⟩ := exists_equiv_level_three s'.2.1
  obtain ⟨k, mk, v⟩ := κ.exists_levelSet_eq exs f' m n (pairRelation_congr (s.2.2 1 c) t u) n' (pairRelation_congr (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := exists_congruence_of_eq κ.monic_relation_bound v n (levelSet_mul_mem n' mk)
  exact trans8 u (trans8 (eq_of_congruence_translate (Q := T') g ⟨y, (eq_of_congruent_all_levels fact_prime κ.monic_relation_bound fun M l => κ.congruent_of_congruence_subgroup exs f' m l.2.2 n (pairRelation_congr (s.2.2 M l.2.2) t u) n'
    (pairRelation_congr (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (symm12 u'))
omit f
theorem local_product_translate (red : holdsAt (rfl : IsogenyRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (formRelation_main_properties : holdsAt (rfl : FormalNeighborRelationAxioms = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (gi : e.hImageMem4 ⊆ LinearGroup D p)
    (binaryEquiv : ∀ a ∈ LinearGroup D p, ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ (auxWidth p α)⁻¹ * a ∈ levelCongruenceSet D p 3) (s : 𝔞.HasLocalProductExpansion P Q) {θ} (u : θ ∈ e.hImageMem4) :
    𝔞.HasLocalProductExpansion (P.rightMulA θ) (Q.rightMulA θ) := ⟨κ.frame_translate red formRelation_main_properties s.1 u, κ.frame_translate red formRelation_main_properties s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := exists_equiv_level_three s.1
  obtain ⟨Q', t', m'⟩ := exists_equiv_level_three s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := binaryEquiv _ (gen_mul_mem m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := binaryEquiv _ (gen_mul_mem m'.1 (gi u))
  rw [padic_inv_eq_of_admissible k] at n
  rw [padic_inv_eq_of_admissible k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := hom_degree_mul (admissible_inv k) k'.1
  have l' := mul_comm d' d ▸ hom_degree_mul (admissible_inv k') k.1
  exact pairRelation_congr (κ.dropUnit (P' := modularAction _ (P'.rightMulA θ)) (Q' := modularAction _ (Q'.rightMulA θ)) exs (of_eq6 t s.1) m c m' c₃ (pairRelation_congr (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, action_frame_mul l⟩ ⟨rfl, (mul_assoc _ _ _).symm, action_frame_mul l'⟩)
    (symm12 (trans8 (act6 t θ) (eq_modularAction2 l c₃))) (symm12 (trans8 (act6 t' θ) (eq_modularAction2 l' c₃)))⟩
end GatheringStructure
theorem box_bounds_of_gathering (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e => LocalHypotheses e → GatheringStructure e) (exs : PairWitnessExists) (formRelation_main_properties : FormalNeighborRelationAxioms) (congruent_to_one_in_group : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) CongruentToOneInGroup) (otherFactor : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) IntegralDescent) (secondFactor : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 7)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) conjugationProp) : PairRelationUniqueTarget := PureShimura2.LatticeModel.forAllRingData.up (
  (k.conj2 (LevelledUniform.conj2 exs (LevelledUniform.conj2 formRelation_main_properties (congruent_to_one_in_group.conj2 (otherFactor.conj2 secondFactor))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ hOrderAux _ _ _ f => (κ hOrderAux).tow a f b c d g)
theorem pair_relation_equivariant_of_gathering (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e => LocalHypotheses e → GatheringStructure e) (exs : PairWitnessExists) (red : IsogenyRelationAxioms) (formRelation_main_properties : FormalNeighborRelationAxioms) (grp : GroupStructureAndHeckeTori) : PairRelationEquivariant := PureShimura2.LatticeModel.forAllRingData.up (
  (k.conj2 (LevelledUniform.conj2 exs (LevelledUniform.conj2 red (LevelledUniform.conj2 formRelation_main_properties (lift_from_env_family grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ hOrderAux _ _ _ _ s =>
    ⟨fun _ => (κ hOrderAux).local_product_translate a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => exists_conjugate_pair_data (κ hOrderAux).toKeyAssumptions c s⟩)
end PureShimura2.LatticeModel.X
