/- Reading edition
Uses a torus with root vectors and projectors to express the Killing form through root
values, then bounds denominators of the resulting graded projector at every valuation.
-/

import P.PureShimura.C.CentralizerSpansAndKillingDuality
import P.PureShimura.T.ToralSubalgebraRootData
import P.PureShimura.R.RootDecompositionAndKillingFormComparison

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
open Matrix PureShimura2.L PureShimura2.LT PureShimura2.LT.A.K PureShimura2.GeometricPointStabilizers.R PureShimura2.PadicLevelBounds
open Algebra (adjoin commute_of_mem_adjoin_self)
open GeometricPointStabilizers (centralizerSet toFamily2)
variable {n : ℕ} {L : LieLattice2 n} {e : SquareMatrix n ℂ} {S T : centralizerSet n ℂ} {s t : Vec2 n ℂ} (R : RootDecomposition L T)

theorem eq_of_agree_on_torus_and_roots {κ : Type} {M N : Matrix κ (Fin n) ℂ} (a : ∀ t ∈ T, M *ᵥ t = N *ᵥ t) (b : ∀ i, M *ᵥ R.z i = N *ᵥ R.z i) : M = N := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, a _ (R.dec y).1, mulVec_sum, mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (proj_mem_span_root R i y).elim fun c k => by rw [k, mulVec_smul, mulVec_smul, b])
theorem root_projector_action (f : Fin R.m → ℂ) : (∀ t ∈ T, (∑ i, f i • R.π i) *ᵥ t = 0) ∧ ∀ j, (∑ i, f i • R.π i) *ᵥ R.z j = f j • R.z j := by
  exact ⟨fun t m => by simp [sum_mulVec, smul_mulVec, proj_mulVec_torus_eq_zero R _ m], fun j => by simp [sum_mulVec, smul_mulVec, proj_mulVec_rootVec]⟩
theorem killing_eq_sum_root_products (p : s ∈ T) (q : t ∈ T) : bounded_generated_field_properties L s t = ∑ i, R.α i s * R.α i t := by
  have k : ∀ i, (R.π i).trace = 1 := fun i => by
    choose φ h using fun j => proj_mem_span_root R i (Pi.single j 1)
    have e : ∀ a j, R.π i a j = φ j * R.z i a := fun a j => by simpa using congrFun (h j) a
    obtain ⟨a, z : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (rootVec_ne_zero R i)
    refine mul_right_cancel₀ z (.trans ?_ ((congrFun (R.consequence_of_common_and_shared i).2.1 a).trans (one_mul _).symm))
    simp only [trace, diag_apply, mulVec, dotProduct, e, Finset.sum_mul, mul_right_comm]
  rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, eq_of_agree_on_torus_and_roots R (M := ad L ℂ s * ad L ℂ t) (N := ∑ i, (R.α i s * R.α i t) • R.π i) (fun y m => by
    rw [← mulVec_mulVec, (R.norm_charpoly_root_le t q).1 y m, mulVec_zero, (root_projector_action R _).1 y m]) fun j => by
    rw [← mulVec_mulVec, ((R.norm_charpoly_root_le t q).2 j).1, mulVec_smul, ((R.norm_charpoly_root_le s p).2 j).1, smul_smul, mul_comm,
      (root_projector_action R fun i => R.α i s * R.α i t).2]]
  simp [trace_sum, k]
theorem card_le_dim2 : R.m ≤ n := by
  have : LinearIndependent ℂ R.z := Fintype.linearIndependent_iff.2 fun g h i => by
    simpa [mulVec_sum, mulVec_smul, proj_mulVec_rootVec, rootVec_ne_zero R i] using congrArg (R.π i *ᵥ ·) h
  simpa using this.fintype_card_le_finrank
theorem selectionMatrix (p : s ∈ T) (ψ : ℂ → ℂ) (h : ψ 0 = 0) (k : ∀ μ, ψ μ * ψ μ = ψ μ) : ∑ i, ψ (R.α i s) • R.π i ∈ adjoin ℂ {ad L ℂ s} ∧
    (∑ i, ψ (R.α i s) • R.π i) * ∑ i, ψ (R.α i s) • R.π i = ∑ i, ψ (R.α i s) • R.π i := by
  obtain ⟨M, m, a⟩ := exists_mem_adjoin_eigen_action (ad L ℂ s) ψ
  obtain ⟨b, c⟩ := root_projector_action R fun i => ψ (R.α i s)
  exact ⟨Set.mem_of_eq_of_mem (eq_of_agree_on_torus_and_roots R (fun t q => by rw [b t q, a 0 t (((R.norm_charpoly_root_le s p).1 t q).trans (zero_smul ℂ t).symm), h, zero_smul])
    fun j => (c j).trans (a _ _ ((R.norm_charpoly_root_le s p).2 j).1).symm) m, eq_of_agree_on_torus_and_roots R (fun t q => by rw [← mulVec_mulVec, b t q, mulVec_zero])
      fun j => by rw [← mulVec_mulVec, c, mulVec_smul, c, smul_smul, k]⟩

section
variable {v : Val ℂ} {ι κ μ : Type}
theorem intCast_le_one4 (k : ℤ) : v.ν k ≤ 1 := by
  exact intCast_mem (⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩,
    fun a b => (v.add7 _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩, fun a => (v.ν.map_neg _).trans_le a⟩ : Subring ℂ) k
theorem intCast_smul {A : Matrix ι κ ℂ} (a : RationalPeriodMap v 1 A) (k : ℤ) : RationalPeriodMap v 1 ((k : ℂ) • A) := by
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (intCast_le_one4 k) (v.ν.nonneg _) (a i j))
theorem mul16 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : RationalPeriodMap v 1 A) (b : RationalPeriodMap v 1 B) : RationalPeriodMap v 1 (A * B) := by
  exact one_mul (1 : ℝ) ▸ a.mul b zero_le_one zero_le_one
theorem coordStepRel_spec {d : ℕ} {i : Fin R.m} (h : IdempotentsBoundedDenominator v d (adjoin ℂ {ad L ℂ (R.c i)})) (l : Fin n) :
    v.ν (d * bounded_generated_field_properties L (R.c i) (Pi.single l 1)) ≤ 1 := by
  classical
  have p := coroot_mem_torus2 R i
  have e : ad L ℂ (R.c i) = ∑ k ∈ (Finset.univ.image (R.A i)).erase 0, (k : ℂ) •
      ∑ j, (if R.α j (R.c i) = k then 1 else 0 : ℂ) • R.π j := eq_of_agree_on_torus_and_roots R (fun t q => by
    rw [sum_mulVec]
    simp only [(R.norm_charpoly_root_le _ p).1 t q, smul_mulVec, (root_projector_action R _).1 t q, smul_zero, Finset.sum_const_zero])
    fun j => by
      rw [sum_mulVec]
      simp only [((R.norm_charpoly_root_le _ p).2 j).1, smul_mulVec, (root_projector_action R _).2, root_eval_coroot, Int.cast_inj]
      by_cases z : R.A i j = 0 <;> simp [z]
  rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc]
  refine nu_sum_le _ zero_le_one fun a _ => mul16 (fun a b => ?_) (fun a b => ?_) a a
  · rw [e, Finset.smul_sum, Matrix.sum_apply]
    refine nu_sum_le _ zero_le_one fun k m => ?_
    obtain ⟨x, y⟩ := selectionMatrix R p (fun μ => if μ = k then 1 else 0) (if_neg (Int.cast_ne_zero.2 (Finset.ne_of_mem_erase m)).symm)
      fun μ => by split_ifs <;> simp
    rw [smul_comm]
    exact intCast_smul (h _ x y) k a b
  · rw [show ad L ℂ (Pi.single l 1) a b = (L.c l a b : ℤ) by simp [ad, Pi.single_apply]]
    exact intCast_le_one4 _

variable (σ : hasBoundedSpanningSet L S) (hGrading3 : HasIntegralGrading L e S) (z : ∀ b, (∀ t ∈ S ⊓ T, ad L ℂ t *ᵥ b = 0) → b ∈ S ⊔ natSmulCancels L S)
include σ hGrading3
theorem mulVec_eq_zero_of_mem (m : s ∈ natSmulCancels L S) : e *ᵥ s = 0 := by
  exact σ.auxNode fun y => (hGrading3.2.1 s y).trans (σ.remaining_condition s (mem_centralizer_iff4.1 m) _ (hGrading3.le y))
theorem scaling_zero_iff_components : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a := by
  exact fun a h => hGrading3.stabilizer_proj_eq_of_cond_indep σ (σ.sub a (hGrading3.mem_hom_iff_intertwines.2 h))
include z R
theorem ad_commute_projector : ∀ t ∈ T, ad L ℂ t * e = e * ad L ℂ t := by
  intro t m
  obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (z t fun u k => (R.norm_charpoly_root_le u k.2).1 t m)
  exact hGrading3.stabilizer_proj_eq_of_cond_indep σ fun w k => by rw [ad_add, add_mulVec, ad_swap_eq_zero (mem_centralizer_iff4.1 q w k), add_zero]; exact σ.sub y p w k
theorem exists_idempotent_in_adjoin : ∃ s ∈ S ⊓ T, ∃ ρ ∈ adjoin ℂ {ad L ℂ s}, ρ * ρ = ρ ∧ (∀ t ∈ T, ρ *ᵥ t = 0) ∧ ∀ j, ρ *ᵥ R.z j = e *ᵥ R.z j := by
  classical
  have c : ∀ i, e *ᵥ R.z i = R.z i → R.c i ∈ S ⊓ T := fun i h => ⟨hGrading3.mem_hom_iff_intertwines.2 (idem_fix_coroot R hGrading3.1 (scaling_zero_iff_components σ hGrading3) (ad_commute_projector R σ hGrading3 z) h), coroot_mem_torus2 R i⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S ⊓ T)
    (fun p : {i // e *ᵥ R.z i = R.z i} × Option {j // e *ᵥ R.z j = 0} => R.α p.1 - p.2.elim 0 fun j => R.α j) (by
      rintro ⟨⟨i, h⟩, _ | ⟨j, k⟩⟩
      · exact ⟨_, c i h, by simp [root_eval_own_coroot]⟩
      by_contra q
      replace q : ∀ t ∈ S ⊓ T, R.α i t = R.α j t := fun t m => by_contra fun u => q ⟨t, m, sub_ne_zero.2 u⟩
      have f := idem_fix_negRoot R hGrading3.1 (scaling_zero_iff_components σ hGrading3) (ad_commute_projector R σ hGrading3 z) h
      obtain ⟨y, p, w, o, u⟩ := Submodule.mem_sup.1 (z (ad L ℂ (R.z (R.conjIndex2 i)) *ᵥ R.z j) fun t m => by
        rw [base_scale_input, ((R.norm_charpoly_root_le t m.2).2 _).1, ((R.norm_charpoly_root_le t m.2).2 _).1, ((R.norm_charpoly_root_le t m.2).2 _).2, q t m, ad_smul, smul_mulVec, mulVec_smul,
          neg_smul, neg_add_cancel])
      have := congrArg (e *ᵥ ·) u
      simp only [mulVec_add, mulVec_eq_zero_of_mem σ hGrading3 o, hGrading3.mem_hom_iff_intertwines.1 p, ← mulVec_comm_of_commute2 (scaling_zero_iff_components σ hGrading3 _ f), k, mulVec_zero, add_zero] at this
      rw [this, zero_add] at u
      refine lowest_weight_contradiction (sl2_triple_root_commutators R i).1 (sl2_triple_root_commutators R i).2.1 (rootVec_ne_zero R j) 2 (by rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 j).1, ← q _ (c i h), root_eval_own_coroot])
        (eq_zero_of_orthogonal_centralizer σ (u ▸ o) fun x r => by rw [bounded_generated_field_properties, killing_ad_mulVec_left, mem_centralizer_iff4.1 r _ (hGrading3.mem_hom_iff_intertwines.2 f), mulVec_zero, dotProduct_zero, neg_zero]) fun l => ?_
      norm_cast
      positivity)
  obtain ⟨x, y⟩ := selectionMatrix R m.2 (fun μ => if ∃ i, e *ᵥ R.z i = R.z i ∧ R.α i s = μ then 1 else 0)
    (if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, none) ((sub_zero _).trans q)) fun μ => by split_ifs <;> simp
  refine ⟨s, m, _, x, y, (root_projector_action R _).1, fun j => ((root_projector_action R _).2 j).trans ?_⟩
  obtain k | k := idem_rootVec_fixed_or_zero R hGrading3.1 (ad_commute_projector R σ hGrading3 z) j
  · rw [if_pos ⟨j, k, rfl⟩, one_smul, k]
  · rw [if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, some ⟨j, k⟩) (sub_eq_zero.2 q), zero_smul, k]
theorem change_support_weight_bound (m : s ∈ S ⊓ T) (h : ∀ i, e *ᵥ R.z i = R.z i → bounded_generated_field_properties L (R.c i) s = 0) : s = 0 := by
  have k : ∀ i, ∀ t ∈ T, bounded_generated_field_properties L (R.c i) t = R.α i t * bounded_generated_field_properties L (R.z (R.conjIndex2 i)) (R.z i) := fun i t p => by
    rw [bounded_generated_field_properties, RootDecomposition.c, killing_ad_mulVec_left, ad_mul_vec_antisymm, ((R.norm_charpoly_root_le t p).2 i).1, mulVec_neg, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have : ad L ℂ s * e = 0 := eq_of_agree_on_torus_and_roots R (fun t p => by
    rw [← mulVec_mulVec, (R.norm_charpoly_root_le s m.2).1 _ (proj_mulVec_mem_torus R (ad_commute_projector R σ hGrading3 z) p), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain q | q := idem_rootVec_fixed_or_zero R hGrading3.1 (ad_commute_projector R σ hGrading3 z) i
      · rw [q, ((R.norm_charpoly_root_le s m.2).2 i).1, (mul_eq_zero.1 ((k i s m.2).symm.trans (h i q))).resolve_right fun u => ?_, zero_smul]
        have := (killing_eq_sum_root_products R (coroot_mem_torus2 R i) (coroot_mem_torus2 R i)).symm.trans (k i _ (coroot_mem_torus2 R i))
        simp only [u, mul_zero, root_eval_coroot] at this
        norm_cast at this
        simpa [cartan_diag_eq_two2] using (Finset.sum_mul_self_eq_zero_iff _ _).1 this i (Finset.mem_univ i)
      · rw [q, mulVec_zero]
  exact σ.newNodes m.1 (σ.remaining_condition s fun a p => ad_swap_eq_zero (by rw [← hGrading3.mem_hom_iff_intertwines.1 p, mulVec_mulVec, this, zero_mulVec]))
theorem integral_scaled_idempotent {d : ℕ} (h : ∀ t ∈ S ⊓ T, IdempotentsBoundedDenominator v d (adjoin ℂ {ad L ℂ t})) :
    RationalPeriodMap v 1 ((((n.factorial * (n * (n * n) + 1) ^ n).factorial * (killingMatrix2 L ℤ).det.natAbs * d ^ 2 : ℕ) : ℂ) • e) := by
  classical
  obtain ⟨s, m, ρ, r1, r2, hNormalized, hRhoSpec⟩ := exists_idempotent_in_adjoin R σ hGrading3 z
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ fun i : {i // e *ᵥ R.z i = R.z i} => R.c i
  have := Fintype.ofInjective a a1
  have cs : ∀ p, R.c (a p) ∈ S ⊓ T := fun p => ⟨hGrading3.mem_hom_iff_intertwines.2 (idem_fix_coroot R hGrading3.1 (scaling_zero_iff_components σ hGrading3) (ad_commute_projector R σ hGrading3 z) (a p).2), coroot_mem_torus2 R _⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix κ κ ℤ, ∀ p q, G p q = ∑ j, R.A (a p) j * R.A (a q) j := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : Matrix κ (Fin n) ℂ, (∀ u, Hᵀ *ᵥ u = ∑ p, u p • R.c (a p)) ∧
      ∀ x p, ((H * killingMatrix2 L ℂ) *ᵥ x) p = bounded_generated_field_properties L (R.c (a p)) x := ⟨of fun p => R.c (a p), fun u => funext fun l => by
    simp [mulVec, dotProduct, mul_comm], fun x p => congrFun (mulVec_mulVec x _ _).symm p⟩
  have h3 : ∀ u, (H * killingMatrix2 L ℂ) *ᵥ Hᵀ *ᵥ u = (Int.castRingHom ℂ).mapMatrix G *ᵥ u := fun u => funext fun p => by
    simp only [h2, h1, bounded_generated_field_properties, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, killing_eq_sum_root_products R (cs _).2 (cs _).2, root_eval_coroot]
    simp [mulVec, dotProduct, g, mul_comm]
  have h4 : ∀ u, Hᵀ *ᵥ u ∈ S ⊓ T := fun u => h1 u ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (cs p)
  have k : ∀ w ∈ S ⊓ T, (H * killingMatrix2 L ℂ) *ᵥ w = 0 → w = 0 := fun w p q => change_support_weight_bound R σ hGrading3 z p fun i o =>
    (Submodule.span_le (p := LinearMap.ker ((killingForm2 L).flip w))).2 (Set.range_subset_iff.2 fun l => (h2 w l).symm.trans (congrFun q l))
      (a2.ge (Submodule.subset_span ⟨⟨i, o⟩, rfl⟩))
  have hDetNeZero : G.det ≠ 0 := fun q => by
    obtain ⟨u, u0, u1⟩ := exists_mulVec_eq_zero_iff.2 (((Int.castRingHom ℂ).map_det G).symm.trans (by rw [q, map_zero]))
    exact u0 (funext (Fintype.linearIndependent_iff.1 a3 u ((h1 u).symm.trans (k _ (h4 u) ((h3 u).trans u1)))))
  have id : (G.det : ℂ) • e = (G.det : ℂ) • ρ + Hᵀ * ((Int.castRingHom ℂ).mapMatrix G.adjugate * (H * killingMatrix2 L ℂ)) := eq_of_agree_on_torus_and_roots R (fun t p => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, hNormalized t p, smul_zero, zero_add, ← mulVec_mulVec, ← sub_eq_zero]
    refine k _ (sub_mem (Submodule.smul_mem _ _ ⟨hGrading3.le t, proj_mulVec_mem_torus R (ad_commute_projector R σ hGrading3 z) p⟩) (h4 _)) ?_
    rw [mulVec_sub, h3, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul, sub_eq_zero]
    exact congrArg _ (funext fun q => by rw [h2, h2, ← hGrading3.2.1, hGrading3.mem_hom_iff_intertwines.1 (cs q).1])) fun j => by
      rw [add_mulVec, smul_mulVec, smul_mulVec, hRhoSpec, ← mulVec_mulVec, ← mulVec_mulVec, show (H * killingMatrix2 L ℂ) *ᵥ R.z j = 0 from
        funext fun q => (h2 _ q).trans (mul_left_cancel₀ two_ne_zero (by
          rw [← root_eval_own_coroot R j, ← smul_eq_mul, bounded_generated_field_properties, ← dotProduct_smul, ← mulVec_smul, ← ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R j)).2 j).1, ← neg_inj,
            ← killing_ad_mulVec_left, (R.norm_charpoly_root_le _ (coroot_mem_torus2 R j)).1 _ (cs q).2]
          simp)), mulVec_zero, mulVec_zero, add_zero]
  have y : RationalPeriodMap v 1 ((d : ℂ) • (H * killingMatrix2 L ℂ)) := fun p l => by
    simpa [← h2] using coordStepRel_spec R (h _ (cs p)) l
  obtain ⟨q, hq⟩ : G.det * (killingMatrix2 L ℤ).det ∣ ((n.factorial * (n * (n * n) + 1) ^ n).factorial * (killingMatrix2 L ℤ).det.natAbs : ℕ) := by
    rw [Nat.cast_mul]
    refine mul_dvd_mul (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hDetNeZero) ?_)))
      (Int.dvd_natAbs.2 dvd_rfl)
    have c : Fintype.card κ ≤ n := a3.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ)
    have := det_le (A := G) (abv := AbsoluteValue.abs) (x := (n * (n * n) + 1 : ℕ)) fun p q => by
      rw [g]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (n * n : ℤ) fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul ((R.co _).2.2 j).2 ((R.co _).2.2 j).2 (abs_nonneg _) n.cast_nonneg))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (card_le_dim2 R)).trans (Nat.le_succ _)
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul (Nat.factorial_le c) (Nat.pow_le_pow_right (Nat.succ_pos _) c))
  have u : (Int.castRingHom ℂ).mapMatrix (killingMatrix2 L ℤ).adjugate * (H * killingMatrix2 L ℂ)ᵀ = ((killingMatrix2 L ℤ).det : ℂ) • Hᵀ := by
    rw [transpose_mul, show (killingMatrix2 L ℂ)ᵀ = (Int.castRingHom ℂ).mapMatrix (killingMatrix2 L ℤ) from matrix_ext_of_dot_mul_vec fun a b => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, killing_symm]; rfl, ← Matrix.mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.one_mul]
  convert intCast_smul ((intCast_smul (h s m ρ r1 r2) (G.det * (killingMatrix2 L ℤ).det * d)).add (mul16 (mul16 (A := (Int.castRingHom ℂ).mapMatrix (killingMatrix2 L ℤ).adjugate)
    (B := ((d : ℂ) • (H * killingMatrix2 L ℂ))ᵀ) (fun _ _ => intCast_le_one4 _) fun i j => y j i) (mul16 (A := (Int.castRingHom ℂ).mapMatrix G.adjugate)
      (fun _ _ => intCast_le_one4 _) y))) q using 1
  rw [Nat.cast_mul, ← Int.cast_natCast, hq, transpose_smul, Matrix.mul_smul, u, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← sub_eq_iff_eq_add'.2 id]
  push_cast
  module
end

theorem consequence_of_common_and_shared (minLie : F.MinimalLieDomainProperties) : BoundedInvariantProjector := by
  refine fun D => ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (killingMatrix2 D.L ℤ).det.natAbs, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P invLambdaPow realSquareMatrix hRangeSubset id p => ?_⟩
  obtain ⟨hTraceBounds, hTopGram⟩ := centralizer_split_of_minimal minLie D U y a invLambdaPow realSquareMatrix hRangeSubset
  have σ := semisimple_complexSpan invLambdaPow.1 ((minLie D _ y).2 invLambdaPow).2.1.ge
  obtain ⟨e, hGrading3 : HasIntegralGrading D.L e _⟩ := proj (M := degreeBlock (toFamily2 D U)) fun w => σ.newNodes
  obtain ⟨T, t1, t2⟩ := exists_self_normalizing_abelian_subspace D.mem (diagonalizable_of_separable_minpoly hRangeSubset.2.1)
  obtain ⟨R⟩ := root_system_of_toral _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := integral_scaled_idempotent R σ hGrading3 (fun b h => sup_le_sup inf_le_left degreeBlock_center_eq.le (hTopGram b fun s m => h s ⟨m.1, t2 (mem_normalizer_iff4.2 fun t q =>
    Set.mem_of_eq_of_mem (hTraceBounds t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (hRangeSubset.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, bounded_generated_field_properties D.L (hLowBound3 _ a) (hLowBound3 _ b) = (a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [hLowBound3, killingMatrix2, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.newNodes (sub_mem (Submodule.smul_mem _ (N : ℂ) (hGrading3.le (hLowBound3 _ (matrixCentralizer (Pi.single j 1))))) (mem_degreeBlock2 p1))
      ((span_le_of_real_mem (S := LinearMap.ker (killingForm2 D.L _))).2 fun x m => show bounded_generated_field_properties D.L _ _ = 0 by
        rw [← hGrading3.mem_hom_iff_intertwines.1 (mem_degreeBlock2 p1), ← mulVec_smul, ← mulVec_sub, hGrading3.2.1, hGrading3.mem_hom_iff_intertwines.1 (mem_degreeBlock2 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [hLowBound3, matrixCentralizer, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))

theorem gradedProjector (B : SquareMatrix n ℂ) (ψ : ℂ → ℂ) (h : ∀ μ, ψ μ = 0 ∨ ψ μ = 1) : ∃ π ∈ adjoin ℂ {B}, π * π = π ∧ ActsByFunctionOnEigen B π ψ := by
  obtain ⟨M, m, a⟩ := exists_mem_adjoin_eigen_action B ψ
  have c := (commute_of_mem_adjoin_self m).symm
  obtain ⟨k, hk⟩ := isNilpotent_of_spectrum_zero (A := M - M ^ 2) fun μ t => by
    obtain ⟨w, hWitness, p, χ, q⟩ := exists_common_eigenvector (c.sub_left (c.pow_left 2)) t
    rw [sub_mulVec, pow_two, ← mulVec_mulVec, a χ w q, mulVec_smul, a χ w q] at p
    rcases h χ with r | r <;> simpa [r, hWitness] using p.symm
  refine ⟨_, mem_adjoin_trans m (Polynomial.aeval_mem_adjoin_singleton ℂ (p := 1 - (1 - .X ^ (k + 1)) ^ (k + 1)) M), ?_, fun μ w q =>
    (aeval_actsByEval M _ _ w (a μ w q)).trans (by rcases h μ with r | r <;> simp [r])⟩
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact isIdempotentElem_one_sub_one_sub_pow_pow M _ (by rw [pow_succ, hk, zero_mul])
theorem estimates_of_bounded_fibers : UnitOrbitFiniteness := by
  classical
  intro n n' L L' T R e e' ψ δ 𝒜 _ ⟨⟨e1, _, e2, _⟩, _, p1, _, p2⟩ h hm π m i
  obtain ⟨f, hf⟩ := exists_eigenfunction_of_mem_adjoin m
  have c := fun s k => (h s k).1
  choose χ hχ using fun j => eq_smul_rootVec_of_eigen R j (y := δ *ᵥ R.z j) fun s k => by
    conv_lhs => rw [← (h s k).2.1, ← harm.monoElt hm, ((R.norm_charpoly_root_le s k).2 j).1, mulVec_smul]
  obtain ⟨b, hbMem, hbNeZero⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Fin R.m × Option (Fin R.m) // p.2 ≠ some p.1} => R.α p.1.1 - p.1.2.elim 0 R.α) (by
      rintro ⟨⟨j, _ | l⟩, k⟩
      · simpa using exists_torus_root_ne_zero R j
      · simpa [sub_ne_zero] using exists_torus_separating_roots R j l fun q => k (congrArg _ q.symm))
  have q : ψ * ad L ℂ b = ad L' ℂ (ψ *ᵥ b) * ψ := by
    conv_lhs => rw [← p1, Matrix.mul_assoc, ← c b hbMem, show ad L ℂ b * e = ad L ℂ (e *ᵥ b) * e from eq_of_agree_on_torus_and_roots R (fun t k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (R.norm_charpoly_root_le b hbMem).1 _ (proj_mulVec_mem_torus R c k), (R.norm_charpoly_root_le _ (proj_mulVec_mem_torus R c hbMem)).1 _ (proj_mulVec_mem_torus R c k)]) fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        obtain k | k := idem_rootVec_fixed_or_zero R e1 c j
        · rw [k, ((R.norm_charpoly_root_le b hbMem).2 j).1, ((R.norm_charpoly_root_le _ (proj_mulVec_mem_torus R c hbMem)).2 j).1, root_eval_proj_torus R e2 c k hbMem]
        · rw [k, mulVec_zero, mulVec_zero], ← Matrix.mul_assoc, p2, Matrix.mul_assoc, p1]
  obtain ⟨π', a1, a2, a3⟩ := gradedProjector (ad L' ℂ (ψ *ᵥ b)) (fun μ => if μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1 then 1 else 0)
    fun μ => by split_ifs <;> simp
  have k : ∀ (μ ν : ℂ) w, ad L ℂ b *ᵥ w = μ • w → δ *ᵥ w = ν • w → ((μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1) ↔ f ν = 1) →
      (ψ * π) *ᵥ w = (π' * ψ) *ᵥ w := fun μ ν w x y o => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a3 μ _ (by rw [mulVec_mulVec, ← q, ← mulVec_mulVec, x, mulVec_smul]), ← mulVec_smul]
    simp only [o]
    split_ifs with u
    · rw [hf ν w y, u]
    · refine congrArg _ (((smul_eq_zero.1 (?_ : (f ν - 1) • π *ᵥ w = 0)).resolve_left (sub_ne_zero.2 u)).trans (zero_smul _ _).symm)
      rw [sub_smul, one_smul, ← mulVec_smul, ← hf ν w y, mulVec_mulVec, i, sub_self]
  refine ⟨π', Algebra.adjoin_le (Set.singleton_subset_iff.2 (h b hbMem).2.2) a1, a2, eq_of_agree_on_torus_and_roots R (fun t o => k 0 1 t
    (((R.norm_charpoly_root_le b hbMem).1 t o).trans (zero_smul ℂ t).symm) ((h t o).2.1.trans (one_smul ℂ t).symm) ⟨fun u => u.elim And.right
      fun ⟨j, x, _⟩ => (hbNeZero ⟨(j, none), nofun⟩ ((sub_zero _).trans x)).elim, fun u => .inl ⟨rfl, u⟩⟩) fun j => k _ _ _
    ((R.norm_charpoly_root_le b hbMem).2 j).1 (hχ j) ⟨fun u => u.elim (fun x => (hbNeZero ⟨(j, none), nofun⟩ ((sub_zero _).trans x.1)).elim) fun ⟨l, x, y⟩ =>
      by_contra fun r => hbNeZero ⟨(l, some j), fun t => r (Option.some.inj t ▸ y)⟩ (sub_eq_zero.2 x), fun u => .inr ⟨j, rfl, u⟩⟩⟩

end PureShimura2.EffectiveLieBound.CentralizersAndDiscriminants
