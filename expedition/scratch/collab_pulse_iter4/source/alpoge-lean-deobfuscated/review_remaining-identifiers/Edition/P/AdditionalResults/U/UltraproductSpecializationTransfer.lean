/- Reading edition
Transfers polynomial relations, evaluations and bihomogeneity between an ultrapower field
and its coordinate specializations along the hyperfilter, then assembles these facts into
the tail-control resolution step.
-/

import P.AdditionalResults.U.UniformOrbitLineBound
import P.AdditionalResults.L.LimitFieldSpecializationLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
noncomputable section

theorem eventually_imp_of_eventually_imp {p q : ℕ → Prop} (h : (∀ᶠ n in hyperfilterNat, p n) → ∀ᶠ n in hyperfilterNat, q n) : ∀ᶠ n in hyperfilterNat, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace DescentSequence
variable {δ : ℕ} (S : DescentSequence δ) {τ τ' : Type}
theorem vanishes_iff_eventually_vanishes {R : Finset (MvPolynomial PointParamIndex S.LimitAlgebraicClosure)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    SystemVanishes R y s ↔ ∀ᶠ n in hyperfilterNat, VanishesOnSystemAt R (S.specializePoly n) (germFamilyRep n y) (germFamilyRep n s) := by
  unfold VanishesOnSystemAt
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.aeval_eq_zero_iff_eventually_specialize.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show germFamilyRep n (Sum.elim y s) = Sum.elim (germFamilyRep n y) (germFamilyRep n s) from funext fun i => by cases i <;> rfl]
theorem eventually_specialize_aeval_eq_eval [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.LimitAlgebraicClosure) :
    ∀ᶠ n in hyperfilterNat, germFamilyRep n (fun i => aeval y (A i)) = fun i => eval (germFamilyRep n y) (S.specializePoly n (A i)) :=
  (eventually_all.2 fun i => S.specialize_aeval y (A i)).mono fun _ => funext
theorem specializePoly_coeff_mem {G : MvPolynomial τ S.LimitAlgebraicClosure} {n : ℕ} {F : IntermediateField ℚ Qbar}
    (h : ∀ a ∈ G.coeffs, germRep (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.specializePoly n G).coeff α ∈ F := by
  rw [specializePoly, slice_coeff]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem isBihomogeneous_specialize {P : MvPolynomial PointParamIndex S.LimitAlgebraicClosure} {e : ℕ × ℕ} (h : isBihomogeneous P e) (n : ℕ) : isBihomogeneous (S.specializePoly n P) e :=
  fun _ a => h.map (algebraMap S.LimitAlgebraicClosure Q) (coeff_ne_zero_of_component a)
theorem sumElim_mem_range (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : PointParamIndex) :
    Sum.elim (point2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (eval_map_comp2 _ _ _).symm⟩, ⟨_, rfl⟩]
end DescentSequence

theorem tail_control_resolution_holds : RigidityFromPreperiodicCount := fun pp δ S f hf j l ψ R A e coordStepRel_spec hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := uniform_degenerate_orbit_lines pp coordStepRel_spec.pos.2
  choose! coefficientData2 hP using coordStepRel_spec.existsDegree
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := exists_degree_threshold (R.sup fun P => (coefficientData2 P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in hyperfilterNat, germFamilyRep n ((f.pow l).map_mem2 y) = ((S.d n).f.up (S.d n).σ)^[l] (germFamilyRep n y) := fun y =>
    ((S.eventually_specialize_aeval_eq_eval y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in hyperfilterNat, ∀ z : PointParamIndex → Qbar, VanishesOnSystemAt R (S.specializePoly n) (z ∘ .inl) (z ∘ .inr) →
      VanishesOnSystemAt R (S.specializePoly n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.specializePoly n (ψ.F i)) :=
    eventually_forall_of_germ fun z : PointParamIndex → Q => eventually_imp_of_eventually_imp fun q => by
      filter_upwards [S.vanishes_iff_eventually_vanishes.1 (coordStepRel_spec.hUpper14 (z ∘ .inl) (z ∘ .inr) (S.vanishes_iff_eventually_vanishes.2 q)), h0 (z ∘ .inl),
        S.eventually_specialize_aeval_eq_eval (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (VanishesOnSystemAt R (S.specializePoly n)) b c).mp a
  have h2 : ∀ᶠ n in hyperfilterNat, ∀ z : PointParamIndex → Qbar, (∀ s, VanishesOnSystemAt R (S.specializePoly n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      VanishesOnSystemAt R (S.specializePoly n) (z ∘ .inl) (z ∘ .inr) := eventually_forall_of_germ fun z : PointParamIndex → Q => eventually_imp_of_eventually_imp fun q =>
    S.vanishes_iff_eventually_vanishes.1 (coordStepRel_spec.base' (z ∘ .inl) (z ∘ .inr) fun s => S.vanishes_iff_eventually_vanishes.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (VanishesOnSystemAt R (S.specializePoly n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in hyperfilterNat, ∀ s : Fin 2 → Qbar, (∀ i, eval s (S.specializePoly n (ψ.F i)) = 0) → s = 0 :=
    eventually_forall_of_germ fun s : Fin 2 → Q => eventually_imp_of_eventually_imp fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.eval_ne_zero s0 (funext fun i =>
        S.aeval_eq_zero_iff_eventually_specialize.2 (q.mono fun _ a => a i))
      exact eventually_rep_zero.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in hyperfilterNat, ∀ z : PointParamIndex → Qbar, (∃ t ∈ (S.d n).C.X (S.level2 n j),
      z = Sum.elim (point2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      VanishesOnSystemAt R (S.specializePoly n) (z ∘ .inl) fun i => eval z (S.specializePoly n (A i)) := eventually_forall_of_germ fun z : PointParamIndex → Q => eventually_imp_of_eventually_imp fun q => by
    let z' : PointParamIndex → S.LimitAlgebraicClosure := fun i => ⟨z i, S.mem_algClosure_of_eventually_range (q.mono fun n ⟨t, _, a⟩ => by
      have := S.sumElim_mem_range n j t i
      rwa [← a] at this)⟩
    have w := (systemVanishes_algebraMap_iff (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.LimitAlgebraicClosure Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.coe_eval_eq_aeval2 z' (A i)] at w
    exact ((S.vanishes_iff_eventually_vanishes.1 w).and (S.eventually_specialize_aeval_eq_eval z A)).mono fun n a => (congrArg (VanishesOnSystemAt R (S.specializePoly n) _) a.2).mp a.1
  have key : ∀ᶠ n in hyperfilterNat, (∀ t s, VanishesOnSystemAt R (S.specializePoly n) (point2 (S.ι n j) t) s) ∨ ∃ c : Fin 2 → Qbar, c ≠ 0 ∧
      ∀ t : Fin 2 → Qbar, ∑ i, c i * eval (Sum.elim (point2 (S.ι n j) t) t) (S.specializePoly n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.eventually_index_shift j 0, eventually_ge n₀] with n h1 h2 h3 h4 ext mem level2 ge
    obtain ⟨T, card, hTSpec, hT⟩ := pre (E n).F (algebraMap _ Qbar) (fun i => S.specializePoly n (ψ.F i))
      (fun i => S.specialize_isHomogeneous (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.specializePoly_coeff_mem (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.level2 n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.toHomogeneousSelfMap2.map (S.d n).σ).act2 from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine vanishes_or_linear_relation ((S.d n).f.toHomogeneousSelfMap2.map (S.d n).σ) (S.prob n j).hom.1 ((generalPosition_image_iff (S.d n).σ).2 ((S.d n).C.gen _ le).1) coordStepRel_spec.pos.1 ?_
      (fun P r => ⟨coefficientData2 P, Finset.le_sup (f := fun P => (coefficientData2 P).1) r, S.isBihomogeneous_specialize (hP P r) n⟩)
      (ψ := fun s i => eval s (S.specializePoly n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.isBihomogeneous_specialize (hA i) n) hTSpec ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).one_le_degree2 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.prob n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have hEval : point2 (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.level2 n j)).ι i) :=
        funext fun i => eval_map_comp2 _ _ _
      have it := fun a => (congrArg _ hEval).trans (map_iterate_comp (S.d n).f.toHomogeneousSelfMap2 (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((comp_smul3 _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (point2 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.specializePoly n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.specializePoly_coeff_mem (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.sumElim_mem_range n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (systemVanishes_algebraMap_iff (L := Q)).1 (S.vanishes_iff_eventually_vanishes.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (VanishesOnSystemAt R (S.specializePoly n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := exists_germ_vector c
  refine .inr (descend_linear_relation2 (algebraMap S.LimitAlgebraicClosure Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (eventually_rep_zero (K := Qbar))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.LimitAlgebraicClosure Q (eval z (A 0)) = _ from S.coe_eval_eq_aeval2 z _,
    show algebraMap S.LimitAlgebraicClosure Q (eval z (A 1)) = _ from S.coe_eval_eq_aeval2 z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine eq_zero_iff_eventually.2 ?_
  filter_upwards [hc, e', hz, eventually_out_add (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), eventually_out_mul (c' 0) (aeval w (A 0)),
    eventually_out_mul (c' 1) (aeval w (A 1)), S.specialize_aeval w (A 0), S.specialize_aeval w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 add_le_mul_add_div mul_add_sq_le_pow hRAux2
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ mul_add_sq_le_pow)) (add_le_mul_add_div.trans (congrArg _ hRAux2))).trans this)

end
end SupplementaryConditions.TraceForms
