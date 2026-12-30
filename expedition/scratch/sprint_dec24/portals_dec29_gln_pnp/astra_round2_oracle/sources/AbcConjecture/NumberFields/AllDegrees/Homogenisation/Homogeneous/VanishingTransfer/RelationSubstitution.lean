import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.RelationSubstitution

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT kap bK ptNu dehom nuH homogenisingSubst t0 ptNu_inl ptNu_tT ptNu_place truncate_inverseSeries_mul_pow
  dehom_X_t0 dehom_X_of_ne coeff_zero_nu_eq_zero)

namespace RelPhiW

variable {ι : Type} {s : ℕ}

theorem eval_mul_eq_mul_eval_homogenisation {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : Tw' ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt tT ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (homR (s := s) w E U) := by
  classical
  have h1 : pt tT * b 1 = 1 := by rw [mul_comm, ← pow_one (pt tT), hb]
  have hu : IsUnit (pt tT) := ⟨⟨pt tT, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [homR, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt tT ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt tT ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt tT ^ (E - Finsupp.weight w a) * pt tT ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt tT ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem map_comp_map_C (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end RelPhiW

open RelPhiW in
theorem relPhiW : RelPhiW := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have htr : ∀ x y : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htr
    have hfun : ∀ l : ι, WittVector.truncate n (WittVector.map (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ).toRingHom
        (uni p (fun _ : ι => n) (JetTheory.Kb p) l)) =
        WittVector.truncate n (ptNu (s := s) (φ := Unit) p (JetTheory.Kb p) n (Sum.inl l)) *
          WittVector.truncate n (bK (s := s) (φ := Unit) p (JetTheory.Kb p) n (kap n k τ l)) := by
      intro l
      rw [← map_mul, ptNu_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (uni p (fun _ : ι => n) (JetTheory.Kb p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [uni, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, homogenisingSubst, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ).toRingHom
          (relVec p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (ptNu (s := s) (φ := Unit) p (JetTheory.Kb p) n (Sum.inl l)) *
              WittVector.truncate n (bK (s := s) (φ := Unit) p (JetTheory.Kb p) n (kap n k τ l))) (ρ i) := by
          rw [relVec, eval₂_comp_left, eval₂_comp_left, map_comp_map_C]
          simp only [Function.comp_def, hfun]
      _ = WittVector.truncate n (bK (s := s) (φ := Unit) p (JetTheory.Kb p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ ptNu (s := s) (φ := Unit) p (JetTheory.Kb p) n)
              (homR (s := s) (kap n k τ) (E i) (ρ i)) :=
          eval_mul_eq_mul_eval_homogenisation _ (kap n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ ptNu p (JetTheory.Kb p) n)
            (fun kk => WittVector.truncate n (bK p (JetTheory.Kb p) n kk))
            (fun kk => by
              simp only [Function.comp_apply, ptNu_tT]
              exact truncate_inverseSeries_mul_pow p n hn kk)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n))).coeff m = 0 ∨
        (nuH (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (coeff_zero_nu_eq_zero p _ n)
      · exact Or.inl (h1 m h)
    have hmap : ∀ l : Tw' ι Unit s, WittVector.map (dehom (JetTheory.Kb p) n hn).toRingHom
        (uni p (fun _ : Tw' ι Unit s => n) (JetTheory.Kb p) l) = ptNu p (JetTheory.Kb p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [ptNu_inl]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [uni, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehom_X_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : Var (fun _ : Tw' ι Unit s => n) => v.1.1) h
            simp [tT, t0] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + nuH p (JetTheory.Kb p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [uni, nuH, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact dehom_X_t0 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact dehom_X_of_ne _ n hn _ (fun h => by
              have := congrArg (fun v : Var (fun _ : Tw' ι Unit s => n) => v.1.2) h
              simp [t0] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [ptNu_place]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [uni, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehom_X_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : Var (fun _ : Tw' ι Unit s => n) => v.1.1) h
            simp [tT, t0] at this)
        · rw [dif_neg hm, map_zero]
    have hr : relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (uni p (fun _ : Tw' ι Unit s => n) (JetTheory.Kb p))
          (homR (s := s) (kap n k τ) (E i) (ρ i)) := rfl
    have hc : dehom (JetTheory.Kb p) n hn ((relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (dehom (JetTheory.Kb p) n hn).toRingHom
          (relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, map_comp_map_C]
    simp only [Function.comp_def, hmap]

end AbcNumberFields.DegreeFree.Homog
