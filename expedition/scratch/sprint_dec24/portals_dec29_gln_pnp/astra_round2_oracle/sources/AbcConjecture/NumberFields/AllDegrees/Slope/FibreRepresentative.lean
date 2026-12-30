import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone

namespace FibreRep

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_shearRows {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : Witt p) {M : Matrix σ 𝒜 (Witt p)} (hM : IsFrame M) :
    IsFrame (shearRows top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → JetTheory.Kb p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shearRows, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem of_shearO {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* Witt p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (shearO top bot (fun _ => c) w α l)) =
      shearRows top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [shearO, shearRows, map_add, map_sum, apply_ite f, map_mul]

end FibreRep

theorem fibreRepOf : FibreRepOf := by
  intro hMostTorsionFarFromZeros hPoint hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (hMostTorsionFarFromZeros S).mono ((hMostTorsionFarFromZeros S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hv⟩, hinjN, hunit, hred⟩
  have hfrM : IsFrame (shearRows top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    FibreRep.isFrame_shearRows hinj _ hfr
  have hfr' : FrameAt P (shearO top bot (fun _ => s) w) := by
    unfold FrameAt
    rw [FibreRep.of_shearO]
    exact hfrM
  refine ⟨hfr', fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (Witt P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.res P).M.F := fun v => S.ξ P.1 E (shearRows top bot ((N v : ℤ) : Witt P.1) M) a with hy_def
  set Y := S.ξ P.1 E (shearRows top bot (P.2 s) M) a with hY_eq_gm_hM
  have hy : ∀ v, S.pt (shearO top bot (fun _ => (N v : A.O)) w) a P E = y v := fun v => by
    simp only [hy_def, Window.pt, FibreRep.of_shearO, map_intCast, hM]
  have hY : S.pt (shearO top bot (fun _ => s) w) a P E = Y := by
    simp only [hY_eq_gm_hM, Window.pt, FibreRep.of_shearO, hM]
  have hYk : S.pt (shearO top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hY_eq_gm_hM, Window.pt, FibreRep.of_shearO, hM]
    exact cont.jets.smul _ _ _ _ hU hfrM
  set r := gd S a 0 with hr_def
  have hnY : nrm Y = r := hY ▸ ((hPoint S P _ E hP hfr' hU).metric a a).2.1
  have hny : ∀ v, nrm (y v) = r := fun v => hy v ▸ ((hPoint S P _ E hP (hv v).1 hU).metric a a).2.1
  have hn0 : nrm (S.ξ P.1 E M a) = r := ((hPoint S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFiltration₂ P (z v)) (y v) ≤ e := fun v => hy v ▸ (hv v).2 E hE
  have hinjK : Function.Injective fun v => ptK (N v : ZMod P.1) := JetTiling.injective_primeFieldPoint.comp hinjN
  have lip := (hS_lip (A.res P).mass P.1 hinjK (fun v => A.reduceFiltration₂ P (z v)) y (residuePoint (P.2 s))).1
  have lip0 := (hS_lip (A.res P).mass P.1 hinjK y y (residuePoint (P.2 s))).2
  set h := hS P.1 (fun v => ptK (N v : ZMod P.1)) y (residuePoint (P.2 s)) with hh
  have hcurve := cont.curve E M a top bot k N y (P.2 s) hU hfr hinj hint hinjN hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (shearRows top bot (N v : Witt P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, hn0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcurve
  have hip : k * r ^ 2 - μ ≤ ip h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hnh : nrm h ≤ k * r := lip0.trans_eq (by simp [hny])
  have hfar : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [HCone.dist_sq_eq, HCone.nrm_smul, HCone.coneInner_smul_right, hnY, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (nrm_nonneg h) hnh 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFiltration₂ P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hYk]
  calc dist (A.reduceFiltration₂ P (C.fib s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFiltration₂ P (C.fib s)) (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v))
          (residuePoint (P.2 s))) +
        dist (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end AbcNumberFields.DegreeFree.Layer
