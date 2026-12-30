import AbcConjecture.NumberFields.CurveHeightBound.IntermediateStatements
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

theorem five_le_oneConjugateBound (a N : ℕ) : 5 ≤ kP a N := Nat.le_add_left 5 _

theorem n0_lt_oneConjugateBound (a N : ℕ) : n0 a N + 1 ≤ kP a N := by
  unfold kP
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem curve_constant_le_degree_constant (a N d : ℕ) : kP a N ≤ kD a N d := by
  unfold kD
  nlinarith [Nat.zero_le (kP a N)]

theorem two_mul_mul_kP_le_kD (a N d : ℕ) : 2 * d * kP a N ≤ kD a N d := by
  unfold kD
  nlinarith [Nat.zero_le (kP a N)]

theorem five_d_le (a N d : ℕ) : 5 * d ≤ kD a N d := by
  have := five_le_oneConjugateBound a N
  unfold kD
  nlinarith

theorem five_le_degreeConstant (a N d : ℕ) : 5 ≤ kD a N d := le_trans (five_le_oneConjugateBound a N) (curve_constant_le_degree_constant a N d)

theorem curveAt_of {cD : ℕ → ℕ → ℕ → ℕ} (hF : FieldD cD) (hA : AlgOne) (hP : ConjugateProductNonvanishing) {a N d J₀ Q : ℕ}
    (hO : NumberFieldCalculus d (Fin 5) (Fin 2) 2 1 (kD a N d) J₀ Q) :
    CurveAt a N d ((cD a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, Gi, m0, z, τx, M, hJ0, hJQ, hτ0, hz, hρ, hnx, hγ, hM0, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hpM, hkp, -, hv⟩ := hO F hd J z (rho Gi m0) (fun _ => 0) (fun _ => n0 a N + 1)
    (fun l => τx * wt a l) (fun _ => d * n0 a N * τx) M hJ0 hJQ hz hρ
    (fun j _ => ⟨le_trans (n0_lt_oneConjugateBound a N) (curve_constant_le_degree_constant a N d), hnx, by positivity, hγ⟩)
    hM0 hMk
  have hk : kP a N < p := lt_of_le_of_lt (curve_constant_le_degree_constant a N d) hkp
  obtain ⟨Gd, hGd, hne⟩ := hP a N d (kD a N d) p σ Gi m0 z τx hτ0 (two_mul_mul_kP_le_kD a N d) fun i => by
    obtain ⟨α', β', lam', hFR, hDK, h01, hxz, hx, hm, hev⟩ := hp p (σ i) hpM hkp
    exact hA a N p hk (Gi.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' lam' hFR hDK h01 hxz hx hm hev
  exact hne (hv Gd hGd)

theorem numberFieldCalculus_five_letters {szC integralCoordDegreeBound : ℕ → ℕ} (hC : CalcOf szC) (hO : CalcOOf integralCoordDegreeBound) (d k : ℕ) (hk : 5 * d ≤ k) (hk2 : 5 ≤ k) :
    ∃ 𝒯 : List Template, (∀ T ∈ 𝒯, T.IsWellFormedTemplate ∧ T.k ≤ szC (integralCoordDegreeBound k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.Holds J₀ Q) →
      NumberFieldCalculus d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * szC (integralCoordDegreeBound k)) (((Q + 1) * szC (integralCoordDegreeBound k) + 1) * integralCoordDegreeBound k) := by
  have hs := hO.1 k
  have hkk : k ≤ integralCoordDegreeBound k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (integralCoordDegreeBound k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem curveBound_of {szC integralCoordDegreeBound : ℕ → ℕ} {cD : ℕ → ℕ → ℕ → ℕ} (hM : Machine) (hC : CalcOf szC) (hO : CalcOOf integralCoordDegreeBound)
    (hF : FieldD cD) (hA : AlgOne) (hP : ConjugateProductNonvanishing) : CurveBound := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := numberFieldCalculus_five_letters hC hO d (kD a N d) (five_d_le a N d) (five_le_degreeConstant a N d)
  obtain ⟨J₀, Q, hH⟩ := exists_holds hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, curveAt_of hF hA hP (h J₀ Q hH)⟩

end AbcNumberFields.D

namespace AbcNumberFields.D

def CurveBoundConstant (B integralCoordDegreeBound : ℕ → ℕ) (cD : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cD a N d * (B (integralCoordDegreeBound (kD a N d)) + (B (integralCoordDegreeBound (kD a N d)) + 1) * integralCoordDegreeBound (kD a N d) + 1)

theorem curveBoundAt_of {B integralCoordDegreeBound : ℕ → ℕ} {cD : ℕ → ℕ → ℕ → ℕ} (hB : CalcWith B) (hO : CalcOOf integralCoordDegreeBound)
    (hF : FieldD cD) (hA : AlgOne) (hP : ConjugateProductNonvanishing) : CurveBoundAt (CurveBoundConstant B integralCoordDegreeBound cD) := by
  intro a N d
  have h5 := five_le_degreeConstant a N d
  have h5d := five_d_le a N d
  generalize hk : kD a N d = k at h5 h5d
  have hs := hO.1 k
  have hkk : k ≤ integralCoordDegreeBound k := le_trans (by nlinarith) hs
  have hc : NumberFieldCalculus d (Fin 5) (Fin 2) 2 1 k (B (integralCoordDegreeBound k)) ((B (integralCoordDegreeBound k) + 1) * integralCoordDegreeBound k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact curveAt_of hF hA hP hc

end AbcNumberFields.D
