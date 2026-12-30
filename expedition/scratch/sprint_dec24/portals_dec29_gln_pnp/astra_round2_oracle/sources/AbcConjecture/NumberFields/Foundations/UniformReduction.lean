module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

noncomputable section
namespace AbcNumberFields
open UniformInequality

theorem Template.Holds.mono {T : Template} {J₀ Q J₁ Q₁ : ℕ} (h : T.Holds J₀ Q) (hJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.Holds J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJ) hJ') y ⟨hy.zero, hy.adm, fun v hv l => le_trans ?_ (hy.small v hv l), hy.wt, hy.placeConditions⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def CalcOf (szC : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List Template, (∀ T ∈ 𝒯, T.IsWellFormedTemplate ∧ T.k ≤ szC k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.Holds J₀ Q) → Calc ι κ φ n s k ((J₀ + Q + 1) * szC k) ((Q + 1) * szC k)

def CalcOOf (integralCoordDegreeBound : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ integralCoordDegreeBound k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → Calc (ι × Fin d) (κ × Fin d) Unit n s (integralCoordDegreeBound k) J₀ Q →
    NumberFieldCalculus d ι κ n s k J₀ ((Q + 1) * integralCoordDegreeBound k)

def EffectiveCertificate : Prop := ∃ (s : ℕ) (mf kf : ℕ → ℕ), Computable mf ∧ Computable kf ∧ ∀ l, HasCertificateAt s l (mf l) (kf l)

theorem exists_certAt : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, HasCertificateAt s l m κ :=
  AbcFoundations.WittJets.WittPolynomials.exists_form_bar_mem_polyClassMulDegLe

theorem reduction_constant_lower_bounds {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (FieldLetter r) ≤ kA d r s l m κ ∧ 7 ≤ kA d r s l m κ ∧ d + 1 ≤ kA d r s l m κ ∧ m + 1 ≤ kA d r s l m κ := by
  have h1 : m + 1 ≤ TT m * (l + s + 1) + GG d κ (d + 1) := by
    have : m + 1 ≤ TT m := by unfold TT; nlinarith
    nlinarith [Nat.zero_le (GG d κ (d + 1)), Nat.zero_le (TT m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (FieldLetter r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = TT m * (l + s + 1) + GG d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [kA, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_le_rN (d t : ℕ) : 2 ≤ rN d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold rN
  nlinarith

theorem at_of_holds {szC integralCoordDegreeBound : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : CalcOf szC) (hO : CalcOOf integralCoordDegreeBound) (hF : FieldStage cF)
    (hA : AlgStage) (hG : Glue) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : HasCertificateAt s (lN s d t) m κ) :
    ∃ 𝒯 : List Template, (∀ T ∈ 𝒯, T.IsWellFormedTemplate ∧ T.k ≤ szC (integralCoordDegreeBound (kA d (rN d t) s (lN s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.Holds J₀ Q) → AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (t + 1)) (aN cF d t
        ((J₀ + Q + 1) * szC (integralCoordDegreeBound (kA d (rN d t) s (lN s d t) m κ)))
        (((Q + 1) * szC (integralCoordDegreeBound (kA d (rN d t) s (lN s d t) m κ)) + 1) * integralCoordDegreeBound (kA d (rN d t) s (lN s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = kA d (rN d t) s (lN s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := reduction_constant_lower_bounds s (lN s d t) m κ hd (two_le_rN d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkk : k ≤ integralCoordDegreeBound k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (FieldLetter (rN d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (integralCoordDegreeBound k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hkk) (h3.trans hkk)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem normalizedLogRadical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcVojtaHyperbolicity.normalizedLogRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem at_zero (ε A : ℝ) : AbcVojtaHyperbolicity.HeightBoundAtDegree 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem at_mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcVojtaHyperbolicity.HeightBoundAtDegree d ε A) : AbcVojtaHyperbolicity.HeightBoundAtDegree d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (normalizedLogRadical_nonneg x)
  linarith

theorem exists_holds (hM : Machine) (𝒯 : List Template) (h : ∀ T ∈ 𝒯, T.IsWellFormedTemplate) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.Holds J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem uniform_of {szC integralCoordDegreeBound : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : Machine) (hC : CalcOf szC) (hO : CalcOOf integralCoordDegreeBound)
    (hF : FieldStage cF) (hA : AlgStage) (hG : Glue) : AbcVojtaHyperbolicity.Uniform := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, at_zero _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := exists_certAt
  obtain ⟨m, κ, hc⟩ := hs (lN s d t)
  obtain ⟨𝒯, hT, h⟩ := at_of_holds hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := exists_holds hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, at_mono ht.le (h J₀ Q hH)⟩

end AbcNumberFields
