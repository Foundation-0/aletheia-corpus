module
public import AbcConjecture.NumberFields.UniformInequality.Assembly
public import AbcConjecture.NumberFields.UniformInequality.ComputableConstants

@[expose] public section

namespace AbcNumberFields
open UniformInequality

def kOf (s : ℕ) (mf kf : ℕ → ℕ) (d t : ℕ) : ℕ := kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))
def AOf (B integralCoordDegreeBound : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (mf kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  aN cF d t (B (integralCoordDegreeBound (kOf s mf kf d t))) ((B (integralCoordDegreeBound (kOf s mf kf d t)) + 1) * integralCoordDegreeBound (kOf s mf kf d t))
def BOf (B szC : ℕ → ℕ) (k : ℕ) : ℕ := (B (szC k) + B (szC k) + 1) * szC k
def KOf (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def MachineWith (B : ℕ → ℕ) : Prop := ∀ T : Template, T.IsWellFormedTemplate → T.Holds (B T.k) (B T.k)
def CalcWith (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → Calc ι κ φ n s k (B k) (B k)
def CertificateWith (s : ℕ) (mf kf : ℕ → ℕ) : Prop := ∀ l, HasCertificateAt s l (mf l) (kf l)

theorem Calc.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : Calc ι κ φ n s k J₀ Q) (hJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : Calc ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6
  have slow : ∀ {f : MvPolynomial ι ℤ}, Slow k Q₁ J f → Slow k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (lp_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJ).trans h1) h2 (fun i => ⟨slow (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨slow ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6

theorem calcWith_of {B szC : ℕ → ℕ} (mB : Monotone B) (hM : MachineWith B) (hC : CalcOf szC) :
    CalcWith (BOf B szC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mB (hT T hT').2) (mB (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem abc_inequality_at_explicit_constant {B integralCoordDegreeBound mf kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : CalcWith B) (hO : CalcOOf integralCoordDegreeBound)
    (hF : FieldStage cF) (hA : AlgStage) (hc : CertificateWith s mf kf) (d t : ℕ) :
    AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (t + 1)) (AOf B integralCoordDegreeBound cF s mf kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact at_zero _ _
  refine glue cF hF hA s _ _ d t _ _ hd (hc (lN s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := reduction_constant_lower_bounds s (lN s d t) (mf (lN s d t)) (kf (lN s d t)) hd (two_le_rN d t)
  rw [kOf]
  generalize kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkk : k ≤ integralCoordDegreeBound k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkk) (h3.trans hkk))

theorem computable_BOf {B szC : ℕ → ℕ} (cB : Computable B) (cC : Computable szC) : Computable (BOf B szC) :=
  computable_mul₃ (computable_add₂ (computable_add₂ (cB.comp cC) (cB.comp cC)) (computable_const₂ 1)) cC

theorem computable_AOf {B integralCoordDegreeBound mf kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (cB : Computable B) (cO : Computable integralCoordDegreeBound)
    (cc : Computable₂ cF) (cm : Computable mf) (ck : Computable kf) : Computable₂ (AOf B integralCoordDegreeBound cF s mf kf) := by
  have cl := computable_lN s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => kOf s mf kf a.1 a.2 :=
    computable_kA s Computable.fst (c_rN Computable.fst Computable.snd) cl (cm.comp cl) (ck.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => integralCoordDegreeBound (kOf s mf kf a.1 a.2) := cO.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (integralCoordDegreeBound (kOf s mf kf a.1 a.2)) := cB.comp h1
  exact computable_aN cc Computable.fst Computable.snd h2 (computable_mul₃ (computable_add₂ h2 (computable_const₂ 1)) h1)

theorem computable_KOf {A : ℕ → ℕ → ℕ} (cA : Computable₂ A) : Computable (KOf A) :=
  cpow (computable_const₂ 3) (cA.comp (computable_const₂ 1) Computable.id)

end AbcNumberFields
