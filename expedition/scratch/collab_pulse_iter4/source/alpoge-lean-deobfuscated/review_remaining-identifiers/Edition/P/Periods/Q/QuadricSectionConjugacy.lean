/- Reading edition
Expresses a fourfold product at sums and differences using translations, proves it is a
section in each variable, and establishes conjugacy up to a common scalar.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates.PackedMaskSubtractive

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RatCharSpace (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2 : V (Fin g) → ℂ}

def normalize_to_quadric (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure IsConjugatePair (X : ArithmeticThetaSystem g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : IsLatticeSection X.Ω X.lattice q F
  modular : IsLatticeSection X.Ω X.lattice q F'
  conj : ConjugateOnRationalClasses σ.1 (X.action σ) F F'

theorem quadric_eq_product_of_translates (c : ℝ) (y : V (Fin g)) :
    (fun x => normalize_to_quadric F₁ F₂ G₁ G₂ x y) = translateWitt c y F₁ * translateWitt c y F₂ * (translateWitt c (-y) G₁ * translateWitt c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← PiIExponential.ex_add, PiIExponential.sym_neg_left]
    push_cast
    ring_nf
    exact PiIExponential.ex_zero
  simp only [normalize_to_quadric, translateWitt, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem mul31 {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : IsHolomorphicAtIdentity Ω c F) (h' : IsHolomorphicAtIdentity Ω c' G) : IsHolomorphicAtIdentity Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, PiIExponential.ex_add]
  ring

theorem quadric_section_left (hPos22 : CellAssignment Ω) (h₁ : IsLatticeSection Ω L q F₁) (h₂ : IsLatticeSection Ω L q F₂)
    (h₃ : IsLatticeSection Ω L q G₁) (h₄ : IsLatticeSection Ω L q G₂) (y : V (Fin g)) :
    IsLatticeSection Ω L (4 * q) fun x => normalize_to_quadric F₁ F₂ G₁ G₂ x y := by
  have hBoundedQ : IsHolomorphicAtIdentity Ω ((4 * q : ℕ) : ℝ) fun x => normalize_to_quadric F₁ F₂ G₁ G₂ x y := by
    rw [quadric_eq_product_of_translates (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact mul31 (mul31 (h₁.1.translateWitt hPos22 y) (h₂.1.translateWitt hPos22 y)) (mul31 (h₃.1.translateWitt hPos22 (-y)) (h₄.1.translateWitt hPos22 (-y)))
  refine ⟨hBoundedQ, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [translateWitt] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (withTensor l) (x + y) + sym (withTensor l) (x - y) = 2 * sym (withTensor l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (withTensor l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (withTensor l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (withTensor l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (withTensor l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (withTensor l) (x - y) : ℝ) : ℂ))) := by
    rw [← PiIExponential.ex_add, ← PiIExponential.ex_add, ← PiIExponential.ex_add]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [normalize_to_quadric]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + withTensor l + y = x + y + withTensor l by abel,
    show x + withTensor l - y = x - y + withTensor l by abel]
  ring

theorem quadric_section_right (hPos22 : CellAssignment Ω) (h₁ : IsLatticeSection Ω L q F₁) (h₂ : IsLatticeSection Ω L q F₂)
    (h₃ : IsLatticeSection Ω L q G₁) (h₄ : IsLatticeSection Ω L q G₂) (x : V (Fin g)) :
    IsLatticeSection Ω L (4 * q) fun y => normalize_to_quadric F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => normalize_to_quadric F₁ F₂ G₁ G₂ x y) = fun y => normalize_to_quadric F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [normalize_to_quadric, add_comm x y, neg_sub]
  rw [e]
  exact quadric_section_left hPos22 h₁ h₂ h₃.comp_neg2 h₄.comp_neg2 x

theorem label_symmetry_neg {u : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)} {n : ℕ} {t t' : RatCharSpace (Fin g)} (h : HasLabelSymmetry u n t t') :
    HasLabelSymmetry u n (-t) (-t') := by
  rw [HasLabelSymmetry, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem quadric_conjugate_at_torsion {X : ArithmeticThetaSystem g k Γ} {σ : Γ} (p₁ : IsConjugatePair X σ q F₁ F₁') (p₂ : IsConjugatePair X σ q F₂ F₂')
    (p₃ : IsConjugatePair X σ q G₁ G2_2) (p₄ : IsConjugatePair X σ q G₂ hQuad2) {n : ℕ} {t t' : RatCharSpace (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : HasLabelSymmetry (X.action σ) (2 * n) t t') :
    ConjugateOnRationalClasses σ.1 (X.action σ) (fun x => normalize_to_quadric F₁ F₂ G₁ G₂ x (withTensor t)) fun x => normalize_to_quadric F₁' F₂' G2_2 hQuad2 x (withTensor t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have hm := label_symmetry_neg m
  have r : withTensor (-t) = -withTensor t := map_neg ratToRealLinear t
  have r' : withTensor (-t') = -withTensor t' := map_neg ratToRealLinear t'
  rw [quadric_eq_product_of_translates (q : ℝ) (withTensor t), quadric_eq_product_of_translates (q : ℝ) (withTensor t'), ← r, ← r']
  exact conjugate_mul (conjugate_mul (conjugate_translate_of_section p₁.modular p₁.conj n₀ ht m)
      (conjugate_translate_of_section p₂.modular p₂.conj n₀ ht m))
    (conjugate_mul (conjugate_translate_of_section p₃.modular p₃.conj n₀ hn hm) (conjugate_translate_of_section p₄.modular p₄.conj n₀ hn hm))

theorem exists_quadric_scalar_at_torsion {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.ValuesConjugate σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2 (n : ℕ) (t t' : RatCharSpace (Fin g)),
      IsConjugatePair X σ (r ^ 2) F₁ F₁' → IsConjugatePair X σ (r ^ 2) F₂ F₂' → IsConjugatePair X σ (r ^ 2) G₁ G2_2 → IsConjugatePair X σ (r ^ 2) G₂ hQuad2 →
        n ≠ 0 → n • t ∈ X.lattice → HasLabelSymmetry (X.action σ) (2 * n) t t' →
          σ.1 (normalize_to_quadric F₁ F₂ G₁ G₂ a (withTensor t)) = κ * normalize_to_quadric F₁' F₂' G2_2 hQuad2 a' (withTensor t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, hKappaNe6, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, hKappaNe6, fun F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2 n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (quadric_section_left X.siegelProof p₁.form p₂.form p₃.form p₄.form _)
    (quadric_section_left X.siegelProof p₁.modular p₂.modular p₃.modular p₄.modular _) (quadric_conjugate_at_torsion p₁ p₂ p₃ p₄ n₀ ht m)

theorem exists_quadric_conjugacy_scalar {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.ValuesConjugate σ a a')
    (hb : X.ValuesConjugate σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2,
      IsConjugatePair X σ (r ^ 2) F₁ F₁' → IsConjugatePair X σ (r ^ 2) F₂ F₂' → IsConjugatePair X σ (r ^ 2) G₁ G2_2 → IsConjugatePair X σ (r ^ 2) G₂ hQuad2 →
        σ.1 (normalize_to_quadric F₁ F₂ G₁ G₂ a b) = K * normalize_to_quadric F₁' F₂' G2_2 hQuad2 a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, hKappaNe6, hκ⟩ := exists_quadric_scalar_at_torsion ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ hKappaNe6, fun F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2 p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := quadric_section_right X.siegelProof p₁.form p₂.form p₃.form p₄.form a
  have hP := quadric_section_right X.siegelProof p₁.modular p₂.modular p₃.modular p₄.modular a'
  obtain ⟨hLeft, hRight, c⟩ := exists_conjugate_section σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at hRight
  have z := eq_zero_of_vanish_on_rational_points X.siegelProof (hRight.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.exists_nsmul_mem t'
    obtain ⟨t, m, hTEq⟩ := exists_labelSymmetry_preimage (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := hTEq n hn
    have e₁ := conj_eval_of_section hRight c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' G2_2 hQuad2 n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : hLeft b' = κ * normalize_to_quadric F₁' F₂' G2_2 hQuad2 a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ hRight c, eq, mul_assoc]

end PeriodLatticeRealization.ConcreteEstimates.PackedMaskSubtractive
