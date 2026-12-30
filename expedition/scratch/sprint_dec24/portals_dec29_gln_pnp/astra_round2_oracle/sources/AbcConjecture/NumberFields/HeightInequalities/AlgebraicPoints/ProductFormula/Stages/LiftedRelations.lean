import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.HeightInequalities.Effective.ProductFormula.StageCounts
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.Hypersurface
import AbcConjecture.NumberFields.Vojta.RationalFunctions.TowerRelations
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.MultipleChoice

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.LiftedRelations
open MvPolynomial NumberField Module AbcNumberFields.V
open AbcNumberFields.V.Rational (specialize)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.StagesWithOfParts (bounded_X bounded_sub bounded_monomial)
open AbcNumberFields.V.EffectiveHeightInequalities.Size.AddMulMatrices (bounded_add bounded_mul bounded_mono)
open AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.HypersurfaceWith (bounded_rename)
open AbcNumberFields.V.Rational.StagesRelations (specialize_rename_map specialize_rename_inr)

variable {γ α β σ μ : Type}

def liftedRel (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ Extended α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_liftedRel {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (liftedRel den num e E mon q) =
      extendedRel (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : Extended α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ Extended α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hadd : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ Extended α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpow : ∀ (P : MvPolynomial (γ ⊕ Extended α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have hone : specialize c (1 : MvPolynomial (γ ⊕ Extended α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [liftedRel, extendedRel, hsub, hmul, hX, specialize_rename_map]
  · simp only [liftedRel, extendedRel, hsub, hadd, hmul, hpow, hone, hX, specialize_rename_map]
  · simp only [liftedRel, extendedRel, hsub, hadd, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ Extended α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

theorem bounded_one {τ : Type} : Bounded 0 (1 : MvPolynomial τ ℤ) := by
  have h := bounded_monomial (τ := τ) 0
  simpa using h

theorem bounded_pow {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded g P) (m : ℕ) :
    Bounded (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (bounded_one (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul ih hP

theorem bounded_liftedRel (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded g den) (hnum : ∀ l, Bounded g (num l))
    (hE : E ≤ g) (hmon : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded (g * g + g + 4) (liftedRel den num e E mon q) := by
  have hEg : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [liftedRel]
    exact bounded_mono (by omega) (bounded_sub (bounded_mul (bounded_rename _ hden) (bounded_X _))
      (bounded_mono (by omega) (bounded_rename _ (hnum l))))
  · simp only [liftedRel]
    have h1 := bounded_mul (bounded_X (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ Extended α β μ))
      (bounded_pow (bounded_rename (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := bounded_add (bounded_mono (Nat.zero_le (1 + g * E)) bounded_one) h1
    exact bounded_mono (by omega) (bounded_sub (bounded_mono (by omega : 1 ≤ 1 + g * E + 1) (bounded_X _)) h2)
  · simp only [liftedRel]
    have h1 := bounded_mul (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ Extended α β μ))
      (bounded_rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial (mon i)))
    have h2 := bounded_mul (bounded_X (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ Extended α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ Extended α β μ))
    have h3 := bounded_add (bounded_mono (by have := hmon i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono (by nlinarith) (bounded_sub (bounded_mono (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

theorem map_specialize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem logNorm_natCast {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm AbcNumberFields.lp
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_zero_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] {x : Witt p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.LiftedRelations
