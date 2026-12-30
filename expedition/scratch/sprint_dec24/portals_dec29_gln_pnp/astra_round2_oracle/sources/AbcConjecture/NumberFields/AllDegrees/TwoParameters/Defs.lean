import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Bounds
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements
import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.SharpBound.Main

namespace AbcNumberFields.DegreeFree.Two
open E BinaryForm BinaryForm.Cert
def slopeExp (n : ℕ) : ℕ := 12000 * n * (E.LiftsS.linearOrder n * 530) ^ 2
def slopeFactor (n m : ℕ) : ℕ := (200 * m ^ 3) ^ slopeExp n
def machineFactor (n a k : ℕ) : ℕ := slopeFactor n (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
def localFactor (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (Sharp.templateSize a a n k) + 1) * Sharp.templateSize a a n k
def calculusFactor (n a : ℕ) : ℕ → ℕ := balanceBound (Tower.homogBound (localFactor n (machineFactor n)) (3 * a))
def formOrder (q t : ℕ) : ℕ := certificateDepth q (lenParam (certificateShift q) q t) + 1
def formShape (q t : ℕ) : ℕ := max (maxOrder q t ^ 2 + 11) (formOrder q t)
def formFactor (q t : ℕ) : ℕ := Form.formBoundOfCertificate (calculusFactor (formOrder q t) (formShape q t)) q t
def abcFactor (t : ℕ) : ℕ := formFactor 3 (t + 1)
def abcExp (t : ℕ) : ℕ := slopeExp (formOrder 3 (t + 1))
def allDegreesConst (t : ℕ) : ℕ := 9 * abcFactor t * (abcExp t).factorial
end AbcNumberFields.DegreeFree.Two

noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open NumberField Module
def level (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := C * ((1 + Real.log (finrank ℚ F)) ^ E + logRootDisc F)
def PolylogAt (ε : ℝ) (E C : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcVojtaHyperbolicity.ht x ≤ (1 + ε) * AbcVojtaHyperbolicity.normalizedLogRadical x + level E C F
def FormPolylogAt (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + level E C F ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcVojtaHyperbolicity.ht ((a : F) / b) ≤ formRadical q G a b
def HoldsBelow (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → level E (B k) F ≤ J → P F ι κ n s k (B k) J
def MachineBelow (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Template) (J : ℝ), T.IsWellFormedTemplate → OnePlace T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → level E (B T.k) F ≤ J → HoldsAdic F T (B T.k) J

theorem levelLaws (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F ∧
    (∀ C C' : ℕ, C ≤ C' → level E C F ≤ level E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ level E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ level E C F) ∧
    ∀ C : ℕ, 0 ≤ level E C F := by
  have hD : 0 ≤ logRootDisc F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ level E C F := fun C c h => by
    rw [level]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold level
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold level
    positivity

end AbcNumberFields.DegreeFree.Two
