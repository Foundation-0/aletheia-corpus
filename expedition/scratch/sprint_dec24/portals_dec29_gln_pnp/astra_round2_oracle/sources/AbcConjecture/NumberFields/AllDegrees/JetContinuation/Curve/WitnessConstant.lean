import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace WitnessConst

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_shearRows {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : Witt p) {M : Matrix σ A (Witt p)} (hM : IsFrame M) :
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

def partShear {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : Witt p) (w : Matrix σ A (Witt p))
    (S : Finset B) : Matrix σ A (Witt p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem partShear_eq {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : Witt p) (w : Matrix σ A (Witt p))
    (S : Finset B) : partShear top bot t w S = shearRows (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [partShear, shearRows]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem isFrame_partShear {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : Witt p) {w : Matrix σ A (Witt p)} (hw : IsFrame w)
    (S : Finset B) : IsFrame (partShear top bot t w S) := by
  rw [partShear_eq]
  refine isFrame_shearRows ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem partShear_insert {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : Witt p) (w : Matrix σ A (Witt p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : partShear top bot t w (insert β S) =
      (partShear top bot t w S).updateRow (top β)
        (partShear top bot t w S (top β) + ((p : Witt p) ^ 0 * t) • partShear top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [partShear, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem xi_shearRows_eq [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ξ : CombOver W n}
    {κ : ℝ} {ζ : Comb W n} (hR : IsFrameRule ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (t : Witt p)
    (b : σ × Fin n → ℝ≥0) (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (shearRows top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (partShear top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [partShear]
    | insert β S hβ ih =>
      have hne : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [partShear_insert hinj t w hβ, hR.shear Z _ b (top β) (bot β) 0 t hne hZ (isFrame_partShear hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : shearRows top bot t w = partShear top bot t w Finset.univ := by
    ext α l
    simp only [shearRows, partShear]
  rw [hu]
  exact key _

end WitnessConst

theorem witnessConst : WitnessConst := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hZ hw hinj hb
  have hsh : ∀ t, ξ Z (shearRows top bot t w) b = ξ Z w b := fun t =>
    WitnessConst.xi_shearRows_eq hR Z w top bot t b hZ hw hinj hb
  have hm : planeMass κ top bot b = 0 := by
    unfold planeMass
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨JetTheory.Sharp.finDg_cst _, ?_, ?_, ?_⟩
  · rw [HarderNarasimhan.CurveFiltration.cst_fib, hsh]
  · exact Eventually.of_forall fun t => by rw [HarderNarasimhan.CurveFiltration.cst_fib, hsh]
  · simp only [hsh, hm, HarderNarasimhan.CurveFiltration.con_cst, HarderNarasimhan.CurveFiltration.dg, HarderNarasimhan.CurveFiltration.curveDegree_const, ENNReal.toReal_zero, sub_zero, le_refl]

end AbcNumberFields.DegreeFree.Continued.Curve
