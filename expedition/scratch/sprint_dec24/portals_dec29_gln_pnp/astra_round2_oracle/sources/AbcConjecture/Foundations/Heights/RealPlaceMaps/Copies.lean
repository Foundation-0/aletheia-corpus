module

public import AbcConjecture.Foundations.Heights.RealPlaceMaps.ElementaryMaps

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.RealPlace
open Function (update update_of_ne)

variable {R : Regime} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def copy {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : LimData R) {V : σ ⊕ Fin m × Fin 2 → IntVariableSeq}

theorem K_ext (h : LimData.Fam R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.K_sub V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem inner_copy_copy₂ (h : LimData.Fam R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    ip (W.K V (copy σ y l)) (W.K V (copy σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner_cone_cone h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [copy, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [copy, e]

theorem K_copy [DecidableEq σ] {α : σ} {Z : IntVariableSeq} (h : LimData.Fam R V) (h' : LimData.Fam R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (copy σ y l) = W.K V (copy σ y l) :=
  W.K_congr h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def copySize (R : Regime) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem isSize_copySize {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.IsSize w) (hw' : R.IsSize w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.IsSize (copySize R w' b) := by
  refine isSize_of_between hw' hw ?_
  filter_upwards [h2, log_J_nonneg] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [copySize, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem sizes_copy {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hne : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    Sizes R u (Sum.elim z fun k : Fin m × Fin 2 => copySize R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  αp := Sum.inl_ne_inr
  αq := Sum.inl_ne_inr
  αγ := Sum.inl_injective.ne hne
  pq := by simp
  qγ := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, log_J_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, log_J_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end AbcFoundations.Heights.RealPlace
