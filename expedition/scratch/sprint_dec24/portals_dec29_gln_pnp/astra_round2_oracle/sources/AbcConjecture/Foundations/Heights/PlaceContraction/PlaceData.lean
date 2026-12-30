module

public import AbcConjecture.Foundations.Heights.PlaceContraction.Contraction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.PlaceContraction

open LimData

variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem uniformResidues_update (hZ : R.Config Z z) (hne : α ≠ γ) {L Y : IntVariableSeq} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.JointlyUniformResidues (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : Rest α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.sz (z δ)))) :
    R.JointlyUniformResidues (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.sz (z δ)) γ q) α p) := by
  rw [← elim_comp_split hne, ← elim_comp_split hne]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZ.1 δ]

theorem contract_fin (hn : 0 < R.n) (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hZ : R.Config Z z) (hne : α ≠ γ)
    (hP : R.Pairs (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : Rest α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + cst u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, hsz, -, hzL⟩ := hP.rates
  have hL := hP.size_fin ()
  have fam := (Fam.of_config hZ).shear hne (β := 1) (χ := cst u) (Regime.exp_const 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at fam
  refine contract_of_datum W hn h hP.depth hZ hne (hP.xy.mono fun _ h => h.ge) hsz hdt hw hL hzL (hZ.hasSize γ) rfl
    (by rw [Function.update_eq_self]; rfl) fam.2 ?_ rfl
  have un := uniformResidues_update hZ hne (hL.1 ()) (hZ.1 γ) hP.uniform_residues_finite
  rwa [Function.update_eq_self] at un

theorem contract_inf (hn : 0 < R.n) (h : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (hZ : R.Config Z z) (hne : α ≠ γ)
    (hP : R.Pairs (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : Rest α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (cst u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, hsz, hzL, -⟩ := hP.rates
  have hL := hP.size_inf ()
  have fam : Fam R (Function.update (Function.update Z γ (Z α)) α (cst u • Z α + Z γ)) := by
    have swapped := ((Fam.of_config hZ).comp (Equiv.swap α γ).toEmbedding).shear hne (β := 1) (χ := cst u)
      (Regime.exp_const 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert swapped using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hne.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine contract_of_datum W hn h hP.depth hZ hne (hP.xy.mono fun _ h => h.ge) hsz hdt hw hL hzL (hZ.hasSize α) hsz
    rfl fam.2 (uniformResidues_update hZ hne (hL.1 ()) (hZ.1 α) hP.uniform_residues_infinite) ?_
  have shear := W.K_shear _ γ α (-cst u) 1 w hne.symm fam.1 fam.2 h.2.1.neg (Regime.exp_const 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hne.symm] using hZ.hasSize γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) shear
  rw [Function.update_comm hne, Function.update_idem]
  simp [hne.symm, LimitPlaceIndex.form]

end AbcFoundations.Heights.PlaceContraction
