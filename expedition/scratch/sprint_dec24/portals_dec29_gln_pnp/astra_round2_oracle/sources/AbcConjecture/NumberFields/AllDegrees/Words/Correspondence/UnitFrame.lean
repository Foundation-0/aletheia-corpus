import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def wordPoints (y : V → ι → Witt p) : LatticeWord (Letter ι V) → Finset (ι → Witt p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => wordPoints y x ∪ wordPoints y x'
  | .inf x x' => wordPoints y x ∪ wordPoints y x'

private theorem all_mem_of_subset (y : V → ι → Witt p) {q : Letter ι V → Prop} {s : Finset (ι → Witt p)} :
    ∀ {x : LatticeWord (Letter ι V)}, x.All q → wordPoints y x ⊆ s →
      x.All fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [wordPoints])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨all_mem_of_subset y hx.1 (fun _ h => hs (by simp [wordPoints, h])),
      all_mem_of_subset y hx.2 (fun _ h => hs (by simp [wordPoints, h]))⟩
  | .inf _ _, hx, hs => ⟨all_mem_of_subset y hx.1 (fun _ h => hs (by simp [wordPoints, h])),
      all_mem_of_subset y hx.2 (fun _ h => hs (by simp [wordPoints, h]))⟩
end Points

theorem unitFrameCoreReduction_holds : UnitFrameCoreReduction := by
  classical
  intro hsit hzero hval hpairs hlaw ι _ _ dep n k hne hdep _hk ε hε hε1 εb hCk A ρ v₀ σ₀ hA hv par
  have hne' : Nonempty (G.Blk dep) := ⟨⟨(hne.some, 0), (hdep hne.some).1⟩⟩
  set b : ℝ := (Fintype.card (WittPolynomials.Var dep) : ℝ)
  have εb' : 100 * (b + 1) * ε ≤ 1 := εb
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, PA, PN, PR, Pε, ok, vol⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := AbcNumberFields.E.EffectiveCorrespondence.coreLarge (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have PΔ : P.Δ = ε * P.N := Pε ▸ ok.Δ_eq
  have hcut : P.R + P.Δ + 3 ≤ p := by
    rw [PR, PΔ, PN, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hdep i).2
  have base : ∀ (d : Dat ζ (σ ^ 2) (blockOrder₂ dep) E) (D : ℕ) (m : Mod d.geo P D) (h : Head p (dep := dep) m.a.T D P.N),
      baseLength ξ E (unitFrame dep p) σ ⟨A, ε, hA, hε⟩ = (G.situationAtPrime d ok hcut h).X.l0 (G.situationAtPrime d ok hcut h).P := by
    intro d D m h
    rw [(hzero dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ ValLat.rel (G.bridgeG.val_M d hne' PA) (G.bridgeG.val_O d hne' PA PN PΔ)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hsit dep p W n ζ ξ (σ ^ 2) l E P ok hcut ∅ hp2 hdn hC hU
    let S := G.situationAtPrime d ok hcut h
    have near := (abs_le.1 S.l0_near).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [Pε]; nlinarith
    have pos : 0 ≤ P.r * volume.real (Spx (WittPolynomials.Var dep) P.N) := hv.le.trans vol
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (Spx _ P.N))) ≤
      S.X.l0 S.P - P.r * volume.real (Spx _ P.N) at near
    nlinarith
  · obtain ⟨d, D, m, h, hmv⟩ := hsit dep p W n ζ ξ (σ ^ 2) l E P ok hcut (wordPoints y x ∪ wordPoints y x') hp2 hdn
      hC hU
    let S := G.situationAtPrime d ok hcut h
    have pr : ∀ a : Letter ι V, (a.IsBoundedAdmissibleLetter k ∧ ∀ v T θ, a = .t v T θ → y v ∈ wordPoints y x ∪ wordPoints y x') →
        IsPair S ((G.Scale.S dep ⟨A, ε, hA, hε⟩ (G.mapPt (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (atomValue ξ E (unitFrame dep p) σ)) (mirror p dep P.N y a) := fun a ha =>
      hpairs dep p W n ζ ξ (σ ^ 2) l E d P ok hcut D m h ⟨A, ε, hA, hε⟩ σ k y a hzero hval hC hdep PA PN PΔ ha.1
        fun v T θ e hT => hmv _ (ha.2 v T θ e) T hT
    have key := hlaw dep S ((le_of_eq Pε).trans hε1) (Letter ι V)
      (fun a => (G.Scale.S dep ⟨A, ε, hA, hε⟩ (G.mapPt (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (atomValue ξ E (unitFrame dep p) σ)) (mirror p dep P.N y) x x'
      ((all_mem_of_subset y hx Finset.subset_union_left).mono pr)
      ((all_mem_of_subset y hx' Finset.subset_union_right).mono pr)
    have PN' : Scale.N ⟨A, ε, hA, hε⟩ * σ = P.N := PN.symm
    simp only [wordValue, relDim, LatticeWord.eval_bind]
    rw [PN', base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.l0_pos.le)
    change AbcNumberFields.E.EffectiveCorrespondence.dictionaryConst (AbcNumberFields.E.EffectiveCorrespondence.nb dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [Pε]
    have hw' : ((wordSize₂ x : ℝ) + wordSize₂ x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (wordSize₂ x : ℝ) + wordSize₂ x' := by positivity
    rcases le_or_gt 0 (AbcNumberFields.E.EffectiveCorrespondence.dictionaryConst (AbcNumberFields.E.EffectiveCorrespondence.nb dep)) with hC0 | hC0
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC0) hε.le).trans hCk
    · have : AbcNumberFields.E.EffectiveCorrespondence.dictionaryConst (AbcNumberFields.E.EffectiveCorrespondence.nb dep) * ((wordSize₂ x : ℝ) + wordSize₂ x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0.le hw0) hε.le
      exact this.trans (by positivity)

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
