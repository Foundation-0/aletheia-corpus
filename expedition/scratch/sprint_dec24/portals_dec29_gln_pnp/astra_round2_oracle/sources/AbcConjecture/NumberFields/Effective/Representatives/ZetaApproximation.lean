import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.ZetaNear
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem unif_single {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod q}
    (h : JetTheory.Unif (fun ω α => E α ω)) (β : σ) : JetTheory.Unif (E β) :=
  h.comp (JetTheory.balanced_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c => ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0}

theorem zeta_piece (hz : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ) (hF : JetTheory.Unif (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem dist_piece (hz : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : JetTheory.Unif (fun ω α => E α ω)) (hE' : JetTheory.Unif (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(JetTheory.H fun ω => E β ω - E' β ω) := by
  rw [zeta_piece hz E a β hE, zeta_piece hz E' a β hE']
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (unif_single hE β) (unif_single hE' β)

theorem dist_le_sum (hz : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : JetTheory.Unif (fun ω α => E α ω)) (hE' : JetTheory.Unif (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) * √(JetTheory.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0) (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(JetTheory.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hE' hc, show E ∘ i = E' ∘ i from funext fun x => x.elim, dist_self]
      simp
    | insert β s hβ ih =>
      have hsp : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hsp, hz.add E _ _ hE, hz.add E' _ _ hE', Finset.sum_insert hβ]
      exact (dist_box _ _ _ _).trans (add_le_add (dist_piece hz E E' a β hE hE') ih)
  simpa using hsplit Finset.univ

end

theorem zetaNear_of : ZetaNear_of := by
  intro hV _hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHLe, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hE' hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hE'
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hp0' : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have hlog : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.lP := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, JetTheory.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * (n * S.lP) := by
    intro α
    have h1 := hHLe _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left hlog (add_nonneg hp0 hp0')
    linarith
  refine (dist_le_sum (S.isZeta P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(JetTheory.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.lP)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.fano (p + p') := by
        rw [Lev.fano, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end AbcNumberFields.E.Rep.RepresentativeProofs.ZetaNear
