module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationJointLaw
public import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.SumSteps
public import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.Superadditivity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.LovaszExtension
variable {L : Type*} [RkLat L]

theorem choquet_eq_integral_lovasz {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : Fil L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    choquet deg z = ∫ a, lovaszIntegrand (fun D => deg (F D)) f a := by
  have e : lovaszIntegrand (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [lovaszIntegrand, step, top]
  have int := integrable_lovasz (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_Ioi_add_Iic int

section Grid
variable {x y : Fil L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def cells (x y : Fil L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem le_cells {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ cells x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem cells_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    cells x y β γ (D ∪ E) = cells x y β γ D ⊔ cells x y β γ E := Finset.sup_union

theorem cells_inter (hx : Levels x β) (hy : Levels y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    cells x y β γ (D ∩ E) = cells x y β γ D ⊓ cells x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((twoChains (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => le_cells (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem cells_univ (hx : Levels x β) (hy : Levels y γ) : cells x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using le_cells (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem cells_fst (hx : Levels x β) (hy : Levels y γ) (a : ℝ) :
    x.step a = cells x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (le_cells (p := (i, 0)) (by simpa using hi))

theorem cells_snd (hx : Levels x β) (hy : Levels y γ) (a : ℝ) :
    y.step a = cells x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (le_cells (p := (0, j)) (by simpa using hj))

theorem cells_sum (fin : (range x.step).Finite) (hx : Levels x β) (hy : Levels y γ) (c : ℝ) :
    (sum x y).step c = cells x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [sum_step_of_finite fin, hx.iSup_inf]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ le_cells (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem cells_mem {S : Sublattice L} (hx : Levels x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : cells x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end Grid

theorem choquet_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Fil L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : choquet deg x + choquet deg y ≤ choquet deg (sum x y) := by
  obtain ⟨n, β, hβ⟩ := exists_levels hx
  obtain ⟨m, γ, hγ⟩ := exists_levels hy
  have bot : deg (cells x y β γ ∅) = 0 := h0
  rw [choquet_eq_integral_lovasz bot (cells_univ hβ hγ) (cells_fst hβ hγ), choquet_eq_integral_lovasz bot (cells_univ hβ hγ) (cells_snd hβ hγ),
    choquet_eq_integral_lovasz bot (cells_univ hβ hγ) (cells_sum hx hβ hγ)]
  refine integral_lovasz_superadditive bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [cells_union, cells_inter hβ hγ hD hE]
    exact sup _ (cells_mem hβ hxS hyS D) _ (cells_mem hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end AbcFoundations.Fil.LovaszExtension
