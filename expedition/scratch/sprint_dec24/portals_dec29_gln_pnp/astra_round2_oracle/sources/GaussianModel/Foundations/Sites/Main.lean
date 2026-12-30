import GaussianModel.Foundations.Sites.GridRule
import GaussianModel.Foundations.Sites.PermutationStableClasses

namespace GaussianFoundations
open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α : Type*} [Finite ι] [Finite κ] [Finite μ] {S T A : Set Site} {X : L.Sub ι} {Y Y' : L.Sub κ}

section
variable [Sited L]

theorem exists_indep_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (hA : A.Countable) (X : ∀ a, L.Sub (ι a)) :
    ∃ g : α → Perm Site, (∀ a, On Aᶜ (perm (g a) (X a))) ∧ Pairwise fun a b => Indep (perm (g a) (X a)) (perm (g b) (X b)) := by
  obtain ⟨T, hT, o⟩ := exists_on_family X
  obtain ⟨g, c, d⟩ := exists_copies α Set.countable_empty hT hA (by simp)
  exact ⟨g, fun a => On.compl (On.image (o a) _) (d a), fun a b n => c.indep (o a) (o b) n⟩

theorem On.of_tendsto_dist {l : Filter α} [l.NeBot] {X : α → L.Sub κ} (hS : S.Countable) (lim : Filter.Tendsto X l (nhds Y))
    (h : ∀ g : Perm Site, (∀ s ∈ S, g s = s) → Filter.Tendsto (fun a => dist (X a) (perm g (X a))) l (nhds 0)) : On S Y :=
  (on_iff hS).2 fun g hg => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp lim) (lim.congr_dist (h g hg))

end

variable [Tensor L]

theorem layer_tens_map (h : Indep X Y) (f : Mat ι μ) :
    Y'.right μ ⊔ (Y'.right ι ⊔ X.tens Y).map (f.left κ) = Y'.right μ ⊔ (X.map f).tens Y := by
  rw [Lin.Sub.map_sup, map_tens h, ← sup_assoc, sup_eq_left.2 (map_le_iff.2 (right_le_comap Y' f))]

theorem comap_left_sup_right (h : Indep X Y) (f : Mat μ ι) : (X.left κ ⊔ Y.right ι).comap (f.left κ) = (X.comap f).left κ ⊔ Y.right μ := by
  refine (eq_of_le_of_rk_le (sup_le ((left_comap ..).trans_le (comap_mono _ le_sup_left))
    ((right_le_comap Y f).trans (comap_mono _ le_sup_right))) ?_).symm
  have e : exc (map (f.left κ) ⊤) (X.left κ ⊔ Y.right ι) = exc (Y.right ι ⊔ (map f ⊤).tens ⊤) (Y.right ι ⊔ X.tens ⊤) := by
    simp only [exc, tens_top, left_map, left_top]; congr 2 <;> order
  rw [rk_left_sup_right (by indep), rk_comap, rk_comap, e, exc_right_sup_tens .top_right (by indep) .top_right h le_top]; simp

theorem layer_tens_comap (h : Indep X Y') (l : Y' ≤ Y) (f : Mat μ ι) :
    (Y'.right ι ⊔ X.tens Y).comap (f.left κ) ⊓ Y.right μ = Y'.right μ ⊔ (X.comap f).tens Y := by
  rw [tens, tens, ← sup_inf_assoc_of_le _ (right_mono (κ := ι) l), ← sup_inf_assoc_of_le _ (right_mono (κ := μ) l)]
  rw [comap_inf, inf_assoc, inf_eq_right.2 (right_le_comap Y f), sup_comm, comap_left_sup_right h, sup_comm]

theorem exc_tens_tens_le_add {X' : L.Sub ι} (h : Indep X Y) (h' : Indep X' Y) (k : Indep X' Y') :
    exc (X.tens Y) (X'.tens Y') ≤ exc X X' * rk Y + rk X' * exc Y Y' := by
  rw [← exc_tens_left_eq_mul_rk h h', ← exc_tens_right_eq_rk_mul h' k]; exact excess_triangle₄ ..

theorem dist_tens_tens_le {X' : L.Sub ι} (h : Indep X Y) (h' : Indep X' Y) (k : Indep X' Y') :
    dist (X.tens Y) (X'.tens Y') ≤ dist X X' * rk Y + rk X' * dist Y Y' := by
  rw [← dist_tens_left h h', ← dist_tens_right h' k]; exact dist_triangle ..

end GaussianFoundations
