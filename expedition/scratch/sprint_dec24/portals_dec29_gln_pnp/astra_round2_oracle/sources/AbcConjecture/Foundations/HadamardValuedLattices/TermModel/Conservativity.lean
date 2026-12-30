module

public import AbcConjecture.Foundations.HadamardValuedLattices.TermModel.Entailment

@[expose] public section

noncomputable section
namespace AbcFoundations.Strict
open PP Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive Var (M : PP.{u} R) : Type u
  | wit (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → Var M) (j : Fin m) : Var M

structure Task (M : PP.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → Var M

variable {M : PP.{u} R}

def Var.depth : Var M → ℕ
  | .wit _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def Var.task : Var M → Task M
  | .wit n m T x _ => ⟨n, m, T, x⟩

namespace Task
variable (g : Task M)

def wit (j : Fin g.m) : Var M := .wit g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def form : Submodule R (Var M → M.W) := pull (Sum.elim g.x g.wit) g.T

def pre : Submodule R (Var M → M.W) := pull g.x (g.T.map (sel R Sum.inl))

@[simp] theorem task_witness (j : Fin g.m) : (g.wit j).task = g := rfl

theorem witness_injective : Injective g.wit := fun _ _ h => by simpa [wit] using h

theorem depth_x_lt (i : Fin g.n) : (g.x i).task.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).task.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def others : Set (Var M) := {a | a.task ≠ g}

variable {g} {h : Task M}

theorem range_x_subset (hd : h.depth ≤ g.depth) : range h.x ⊆ g.others := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.depth_x_lt i) (not_lt.2 hd)

theorem on_form (hd : h.depth ≤ g.depth) (hne : h ≠ g) : IsFormulaOn M g.others h.form :=
  on_pull (by rw [Sum.range_eq]; exact union_subset (range_x_subset hd) (range_subset_iff.2 fun _ => hne)) _

end Task

variable (c : M.Congr)

def conj (G : Finset (Task M)) : Submodule R (Var M → M.W) := G.inf Task.form

theorem conj_anti {G H : Finset (Task M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def Good (G : Finset (Task M)) : Prop := ∀ g ∈ G, Entails₂ c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (Task M)} {A B : Submodule R (Var M → M.W)}

theorem Good.union [DecidableEq (Task M)] (hG : Good c G) (hH : Good c H) : Good c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).mono_left (conj_anti (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).mono_left (conj_anti (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Good.insert [DecidableEq (Task M)] (hG : Good c G) {g : Task M}
    (hg : Entails₂ c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Good c (insert g G) := by
  intro h hh
  refine Entails₂.mono_left ?_ (conj_anti (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem Good.subset (hG : Good c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Good c H := by
  refine fun h hh => (hG h (hHG hh)).mono_left (conj_anti fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem Good.le_erase [DecidableEq (Task M)] (hG : Good c G) {g : Task M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : IsFormulaOn M g.others A) (h : Entails₂ c (conj G) A) : Entails₂ c (conj (G.erase g)) A := by
  have hC : IsFormulaOn M g.others (conj (G.erase g)) := on_finsetInf _ fun h hh =>
    Task.on_form (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.form := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Entails₂ c (conj (G.erase g)) g.pre := (hG g hg).mono_left <| conj_anti fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Entails₂.elim hC hA (Task.range_x_subset le_rfl) g.witness_injective (fun j h => h rfl) (e ▸ h)
  exact (hC.le_refl.inf hpre).trans key

theorem Good.le_subset (hG : Good c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → IsFormulaOn M g.others A) (h : Entails₂ c (conj G) A) : Entails₂ c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | hne
    · exact h.mono_left (conj_anti (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image Task.depth hne
      obtain ⟨hg, hgH⟩ := Finset.mem_sdiff.1 hg
      have hmax' : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases hkH : k ∈ H
        · exact hd g hg hgH k hkH
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, hkH⟩)
      have hsub := Finset.erase_subset g G
      have hgood : Good c (G.erase g) := hG.subset hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun hne => hn (Finset.mem_erase.2 ⟨hne, hk⟩)
        exact hmax' l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hgood (Finset.subset_erase.2 ⟨hHG, hgH⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.le_erase hg hmax' (hA g hg hgH) h)

def Holds (c : M.Congr) (A : Submodule R (Var M → M.W)) : Prop := ∃ G, Good c G ∧ Entails₂ c (conj G) A

theorem holds_top : Holds c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), le_top'⟩

theorem Holds.of_Le (h : Holds c A) (hAB : Entails₂ c A B) : Holds c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem Holds.mono (h : Holds c A) (hAB : A ≤ B) : Holds c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.mono_right hAB⟩

theorem Holds.inf (hA : Holds c A) (hB : Holds c B) : Holds c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.union hH, (hA.mono_left (conj_anti Finset.subset_union_left)).inf
    (hB.mono_left (conj_anti Finset.subset_union_right))⟩

theorem conj_le_form {g : Task M} (hg : g ∈ G) : Entails₂ c (conj G) g.form :=
  (on_pull (subset_univ _) g.T).le_refl.mono_left (Finset.inf_le hg)

theorem Holds.form {g : Task M} (h : Holds c g.pre) : Holds c g.form := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insert (hG.le_subset (Finset.filter_subset _ _) ?_ ?_ h),
    conj_le_form (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have hkg : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 hkg)
  · intro k hk hn
    exact on_pull (Task.range_x_subset (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem Holds.reflect {g : Task M} (hg : g.n = 0) (hA : IsFormulaOn M (range g.wit) A) (h : Holds c A) : Entails₂ c g.form A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [Task.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [Task.pre, mem_pull, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : Good c (insert g G) := hG.insert (hpre ▸ le_top')
  have key := hG'.le_subset (H := {g}) (by simp) (by simp [hd]) ?_ (h.mono_left (conj_anti (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end AbcFoundations.Strict
