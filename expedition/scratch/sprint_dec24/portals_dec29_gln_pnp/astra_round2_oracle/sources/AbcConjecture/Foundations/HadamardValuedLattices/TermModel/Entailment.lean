module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus

@[expose] public section

noncomputable section
namespace AbcFoundations.Strict
open PP Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : PP.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_enum {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem exists_factor {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem exists_common (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := exists_enum ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := exists_factor (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := exists_factor (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.comap (sel R f)).map (sel R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 h
    exact Sub.mem_comap_selection_iff.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.mem_map_selection_iff.2 ⟨_, Sub.mem_comap_selection_iff.2 (e.symm ▸ h), e⟩

theorem map_inl_comap (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap (sel R (Sum.map f id))).map (sel R Sum.inl) = (T.map (sel R Sum.inl)).comap (sel R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 h
    exact Sub.mem_comap_selection_iff.2 (Sub.mem_map_selection_iff.2 ⟨_, Sub.mem_comap_selection_iff.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_selection_iff.1 (Sub.mem_comap_selection_iff.1 h)
    refine Sub.mem_map_selection_iff.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.mem_comap_selection_iff.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem congr_inf (c : M.Congr) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.comap (sel R f)) :=
  Submodule.ext fun _ => by rw [mem_pull, mem_pull, Sub.mem_comap_selection_iff]; rfl

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem le_of_pull_le {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull.1 (h (mem_pull.2 (e.symm ▸ hy)))
  rwa [e] at this

def IsFormulaOn (M : PP.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem on_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : IsFormulaOn M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem IsFormulaOn.mono {s t : Set X} {A} (h : IsFormulaOn M s A) (hst : s ⊆ t) : IsFormulaOn M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact on_pull (hx.trans hst) S

theorem on_top (s : Set X) : IsFormulaOn M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem IsFormulaOn.inf {s : Set X} {A B} (hA : IsFormulaOn M s A) (hB : IsFormulaOn M s B) : IsFormulaOn M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.oplus T, by simp [hx, hy], rfl⟩

theorem on_finsetInf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, IsFormulaOn M s (A j)) : IsFormulaOn M s (G.inf A) :=
  Finset.inf_induction (on_top s) (fun _ a _ b => a.inf b) h

def Entails₂ (c : M.Congr) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.Congr} {A B C : Submodule R (X → M.W)}

theorem le_pull (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Entails₂ c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Entails₂.mono_left (h : Entails₂ c B C) (hAB : A ≤ B) : Entails₂ c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Entails₂.mono_right (h : Entails₂ c A B) (hBC : B ≤ C) : Entails₂ c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem IsFormulaOn.le_refl {s : Set X} (h : IsFormulaOn M s A) : Entails₂ c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact le_pull x (c.of_le le_rfl)

theorem le_top' : Entails₂ c A ⊤ := (on_top univ).le_refl.mono_left le_top

theorem Entails₂.trans (h : Entails₂ c A B) (h' : Entails₂ c B C) : Entails₂ c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (le_of_pull_le hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Entails₂.inf (h : Entails₂ c A B) (h' : Entails₂ c A C) : Entails₂ c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := exists_common x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  exact ((le_pull w (congr_inf c (c.comap _ h₂) (c.comap _ h₂'))).mono_left (le_inf h₁ h₁')).mono_right
    (inf_le_inf h₃ h₃')

theorem Entails₂.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Entails₂ c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common z y
  simp only [pull_comp] at h₁ h₃
  have h := c.trans (c.of_le (le_of_pull_le hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (le_of_pull_le hw h₃)))
  simpa only [map_comap_selection_of_injective hz.of_comp] using c.map (sel R f) h

theorem Entails₂.elim {s : Set X} (hC : IsFormulaOn M s C) (hA : IsFormulaOn M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (hys : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Entails₂ c (C ⊓ pull (Sum.elim x y) T) A) :
    Entails₂ c (C ⊓ pull x (T.map (sel R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := exists_enum (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := exists_factor (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := exists_factor (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := exists_factor (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hys j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap (sel R Sum.inl)) := fun S =>
    pull_comp (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp] at h ⊢
  rw [e₁, e₁, ← pull_inf] at h
  have h' := c.map (sel R Sum.inl) (h.congr hwy)
  rw [map_comap_selection_of_injective Sum.inl_injective, inf_comm, Sub.map_inf_comap, map_inl_comap, inf_comm] at h'
  exact le_pull w h'

def ev (M : PP.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem ev_apply {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def vars (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem ev_vars {α : Type} (x : α → X) (ω : X → M.W) : ev M (vars R x) ω = ω ∘ x := by
  funext i; simp [ev_apply, vars]

theorem ev_act (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (act (X →₀ R) t v) ω = act M.W t (ev M v ω) := by
  funext k; simp [ev_apply, act_apply]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_sub {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_smul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [ev_apply]

theorem ev_zero {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [ev_apply]

theorem exists_matrix (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = act (X →₀ R) V (vars R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := exists_enum (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [act_apply, vars, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def sub {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_sub {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ sub v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem sub_vars {α : Type} (x : α → X) (S : M.Sub α) : sub (vars R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_sub, ev_vars, mem_pull]

theorem sub_act (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    sub (act (X →₀ R) t v) S = sub v (S.comap t) :=
  Submodule.ext fun ω => by rw [mem_sub, ev_act, mem_sub, Sub.mem_comap]

theorem le_sub (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Entails₂ c (sub v S) (sub v T) := by
  obtain ⟨n, x, V, rfl⟩ := exists_matrix v
  rw [sub_act, sub_act, sub_vars, sub_vars]
  exact le_pull x (c.comap V h)

end AbcFoundations.Strict
