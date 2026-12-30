module

public import AbcConjecture.Foundations.Places.Real.Tags.Scale
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTags
open Arith PP.Sub Matrix

structure Sp (A : Arith) (σ : RScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.Word (S J)
  slim : IsCubeRootBounded σ fun J => Fintype.card (ι J)
attribute [instance] Sp.fin

variable {A : Arith} {σ : RScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace Sp
abbrev Mat (X : Sp A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem slim_card_sum (X Y : Sp A σ) : IsCubeRootBounded σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.slim.add Y.slim
theorem slim_card_sigma (X : κ → Sp A σ) : IsCubeRootBounded σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using IsCubeRootBounded.sum Finset.univ fun i => (X i).slim

@[reducible] def top (A : Arith) (σ : RScale) (ρ : Type) [Fintype ρ] : Sp A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => word_top, isCubeRootBounded_const σ _⟩
@[reducible] def plus (X Y : Sp A σ) : Sp A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => subDirectSum (X.S J) (Y.S J), fun J => word_osum_of_word (X.word J) (Y.word J), slim_card_sum X Y⟩
@[reducible] def sigma (X : κ → Sp A σ) : Sp A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (sel ℚ (Sigma.mk i)),
    fun J => word_iInf fun i => word_comap _ ((X i).word J), slim_card_sigma X⟩

theorem mem_sigma {X : κ → Sp A σ} {J : ℕ} {x} :
    x ∈ ((sigma X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (mem_finset_inf (M := A.M.toPP)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact mem_comap_selection_iff
end Sp

def cols {X : κ → Sp A σ} (t : ∀ i, (X i).Mat ρ) : (Sp.sigma X).Mat ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem act_sigma {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    act A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, act A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [act_apply, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem act_cols {X : κ → Sp A σ} (t : ∀ i, (X i).Mat ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    act A.M.W (cols t J) x = ∑ i, act A.M.W (t i J) fun a => x ⟨i, a⟩ := act_sigma (fun i => t i J) x

open Classical in
def flo (σ : RScale) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := Npow (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem floor_matrix_apply (φ : ℝ) (J : ℕ) (k j : ρ) : flo σ ρ φ J k j = if k = j then Npow (σ.u J) (-φ) else 0 := by
  simp [flo, one_apply]

theorem act_floor₂ (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : act A.M.W (flo σ ρ φ J) x = Npow (σ.u J) (-φ) • x := by
  classical
  rw [flo, act_smul, act_one]

def LeAtRate (a : ℝ) (X' : Sp A σ) (t' : X'.Mat ρ) (X : Sp A σ) (t : X.Mat ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, Grow σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    act A.M.W (g J) x ∈ (X.S J).1 ∧ act A.M.W (t' J) x = act A.M.W (t J) (act A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : Sp A σ} {t : X.Mat ρ} {t' : X'.Mat ρ} {t'' : X''.Mat ρ} {s : Y.Mat ρ}

theorem LeAtRate.bel_zero_of_selection (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ act A.M.W (t' J) x = act A.M.W (t J) (x ∘ f J)) : LeAtRate 0 X' t' X t :=
  ⟨_, grow_zero_selection f, .of_forall fun J x hx => by simpa only [act_sel_apply_eq_comp] using h J x hx⟩

theorem LeAtRate.of_eq {t t' : X.Mat ρ} (h : ∀ J, t' J = t J) : LeAtRate 0 X t' X t :=
  .bel_zero_of_selection (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem LeAtRate.refl (X : Sp A σ) (t : X.Mat ρ) : LeAtRate 0 X t X t := .of_eq fun _ => rfl

theorem LeAtRate.mono (h : LeAtRate a X' t' X t) (le : a ≤ b) : LeAtRate b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem LeAtRate.trans' (h' : LeAtRate a X'' t'' X' t') (h : LeAtRate b X' t' X t) : LeAtRate (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.slim n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [act_mul, e']
  exact h _ m'

theorem LeAtRate.trans (h' : LeAtRate a X'' t'' X' t') (h : LeAtRate 0 X' t' X t) : LeAtRate a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem LeAtRate.zero : LeAtRate a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, grow_zero, .of_forall fun J x _ => by simp⟩

theorem LeAtRate.add {t₁ t₂ : X'.Mat ρ} (h₁ : LeAtRate a X' t₁ X t) (h₂ : LeAtRate a X' t₂ X t) :
    LeAtRate a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [act_add, act_add, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem LeAtRate.sum {I : Type} (s : Finset I) {t' : I → X'.Mat ρ} (h : ∀ i, LeAtRate a X' (t' i) X t) :
    LeAtRate a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using LeAtRate.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem LeAtRate.of_smul {t t' : X.Mat ρ} {c : ℕ → ℚ} (hc : HasScalarGrowth σ a c) (h : ∀ J, t' J = c J • t J) :
    LeAtRate a X t' X t := by
  refine ⟨_, add_zero a ▸ (grow_zero_selection fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, act_smul, act_smul, act_sel_apply_eq_comp, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem LeAtRate.mul [Fintype ρ] (h : LeAtRate a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    LeAtRate a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJ x hx => ⟨(hJ x hx).1, by rw [act_mul, act_mul, (hJ x hx).2]⟩⟩

theorem LeAtRate.smul (h : LeAtRate a X' t' X t) (c : ℕ → ℚ) : LeAtRate a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJ x hx => ⟨(hJ x hx).1, by rw [act_smul, act_smul, (hJ x hx).2]⟩⟩

theorem LeAtRate.plus (h' : LeAtRate a X' t' X t) (h'' : LeAtRate a X'' t'' X t) :
    LeAtRate a (X'.plus X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.fromCols n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := mem_oplus.1 hx
  rw [act_fromCols, act_fromCols, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem LeAtRate.sigma {X' : κ → Sp A σ} {t' : ∀ i, (X' i).Mat ρ} (h : ∀ i, LeAtRate a (X' i) (t' i) X t) :
    LeAtRate a (Sp.sigma X') (cols t') X t := by
  choose g n h using h
  refine ⟨_, Grow.sigma n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [act_cols, act_sigma fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (Sp.mem_sigma.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (Sp.mem_sigma.1 hx i)).2⟩

theorem LeAtRate.inl (X Y : Sp A σ) (t : X.Mat ρ) (s : Y.Mat ρ) :
    LeAtRate 0 X t (X.plus Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (grow_zero_selection fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transpose, .of_forall fun J x hx => ?_⟩
  have e : act A.M.W (sel ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [act_apply, sel]
  rw [e, act_fromCols]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem LeAtRate.inr (X Y : Sp A σ) (t : X.Mat ρ) (s : Y.Mat ρ) :
    LeAtRate 0 Y s (X.plus Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (grow_zero_selection fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transpose, .of_forall fun J x hx => ?_⟩
  have e : act A.M.W (sel ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [act_apply, sel]
  rw [e, act_fromCols]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem LeAtRate.incl (X : κ → Sp A σ) (t : ∀ i, (X i).Mat ρ) (i : κ) : LeAtRate 0 (X i) (t i) (Sp.sigma X) (cols t) := by
  classical
  refine ⟨_, (grow_zero_selection fun J => Sigma.mk (β := fun i => (X i).ι J) i).transpose, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => act A.M.W (sel ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [act_apply, sel]
    · simp [act_apply, sel, h]
  rw [act_cols, Sp.mem_sigma]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end RealTags
end AbcFoundations
