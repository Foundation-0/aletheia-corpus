module

public import AbcConjecture.Foundations.HadamardValuedLattices.MatrixAction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure PP (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [addCommGroup₂ : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (act W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (act W t) ∈ D ι
attribute [instance] PP.addCommGroup₂ PP.mod

namespace PP
variable {R : Type} [CommRing R] (M : PP.{u} R)
theorem top_mem (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.comap_mem (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [act, funext_iff]
theorem oplus_mem {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    oplus A B ∈ M.D (ι ⊕ κ) := by
  simpa [oplus] using M.inf_mem (M.comap_mem (sel R Sum.inl) hA) (M.comap_mem (sel R Sum.inr) hB)
theorem iInf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.top_mem ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (act M.W t), M.map_mem t A.2⟩
def Sub.comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (act M.W t), M.comap_mem t B.2⟩
def Sub.oplus (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨AbcFoundations.oplus A.1 B.1, M.oplus_mem A.2 B.2⟩
theorem pi_mem {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem fun j => by simpa using M.comap_mem (sel R fun i => (i, j)) (A j).2
def Sub.pi {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), pi_mem A⟩
theorem pow_mem (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem fun i => by
    have h := M.comap_mem (sel R fun _ : Unit => i) U.2
    rw [act_sel_eq_funLeft] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem ι U⟩
def Sub.col (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : PP.{u} R) (N : PP.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  app_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.comap t) = (app κ B).comap t
structure Congr (M : PP.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.comap t) (B.comap t)
end PP
namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R}
inductive Word (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → Word 𝒰 Unit U
  | bot (ι) [Fintype ι] : Word 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : Word 𝒰 ι A → Word 𝒰 ι B → Word 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : Word 𝒰 ι A → Word 𝒰 ι B → Word 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : Word 𝒰 ι A → Word 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : Word 𝒰 κ B → Word 𝒰 ι (B.comap t)
end PP
structure PP.Act {R : Type} [CommRing R] (G : Type) [Group G] (M : PP.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure IsPositivePrimitiveSystem (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (act W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (act W t) ∈ D ι
@[reducible] def PP.of {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : IsPositivePrimitiveSystem R W D) : PP.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  comap_mem := h.comap_mem

end AbcFoundations
