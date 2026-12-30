module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M N : PP.{u} R} {ι : Type} [hι : Fintype ι]

structure OpClosed (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap t ∈ C ι

theorem opClosed_word (𝒰 : Set (M.Sub Unit)) : OpClosed fun ι _ => {A | Word 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace OpClosed
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mem_iff (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : OpClosed C)
include h

theorem isPositivePrimitiveSystem_class : IsPositivePrimitiveSystem R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (mem_iff ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mem_iff (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (mem_iff (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (mem_iff (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  comap_mem := fun t A ⟨a, ha⟩ => (mem_iff (Sub.comap t ⟨A, a⟩)).2 (h.comap t ha)

def sys : PP.{u} R :=
  PP.of M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.isPositivePrimitiveSystem_class

def incl : h.sys.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

theorem range_incl : Set.range (h.incl.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mem_iff A).2 hA⟩, rfl⟩⟩

theorem word_mem {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : Word 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.sys where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (mem_iff _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
end OpClosed

theorem Hom.opClosed_image (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    OpClosed fun ι _ => {B | ∃ A, Word 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.app_bot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.app_inf A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.app_sup A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.app_map t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.app_comap t A⟩

theorem Hom.exists_word (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : Word 𝒰 ι B) :
    ∃ A, Word 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.opClosed_image 𝒱).word_mem (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end PP

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem opClosed_cl (h : PP.OpClosed C) : PP.OpClosed fun ι _ => ValLat.cl (L := M.Sub ι) (C ι) where
  bot ι _ := ValLat.subset_cl _ (h.bot ι)
  inf a b := ValLat.cl_inf (fun _ a _ b => h.inf a b) a b
  sup a b := ValLat.cl_sup (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (d1_map t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.comap t, h.comap t hB, (d1_comap t A B).trans_lt d⟩

theorem isPreLen_sys (h : PP.OpClosed C) :
    IsPreLen h.sys fun A B => M.rel (h.incl.app _ A) (h.incl.app _ B) where
  rel_of_le l := M.rel_of_le (h.incl.mono l)
  rel_inf A B := by rw [h.incl.app_inf, M.rel_inf]
  rel_add l l' := M.rel_add (h.incl.mono l) (h.incl.mono l')
  rel_map t A B := by rw [h.incl.app_sup, h.incl.app_map, h.incl.app_comap, M.rel_map]

theorem mem_cl_of_tendsto {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ValLat.cl s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (ValLat.rel_nonneg ..) (ValLat.rel_nonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [ValLat.d1_comm, ValLat.d1_eq]

theorem isFLen_sys (h : PP.OpClosed C) (hc : ∀ ι [Fintype ι], ValLat.cl (L := M.Sub ι) (C ι) ⊆ C ι) : IsFLen
    (PreLen.of h.sys (fun A B => M.rel (h.incl.app _ A) (h.incl.app _ B)) (isPreLen_sys h)) where
  strict e := M.strict e
  complete := PreLen.complete_of_lim fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_lim (fun n => h.incl.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_incl.ge (hc ι (mem_cl_of_tendsto (fun n => h.range_incl.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FiniteLengthSystem

end AbcFoundations
