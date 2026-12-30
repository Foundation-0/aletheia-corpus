module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements

@[expose] public section

open Matrix
noncomputable section
namespace AbcFoundations.Presentations
open PP PP.Sub
universe u

structure Pres (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [finν : Fintype ν]
  [finμ : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] Pres.finν Pres.finμ

namespace Pres
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : PP.{u} R}

def eval (d : Pres R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.pi fun j => U (d.a j)).comap (sel R Prod.snd) ⊓ comap d.k ⊥).map d.p

def Onto (d : Pres R A ι) : Prop := ∀ y z, ∃ x, act R d.k x = y ∧ act R d.p x = z

def gen (a : A) : Pres R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def bot (ι : Type) : Pres R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : Pres R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : Pres R A ι) : Pres R A κ := ⟨d.a, d.k, t * d.p⟩
def sup (d d' : Pres R A ι) : Pres R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def oplus (d : Pres R A ι) (d' : Pres R A κ) : Pres R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def infComap (t : Matrix κ ι R) (d : Pres R A ι) (d' : Pres R A κ) : Pres R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem mem_eval {d : Pres R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ act M.W d.k x = 0 ∧ act M.W d.p x = y := by
  simp only [eval, mem_map, mem_inf, mem_pi, mem_comap, act_sel_apply_eq_comp, mem_bot, and_assoc]
  rfl

private theorem elim_eq_zero {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [mem_eval, gen, act_zero, act_one]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_bot : (bot ι).eval U = ⊥ := map_zero_matrix _

theorem eval_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [mem_eval, pow, act_zero, act_one, mem_pow]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem eval_map (t : Matrix κ ι R) (d : Pres R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.map_map ..).symm

theorem eval_sup (d d' : Pres R A ι) : (d.sup d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_sup, mem_eval, sup, act_fromBlocks, act_fromCols, act_zero, zero_add, add_zero, elim_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem eval_oplus (d : Pres R A ι) (d' : Pres R A κ) : (d.oplus d').eval U = (d.eval U).oplus (d'.eval U) :=
  Sub.ext fun y => by
    simp only [mem_oplus, mem_eval, oplus, act_fromBlocks, act_zero, zero_add, add_zero, elim_eq_zero]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_infComap (t : Matrix κ ι R) (d : Pres R A ι) (d' : Pres R A κ) :
    (d.infComap t d').eval U = d.eval U ⊓ (d'.eval U).comap t := Sub.ext fun y => by
  simp only [mem_inf, mem_comap, mem_eval, infComap, act_fromRows, act_fromBlocks, act_fromCols, act_zero, act_neg,
    act_mul, zero_add, add_zero, elim_eq_zero, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section Onto
theorem onto_gen (a : A) : (gen a : Pres R A Unit).Onto := fun _ z => ⟨z, funext Empty.rec, act_one z⟩

omit [Fintype κ] in
theorem Onto.map {t : Matrix κ ι R} (ht : Function.Surjective (act R t)) {d : Pres R A ι} (h : d.Onto) :
    (d.map t).Onto := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, act_mul ..⟩

omit [Fintype ι] [Fintype κ] in
theorem Onto.oplus {d : Pres R A ι} {d' : Pres R A κ} (h : d.Onto) (h' : d'.Onto) : (d.oplus d').Onto := by
  change ∀ y z, ∃ x, act R (fromBlocks d.k 0 0 d'.k) x = y ∧ act R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [act_fromBlocks, act_zero, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem Onto.infComap (t : Matrix κ ι R) {d : Pres R A ι} {d' : Pres R A κ} (h : d.Onto) (h' : d'.Onto) :
    (d.infComap t d').Onto := by
  change ∀ y z, ∃ x, act R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    act R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [act_fromRows, act_fromBlocks, act_fromCols, act_zero, act_neg, act_mul, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (act R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end Onto

theorem exists_fin (d : Pres R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.Onto → Function.Surjective (act R (fromRows k p))) ∧ ∀ (M : PP.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.pi (fun j => U (a j)) ⊓ comap k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [act_fromRows, act_submatrix, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [mem_eval, mem_map, mem_inf, mem_pi, mem_comap, act_submatrix, mem_bot, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end Pres

theorem vol_map_inf_ker {R : Type} [CommRing R] (N : NormSys.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toPP.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.vol ((S ⊓ comap k ⊥).map p) = N.vol (S.map (fromRows k p)) - N.vol (S.map k) := by
  classical
  have split := NormSys.vol_split (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).comap (fromRows 0 1) = (S ⊓ comap k ⊥).map p := Sub.ext fun y => by
    simp only [mem_comap, mem_map, mem_inf, mem_bot, act_fromRows, act_zero, act_one, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.map_map, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem length_map_inf_ker₂ {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FiniteLengthSystem.lg ((S ⊓ comap k ⊥).map p : M.Sub ι) =
      FiniteLengthSystem.lg (S.map (fromRows k p) : M.Sub _) - FiniteLengthSystem.lg (S.map k : M.Sub κ) := by
  have kernel : comap (fromRows k p) (⊥ : M.Sub _) = comap k ⊥ ⊓ comap p ⊥ := Sub.ext fun x => by
    simp [act_fromRows, funext_iff]
  have h₁ := FiniteLengthSystem.length_eq_map_add_ker k S
  have h₂ := FiniteLengthSystem.length_eq_map_add_ker (fromRows k p) S
  have h₃ := FiniteLengthSystem.length_eq_map_add_ker p (S ⊓ comap k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end AbcFoundations.Presentations
