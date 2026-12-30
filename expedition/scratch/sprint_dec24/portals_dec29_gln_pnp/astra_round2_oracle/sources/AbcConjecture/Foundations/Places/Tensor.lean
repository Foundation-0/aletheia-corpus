module

public import AbcConjecture.Foundations.Models.FiltrationModel
public import AbcConjecture.Foundations.Places.FormalWords
import AbcConjecture.Foundations.Places.Tensor.IndependentSublattices
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure PP.Closed {M : PP.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap t ∈ 𝒲 ι
theorem PP.closed_word {M : PP.{u} R} (𝒰 : Set (M.Sub Unit)) : PP.Closed fun ι _ => {S | PP.Word 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem FiniteLengthSystem.closed_cl {M : FiniteLengthSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : PP.Closed fun ι _ => M.WordClosure 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.WordClosure 𝒰 ι ↔ ∃ B, (M.genIncl 𝒰).app ι B = A :=
    (M.mem_range_genIncl 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, PP.Hom.app_bot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, PP.Hom.app_inf _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, PP.Hom.app_sup _ A B⟩
  · exact lift.2 ⟨_, PP.Hom.app_map _ t A⟩
  · exact lift.2 ⟨_, PP.Hom.app_comap _ t A⟩

namespace PP.Closed
variable {M : PP.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : PP.Closed 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem pi {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    PP.Sub.pi A ∈ 𝒲 (ι × J) := by
  rw [PP.Sub.pi_eq]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def lattice : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end PP.Closed

namespace PP.Sub
variable {M : PP.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_tens {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.tens T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi (mem_comap.trans ?_)
  rw [act_pick Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi
open Classical in
theorem tens_comm (S : M.Sub ι) (T : M.Sub κ) :
    T.tens S = (S.tens T).comap fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  ext_mem fun x => by
    refine Iff.trans ?_ mem_comap.symm
    rw [act_pick Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_tens.trans (and_comm.trans (mem_tens (x := fun k => x k.swap)).symm)
open Classical in
theorem tens_unit (S : M.Sub ι) (U : M.Sub Unit) :
    S.tens U = (S ⊓ U.pow ι).comap fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  ext_mem fun x => by
    refine Iff.trans ?_ mem_comap.symm
    rw [act_pick (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_tens.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (mem_pow (x := fun i => x (i, ()))).symm)

private theorem pi_inf_pow (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (pi fun i => V i ⊓ U) = pi V ⊓ U.pow (Unit × κ) :=
  ext_mem fun x => by
    simp only [mem_inf, mem_pi, mem_pow, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end PP.Sub

namespace FiniteLengthSystem
variable {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem length_comap_equiv (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : lg (M := M) (X.comap t) = lg X := by
  have onto : (X.comap t).map t = X := PP.Sub.ext_mem fun y => by
    simp only [PP.Sub.mem_map, PP.Sub.mem_comap, act_pick e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.comap t ⊓ PP.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => PP.Sub.mem_bot.2 <| by
    have := PP.Sub.mem_bot.1 (PP.Sub.mem_comap.1 hx.2)
    rw [act_pick e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [length_eq_map_add_ker t, onto, ker, length_bot₂, add_zero]
open Classical in
private theorem length_tensor_comm (S : M.Sub ι) (T : M.Sub κ) : lg (M := M) (T.tens S) = lg (M := M) (S.tens T) := by
  rw [PP.Sub.tens_comm]
  exact length_comap_equiv (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem length_tensor_unit (S : M.Sub ι) (U : M.Sub Unit) :
    lg (M := M) (S.tens U) = lg (M := M) (S ⊓ U.pow ι) := by
  rw [PP.Sub.tens_unit]
  exact length_comap_equiv (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end FiniteLengthSystem

def FiniteLengthSystem.Indep (M : FiniteLengthSystem.{u} R) (𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ 𝒲' κ,
    FiniteLengthSystem.lg (M := M) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T

namespace FiniteLengthSystem.Indep
variable {M : FiniteLengthSystem.{u} R} {𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 𝒲') : M.Indep 𝒲' 𝒲 := fun T hT S hS => by
  rw [length_tensor_comm, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲) (c' : PP.Closed 𝒲')
include h c c'
theorem length_inf_pow {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ 𝒲' Unit) :
    FiniteLengthSystem.lg (M := M) (S ⊓ U.pow ι) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg U := by
  rw [← length_tensor_unit, h S hS U hU]
theorem span_inf (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ 𝒲' Unit) : PP.Sub.span v (fun i => V i ⊓ U) = PP.Sub.span v V ⊓ U.pow ι := by
  rw [PP.Sub.span_eq_map_pi, PP.Sub.span_eq_map_pi, PP.Sub.pi_inf_pow]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.pi hV
  refine eq_of_le_of_length_le₂ (le_inf (PP.Sub.map_mono t inf_le_left)
    ((PP.Sub.map_mono t inf_le_right).trans (PP.Sub.map_pow_le t U))) ?_
  have h₁ := length_eq_map_add_ker (M := M) t (PP.Sub.pi V ⊓ U.pow _)
  rw [inf_right_comm, h.length_inf_pow c c' hS hU, h.length_inf_pow c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    length_eq_map_add_ker t (PP.Sub.pi V)] at h₁
  rw [h.length_inf_pow c c' (c.map t _ hS) hU]
  linarith
private theorem latIndep : LatIndep (L := M.Sub Unit) c.lattice c'.lattice :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [PP.Sub.pow_unit, val_eq_length] using h.length_inf_pow c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.mass = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ 𝒲' Unit)
include hm hy hz
theorem jointLaw_box (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ 𝒲' Unit) :
    Fil.law2 (y ⊞₂ z) (y' ⊞₂ z') = ((Fil.law2 y y').prod (Fil.law2 z z')).map fun p => p.1 + p.2 :=
  (h.latIndep c c').jointLaw_box_eq_conv hy hz hy' hz'
theorem dist_box_sq (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ 𝒲' Unit)
    (h0 : y.mean = y'.mean) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.latIndep c c').dist_box_sq hy hz hy' hz' hm h0
end FiniteLengthSystem.Indep

theorem ProductLaw.indep {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteLengthSystem.{u} K}
    {Q : LeveledPartitionParty N → Prop} {F : LeveledPartitionParty N → M.F} (h : ProductLaw Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | PP.Word (stepsOn Q F I) ι S}) fun ι _ => {S | PP.Word (stepsOn Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end AbcFoundations
