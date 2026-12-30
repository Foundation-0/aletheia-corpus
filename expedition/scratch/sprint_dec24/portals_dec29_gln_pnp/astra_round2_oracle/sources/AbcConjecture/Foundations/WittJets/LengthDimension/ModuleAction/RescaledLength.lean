module

public import AbcConjecture.Foundations.WittJets.LengthDimension.FiniteGradings

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
open FiniteLengthSystem PP

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {κ : Type} [Fintype κ]

structure Sheet (A : M.Sub κ) (c : ℝ) where
  N : FiniteLengthSystem.{0} K
  rep : N.toPP.W →ₗ[K] (κ → M.toPP.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  lengthLiftEq : ∀ S, lg (lift S) = c * lg (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toPP.defEnd, A.mapMat t ≤ A → ∃ g : N.toPP.defEnd, ∀ y, rep (g.1 y) = actEnd t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev sq0 : FiniteLengthSystem.{0} K := M.toLen.sq A ⊥ bot_le (rel_ne_top _ _)

def quotientBotRep : (sq0 A).toPP.W →ₗ[K] (κ → M.toPP.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem exists_mk (y : (sq0 A).toPP.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem quotientBotRep_injective : Function.Injective (quotientBotRep A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := exists_mk A y
  obtain ⟨x', rfl⟩ := exists_mk A y'
  exact congrArg _ (Subtype.ext e)

def powTrace (S : M.Sub Unit) : (sq0 A).Sub Unit := Len.res bot_le (rel_ne_top _ _) ((S.pow κ).rows Unit)

theorem lift_powTrace (S : M.Sub Unit) : Len.lift (powTrace A S) = (S.pow κ ⊓ A).rows Unit := by
  have bot : (⊥ : M.Sub κ).rows Unit ≤ (S.pow κ).rows Unit ⊓ A.rows Unit := fun x hx =>
    ⟨Sub.mem_rows.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.mem_rows.1 hx i),
      Sub.mem_rows.2 fun i => (bot_le : ⊥ ≤ A) (Sub.mem_rows.1 hx i)⟩
  rw [powTrace, Len.lift_res, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.coe_inf, Submodule.mem_inf, Sub.mem_rows, forall_and]

theorem mem_powTrace (S : M.Sub Unit) (y : Unit → (sq0 A).toPP.W) :
    y ∈ (powTrace A S).1 ↔ ∀ k, (fun _ : Unit => quotientBotRep A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := exists_mk A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (powTrace A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (Len.lift (powTrace A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift_powTrace, Sub.mem_rows]
  exact ⟨fun h => Sub.mem_pow.1 (h ()).1, fun h _ => ⟨Sub.mem_pow.2 h, x.2⟩⟩

theorem length_lift0_eq_length_pow_inf (S : M.Sub Unit) : lg (powTrace A S) = lg (S.pow κ ⊓ A) := by
  rw [Len.length_subquotient_eq_rel, lift_powTrace, M.rel_rows, lg]
  simp

theorem exists_end_quotientBotRep_eq_actEnd (t : Matrix κ κ M.toPP.defEnd) (ht : A.mapMat t ≤ A) :
    ∃ g : (sq0 A).toPP.defEnd, ∀ y, quotientBotRep A (g.1 y) = actEnd t (quotientBotRep A y) := by
  have bot : (⊥ : M.Sub κ).mapMat t ≤ ⊥ := (Submodule.map_bot (actEnd t)).le
  obtain ⟨g, hg⟩ := exists_sqMat bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_mk A y
  exact congrArg (quotientBotRep A) (hg x)

theorem exists_sheet (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (Sheet A c) :=
  ⟨{ N := (sq0 A).rescale c hc
     rep := quotientBotRep A
     inj := quotientBotRep_injective A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := exists_mk A y
       exact x.2
     lift := powTrace A
     mem_lift := mem_powTrace A
     lengthLiftEq S := (length_rescale₂ _ c hc _).trans (congrArg _ (length_lift0_eq_length_pow_inf A S))
     op := exists_end_quotientBotRep_eq_actEnd A }⟩
end Construction

namespace Sheet
variable {A : M.Sub κ} {c : ℝ} (Z : Sheet A c)

theorem lift_inf (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.coe_inf, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem end_ext {g g' : Z.N.toPP.defEnd} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem length_lift_le (hc : 0 ≤ c) (S : M.Sub Unit) : lg (Z.lift S) ≤ c * (Fintype.card κ * lg S) := by
  rw [Z.lengthLiftEq, ← length_pow₃]
  exact mul_le_mul_of_nonneg_left (length_strictMono.monotone inf_le_left) hc

theorem le_length_lift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * lg S) ≤ lg (Z.lift S) := by
  have onto : S.pow ι ≤ (S.pow κ ⊓ A).map (sel K f) := fun x hx => by
    refine Sub.mem_map_selection_iff.2 ⟨Function.extend f x 0, ⟨Sub.mem_pow.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.mem_pow.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.lengthLiftEq, ← length_pow₃]
  exact mul_le_mul_of_nonneg_left ((length_strictMono.monotone onto).trans (length_map_le₆ _ _)) hc
end Sheet

end AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
