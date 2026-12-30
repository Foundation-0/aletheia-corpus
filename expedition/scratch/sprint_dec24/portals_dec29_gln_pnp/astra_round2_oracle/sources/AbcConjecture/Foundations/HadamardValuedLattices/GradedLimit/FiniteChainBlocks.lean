module

public import AbcConjecture.Foundations.HadamardValuedLattices.SubquotientLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit_eq (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => mem_pow.trans ⟨fun h => h (), fun h _ => h⟩

def blk (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi T).comap (sel R fun p : ι × J => (p.1, (), p.2))

theorem mem_blk {T : J → M.Sub ι} {x} : x ∈ (blk T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  mem_comap_selection_iff.trans mem_pi

theorem blk_inf (S T : J → M.Sub ι) : blk S ⊓ blk T = blk fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [coe_inf, Submodule.mem_inf, mem_blk, forall_and]

theorem blk_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : blk S ≤ blk T := comap_mono _ (pi_mono h)

theorem blk_sup (S T : J → M.Sub ι) : blk S ⊔ blk T = blk fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (blk_mono fun _ => le_sup_left) (blk_mono fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_blk.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, mem_blk.2 ha, fun p => b p.2.2 p.1, mem_blk.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem rows_pi (U : J → M.Sub Unit) : (Sub.pi U).rows ι = blk fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [mem_rows, mem_pi, mem_blk, mem_pow]
    exact forall_comm

theorem _root_.AbcFoundations.PP.Hom.app_blk {N : PP.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (blk T) = blk fun j => φ.app ι (T j) := by
  rw [blk, φ.app_comap, φ.app_pi, blk]
end PP.Sub

namespace Len
variable {R : Type} [CommRing R] {M : Len.{u} R} {κ : Type} [Fintype κ] {A B : M.toPP.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_pow (U : (M.sq A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sq A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, PP.Sub.mem_pow.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), PP.Sub.mem_pow.2 fun i => (hx i).2⟩⟩
end Len

namespace FiniteLengthSystem.FChain
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} (C : M.FChain) {ι : Type} [Fintype ι]
open PP.Sub HCone

def above (S : C.gr.Sub ι) : M.Sub (ι × Unit × Fin C.n) := Len.lift S
theorem above_le {S T : C.gr.Sub ι} : C.above S ≤ C.above T ↔ S ≤ T := Len.lift_le
theorem above_injective : Function.Injective (C.above (ι := ι)) := Len.lift_injective
theorem above_inf (S T : C.gr.Sub ι) : C.above (S ⊓ T) = C.above S ⊓ C.above T := Len.lift_inf S T
theorem above_sup (S T : C.gr.Sub ι) : C.above (S ⊔ T) = C.above S ⊔ C.above T := Len.lift_sup S T

theorem above_grMap (S : M.Sub ι) :
    C.above (C.grMap ι S) = blk fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  PP.Sub.ext fun x => (C.mem_grMap S x).trans mem_blk.symm

theorem pow_step_le (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := pow_mono (C.step_le j)

theorem grMap_inf_of_comparable {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.grMap ι (S ⊓ T) = C.grMap ι S ⊓ C.grMap ι T := by
  refine C.above_injective ?_
  rw [above_inf, above_grMap, above_grMap, above_grMap, blk_inf]
  refine congrArg blk (funext fun j => ?_)
  have l := C.pow_step_le (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem jointLaw_gradedFiltration_of_comparable (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    Fil.law2 (C.grFil x) (C.grFil y) = Fil.law2 x y :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [Fil.jointLaw_Ici_prod_Ici]
    exact (C.degen.lengthGr Unit _).symm.trans
      (congrArg lg (C.grMap_inf_of_comparable fun j => by rw [pow_unit_eq]; exact h j b))

theorem product_grFil_of_comparable (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    ip (C.grFil x) (C.grFil y) = ip x y := by rw [Fil.ip_eq_integral_law2, Fil.ip_eq_integral_law2, C.jointLaw_gradedFiltration_of_comparable x h]

open Classical in
def endOf (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem le_endOf (p) (j : Fin C.n) : C.c j.succ ≤ C.endOf p j := by
  rw [endOf]; split_ifs; exacts [C.step_le j, le_rfl]
theorem endOf_le (p) (j : Fin C.n) : C.endOf p j ≤ C.c j.castSucc := by
  rw [endOf]; split_ifs; exacts [le_rfl, C.step_le j]
theorem endOf_pos {p} {j : Fin C.n} (h : p j) : C.endOf p j = C.c j.castSucc := ite_eq_left h
theorem endOf_neg {p} {j : Fin C.n} (h : ¬p j) : C.endOf p j = C.c j.succ := ite_eq_right h

def part (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.gr.Sub ι :=
  Len.res C.pi_le (rel_ne_top _ _) (blk fun j => (C.endOf p j).pow ι)

theorem above_top : C.above (⊤ : C.gr.Sub ι) = blk fun j => (C.c j.castSucc).pow ι :=
  Len.lift_top.trans (rows_pi _)
theorem above_bot : C.above (⊥ : C.gr.Sub ι) = blk fun j => (C.c j.succ).pow ι :=
  Len.lift_bot.trans (rows_pi _)

theorem above_part (p : Fin C.n → Prop) : C.above (C.part ι p) = blk fun j => (C.endOf p j).pow ι := by
  refine (Len.lift_res _).trans ?_
  rw [rows_pi, rows_pi, inf_eq_left.2 (blk_mono fun j => pow_mono (C.endOf_le p j)),
    sup_eq_left.2 (blk_mono fun j => pow_mono (C.le_endOf p j))]

theorem pow_part (p : Fin C.n → Prop) : (C.part Unit p).pow ι = C.part ι p := by
  refine C.above_injective (PP.Sub.ext fun x => (Len.mem_lift_pow _ x).trans ?_)
  change (∀ i, _ ∈ (C.above (C.part Unit p)).1) ↔ _
  simp only [above_part, mem_blk, mem_pow, forall_const]
  exact forall_comm

theorem part_sup (p q : Fin C.n → Prop) : C.part ι p ⊔ C.part ι q = C.part ι fun j => p j ∨ q j := by
  refine C.above_injective ?_
  rw [above_sup, above_part, above_part, above_part, blk_sup]
  refine congrArg blk (funext fun j => ?_)
  rw [← pow_sup]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [endOf, hp, hq, C.step_le j]

theorem part_inf (p q : Fin C.n → Prop) : C.part ι p ⊓ C.part ι q = C.part ι fun j => p j ∧ q j := by
  refine C.above_injective ?_
  rw [above_inf, above_part, above_part, above_part, blk_inf]
  refine congrArg blk (funext fun j => ?_)
  rw [← pow_inf]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [endOf, hp, hq, C.step_le j]

theorem part_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.part ι p = ⊤ :=
  C.above_injective (by simp only [above_part, above_top, C.endOf_pos (h _)])
theorem part_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.part ι p = ⊥ :=
  C.above_injective (by simp only [above_part, above_bot, C.endOf_neg (h _)])

theorem part_finset (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.part ι (· = j) = C.part ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.part_eq_bot]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, part_sup]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem grMap_split (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.grMap ι S = C.grMap ι S ⊓ C.part ι p ⊔ C.grMap ι S ⊓ C.part ι q := by
  refine le_antisymm (C.above_le.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [above_sup, above_inf, above_inf, above_grMap, above_part, above_part, blk_inf, blk_inf, blk_sup]
  refine blk_mono fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.pow_step_le j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.endOf_pos e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.endOf_pos e]))

def levelF (v : Fin C.n → ℝ) : C.gr.F := Fil.join Finset.univ (fun j => C.part Unit (· = j)) v (by
  simpa [C.part_eq_top] using C.part_finset (ι := Unit) Finset.univ fun _ => True)

theorem levelF_step (v : Fin C.n → ℝ) (a : ℝ) : (C.levelF v).step a = C.part Unit fun j => a ≤ v j := by
  rw [levelF, Fil.join_step, part_finset]; simp

theorem powerFiltration_levelFiltration_step (v : Fin C.n → ℝ) (a : ℝ) : (powFiltration ι (C.levelF v)).step a = C.part ι fun j => a ≤ v j := by
  rw [powFiltration_step, levelF_step, pow_part]

theorem isCompl_part {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.part ι fun j => a ≤ v j) (C.part ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, part_inf]
    exact C.part_eq_bot fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, part_sup]
    exact C.part_eq_top fun j => (le_total a (v j)).imp_right neg_le_neg

theorem opp_levelF (v : Fin C.n → ℝ) : Fil.Opp (C.levelF v) (C.levelF fun j => -v j) :=
  Fil.opp_of_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [levelF_step, levelF_step]; exact C.isCompl_part ha

theorem opposite_powerFiltration_levelFiltration (v : Fin C.n → ℝ) : Fil.Opp (powFiltration ι (C.levelF v)) (powFiltration ι (C.levelF fun j => -v j)) :=
  Fil.opp_of_isCompl ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [powerFiltration_levelFiltration_step, powerFiltration_levelFiltration_step]; exact C.isCompl_part ha

theorem keepsSub_powerFiltration_levelFiltration (v : Fin C.n → ℝ) (S : M.Sub ι) :
    Fil.KeepsSub (powFiltration ι (C.levelF v)) (powFiltration ι (C.levelF fun j => -v j)) (C.grMap ι S) :=
  ((C.opposite_powerFiltration_levelFiltration v).keepsSub_iff _).2 fun a _ => by
    rw [powerFiltration_levelFiltration_step, powerFiltration_levelFiltration_step]
    exact C.grMap_split S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem keepsSub_levelF (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    Fil.KeepsSub (C.levelF v) (C.levelF fun j => -v j) (C.grMap Unit S) :=
  ((C.opp_levelF v).keepsSub_iff _).2 fun a _ => by
    rw [levelF_step, levelF_step]
    exact C.grMap_split S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem grFil_eq_levelF {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.grFil V = C.levelF v := by
  refine Fil.ext (funext fun a => C.above_injective ?_)
  rw [levelF_step, above_part]
  refine (C.above_grMap _).trans (congrArg blk (funext fun j => ?_))
  simp only [pow_unit_eq]
  rcases le_or_gt a (v j) with e | e
  · rw [C.endOf_pos e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.step_le j)]
  · rw [C.endOf_neg e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem fil_levelF {G : Type} [Group G] {a : Act G M} {b : Act G C.gr}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, Len.lift ((b.hom g).app ι S) = (a.hom g).app _ (Len.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.fil g (C.levelF v) = C.levelF v := by
  refine Fil.ext (funext fun t => C.above_injective ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.above _) = C.above _
  rw [levelF_step, above_part, PP.Hom.app_blk]
  refine congrArg blk (funext fun j => ?_)
  rw [PP.Hom.app_pow, endOf, apply_ite ((a.hom g).app Unit), ha, ha]
end FiniteLengthSystem.FChain

end AbcFoundations
