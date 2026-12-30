module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.WittJets.LengthDimension.SubquotientOperators.TensorImage
import AbcConjecture.Foundations.WittJets.LengthDimension.SubquotientOperators.InducedOperators

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

structure Grd (M : FiniteLengthSystem.{0} K) (ι : Type) where
  π : ι →₀ M.toPP.defEnd
  idem : ∀ i, π i * π i = π i
  orth : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace Grd
variable {ι : Type} (G : Grd M ι)
open Classical in
def pr (s : Set ι) : M.toPP.defEnd := G.π.sum fun i f => if i ∈ s then f else 0
def sub (s : Set ι) : M.Sub Unit := Sub.mapEnd (G.pr s) ⊤
def Graded (S : M.Sub Unit) : Prop := ∀ i, S.mapEnd (G.π i) ≤ S

open Classical in
private theorem proj_eq_sum₂ (s : Set ι) : G.pr s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem projection_mul_idempotent (s : Set ι) (i : ι) : G.pr s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [proj_eq_sum₂, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.orth j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem projection_singleton (i : ι) : G.pr {i} = G.π i := by
  rw [proj_eq_sum₂, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem projection_mul_eq_inter (s s' : Set ι) : G.pr s * G.pr s' = G.pr (s ∩ s') := by
  rw [G.proj_eq_sum₂ s', proj_eq_sum₂ G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', projection_mul_idempotent]
theorem projection_univ : G.pr Set.univ = 1 := by
  simpa [pr] using G.total
theorem projection_union {s s' : Set ι} (h : Disjoint s s') : G.pr (s ∪ s') = G.pr s + G.pr s' := by
  rw [proj_eq_sum₂, proj_eq_sum₂, proj_eq_sum₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem proj_apply_proj_eq_inter (s s' : Set ι) (w : M.toPP.W) : (G.pr s).1 ((G.pr s').1 w) = (G.pr (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.projection_mul_eq_inter s s')) w
private theorem mem_sub {s : Set ι} {x : Unit → M.toPP.W} : x ∈ (G.sub s).1 ↔ (G.pr s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.proj_apply_proj_eq_inter s s _).trans (by rw [Set.inter_self]; rfl)
private theorem mapEnd_projection_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.pr s) ≤ S := by
  classical
  rw [proj_eq_sum₂]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)) ((Sub.mapEnd_zero A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.mapEnd_zero A).trans_le bot_le
private theorem sub_singleton (i : ι) : G.sub {i} = Sub.mapEnd (G.π i) ⊤ := by rw [sub, projection_singleton]
private theorem mapEnd_projection_mul_le (s : Set ι) (f : M.toPP.defEnd) (A : M.Sub Unit) :
    A.mapEnd (G.pr s * f) ≤ G.sub s := (Sub.mapEnd_mul _ _ A).trans_le ((Sub.gc_mapEnd _).monotone_l le_top)
theorem sub_mono {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.sub s ≤ G.sub s' := by
  refine G.mapEnd_projection_le fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.mapEnd_zero]
    exact bot_le
  · have := G.mapEnd_projection_mul_le s' (G.π i) ⊤
    rwa [projection_mul_idempotent, ite_eq_left (h i hi h₀)] at this
theorem sub_univ : G.sub Set.univ = ⊤ := by rw [sub, projection_univ, Sub.mapEnd_one]
theorem sub_empty : G.sub ∅ = ⊥ := bot_unique (G.mapEnd_projection_le fun _ hi => hi.elim)
theorem sub_inter (s s' : Set ι) : G.sub (s ∩ s') = G.sub s ⊓ G.sub s' := by
  refine le_antisymm (le_inf (G.sub_mono fun _ hi _ => hi.1) (G.sub_mono fun _ hi _ => hi.2)) fun x hx => ?_
  rw [mem_sub, ← proj_apply_proj_eq_inter, G.mem_sub.1 hx.2, G.mem_sub.1 hx.1]
theorem sub_le {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.sub {i} ≤ S) : G.sub s ≤ S :=
  G.mapEnd_projection_le fun i hi => G.sub_singleton i ▸ h i hi
theorem mapEnd_sub_le {s : Set ι} {S : M.Sub Unit} {f : M.toPP.defEnd} (h : ∀ i ∈ s, (G.sub {i}).mapEnd f ≤ S) :
    (G.sub s).mapEnd f ≤ S :=
  (Sub.gc_mapEnd f _ _).2 (G.sub_le fun i hi => (Sub.gc_mapEnd f _ _).1 (h i hi))
theorem mapEnd_sub_of_shift {f : M.toPP.defEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.sub s).mapEnd f ≤ G.sub (φ '' s) := by
  refine G.mapEnd_sub_le fun i hi => ?_
  rw [sub_singleton, ← Sub.mapEnd_mul, h i, mul_assoc, ← G.projection_singleton (φ i)]
  exact (G.mapEnd_projection_mul_le _ _ ⊤).trans (G.sub_mono fun _ e _ => ⟨i, hi, e.symm⟩)
theorem graded_ker {f : M.toPP.defEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.Graded (Sub.comapEnd f ⊥) := fun i => by
  rw [← Sub.gc_mapEnd f, ← Sub.mapEnd_mul, h i, Sub.mapEnd_mul]
  exact ((Sub.gc_mapEnd _).monotone_l ((Sub.gc_mapEnd f).l_u_le ⊥)).trans (Sub.gc_mapEnd _).l_bot.le
private theorem Graded.inf_sub_union {G : Grd M ι} {S : M.Sub Unit} (h : G.Graded S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.sub (s ∪ s') = S ⊓ G.sub s ⊔ S ⊓ G.sub s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.sub_mono fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.sub_mono fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.pr u).1 (x k)) ∈ (S ⊓ G.sub u).1 := fun u =>
    ⟨G.mapEnd_projection_le (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.mem_sub.1 hx.2
  rw [G.projection_union hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem Graded.length_inf_sub_union {G : Grd M ι} {S : M.Sub Unit} (h : G.Graded S) {s s' : Set ι}
    (hs : Disjoint s s') : lg (S ⊓ G.sub (s ∪ s')) = lg (S ⊓ G.sub s) + lg (S ⊓ G.sub s') := by
  rw [← length_modular₂, ← h.inf_sub_union hs, ← inf_inf_distrib_left, ← sub_inter, hs.inter_eq, sub_empty, inf_bot_eq,
    length_bot₂, add_zero]
theorem Graded.length_inf_sub_biUnion {G : Grd M ι} {S : M.Sub Unit} (h : G.Graded S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : lg (S ⊓ G.sub (⋃ k ∈ t, s k)) = ∑ k ∈ t, lg (S ⊓ G.sub (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sub_empty, length_bot₂]
  | insert k t hk ih =>
    have disj : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.length_inf_sub_union disj, Finset.sum_insert hk, ih (hs.subset (by simp))]
end Grd

section Tens
variable {ι : Type} [Fintype ι]
theorem exists_tens (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toPP.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := SubquotientOps.exists_isFrame b
  ⟨_, h.coe_map_pow U⟩
def tens (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (exists_tens b U).choose
private theorem coe_tens (b : Submodule K (ι → K)) (U : M.Sub Unit) : (tens b U).1 = SubquotientOps.tensorSpan b U :=
  (exists_tens b U).choose_spec
theorem tens_le {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    tens b U ≤ S ↔ ∀ v ∈ b, U.col v ≤ S := by
  rw [Sub.le_def, coe_tens, Submodule.span_le]
  exact ⟨fun h v hv x hx => h ⟨v, hv, Sub.mem_col.1 hx⟩, fun h x ⟨v, hv, hx⟩ => h v hv (Sub.mem_col.2 hx)⟩
theorem tens_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : tens (b ⊔ b') U = tens b U ⊔ tens b' U := by
  refine le_antisymm (tens_le.2 fun v hv x hx => ?_) (sup_le
    (tens_le.2 fun v hv => tens_le.1 le_rfl v (Submodule.mem_sup_left hv))
    (tens_le.2 fun v hv => tens_le.1 le_rfl v (Submodule.mem_sup_right hv)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨w, hw, rfl⟩ := Sub.mem_col.1 hx
  exact Submodule.mem_sup.2 ⟨_, tens_le.1 le_rfl c hc (Sub.mem_col.2 ⟨w, hw, rfl⟩),
    _, tens_le.1 le_rfl c' hc' (Sub.mem_col.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem tens_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : tens (b ⊓ b') U = tens b U ⊓ tens b' U :=
  Sub.ext fun x => by
    simp only [Sub.coe_inf, Submodule.mem_inf, coe_tens, SubquotientOps.mem_tensorSpan, forall_and]
    exact and_and_left
theorem length_tens_eq_finrank_mul (b : Submodule K (ι → K)) (U : M.Sub Unit) : lg (tens b U) = Module.finrank K b * lg U := by
  obtain ⟨t, s, h⟩ := SubquotientOps.exists_isFrame b
  rw [← h.length_map_pow_of_isFrame U]
  exact congrArg lg (Subtype.ext ((coe_tens b U).trans (h.coe_map_pow U).symm))
end Tens

section Sq
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem exists_sqMat (hBA : B ≤ A) (t : Matrix κ κ M.toPP.defEnd) (hA : A.mapMat t ≤ A) (hB : B.mapMat t ≤ B) :
    ∃ g : (M.toLen.sq A B hBA (rel_ne_top _ _)).toPP.defEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨actEnd t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  SubquotientOps.exists_sqMat hBA t hA hB
def keepAlg (b a : M.Sub Unit) : Subalgebra K M.toPP.defEnd where
  carrier := {f | a.mapEnd f ≤ a ∧ b.mapEnd f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mapEnd_mul f g a).trans_le (((Sub.gc_mapEnd f).monotone_l hg.1).trans hf.1),
    (Sub.mapEnd_mul f g b).trans_le (((Sub.gc_mapEnd f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.mapEnd_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.mapEnd_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem exists_subquotient_endomorphism {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : keepAlg b a →ₐ[K] (M.subquotientSystem b a h).toPP.defEnd,
    (∀ f (S : M.Sub Unit), S ≤ a → (subquotientRestrict h Unit S).mapEnd (ψ f) = subquotientRestrict h Unit (S.mapEnd f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.mapEnd f.1 ≤ b := by
  choose g hg using fun f : keepAlg b a => SubquotientOps.exists_induces h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).unique (SubquotientOps.induces_algebraMap h r) (algebraMap K (keepAlg b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).unique ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).unique ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).mapEnd_subquotientRestrict f.2.1 hS, fun f => (hg f).eq_zero_iff f.2.1⟩
end Sq

end AbcFoundations.WittJets.AutomorphicFormDictionary
