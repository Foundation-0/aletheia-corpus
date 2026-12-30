module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradedAlongFiltration
public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthEndomorphisms
import AbcConjecture.Foundations.HadamardValuedLattices.Levels
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Rigidity
open HCone FiniteLengthSystem PP PP.Sub
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def IsGradingIdempotent (a b : M.F) (e : M.toPP.defEnd) : Prop := e * e = e ∧ ∀ U, Fil.KeepsSub a b U → U.mapEnd e ≤ U

def IsCut (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsGradingIdempotent a b e → S.mapEnd e ≤ S

theorem isCut_bot : IsCut a b (⊥ : M.Sub ι) := fun e _ => (mapEnd_bot e).le

theorem IsCut.sup {S T : M.Sub ι} (hS : IsCut a b S) (hT : IsCut a b T) : IsCut a b (S ⊔ T) := fun e he =>
  (mapEnd_sup e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem isCut_col (v : ι → K) {U : M.Sub Unit} (hU : Fil.KeepsSub a b U) : IsCut a b (U.col v) := fun e he =>
  (mapEnd_map e _ U).trans_le (map_mono _ (he.2 U hU))

theorem exists_isGradingIdempotent (h : Fil.Opp a b) (t : ℝ) : ∃ e, IsGradingIdempotent a b e ∧ mapEnd e ⊤ = a.step t := by
  have comm : Fil.Comm (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.keeps_left, h.keeps_right⟩⟩
  obtain ⟨C, cell, keeps⟩ := comm.exists_cells
  obtain ⟨e, -, inter, -, image, stable⟩ := exists_cellIdem C
  have meas : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (stable U).1 (keeps U fun _ => hU) _ meas⟩, (image _ meas).trans (cell () t).1⟩
  rw [← inter _ _ meas meas, Set.inter_self]

theorem subquotientRestrict_inf_of_idem {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toPP.defEnd} (he : e * e = e)
    (image : mapEnd e ⊤ = c') {S T : M.Sub ι} (hS : S.mapEnd e ≤ S) (hT : T.mapEnd e ≤ T) :
    subquotientRestrict h ι S ⊓ subquotientRestrict h ι T = subquotientRestrict h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [mem_pow, ← image, mem_mapEnd_top_of_idem he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have widen : subquotientRestrict h ι T ≤ subquotientRestrict h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (subquotientRestrict_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ widen).trans ?_) ((subquotientRestrict h ι).mono.map_inf_le S T)
  rw [← subquotientRestrict_inf h le_sup_right, subquotientRestrict_le_iff]
  rintro x ⟨⟨hxS, hxT⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 hxT
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have same : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (mapEnd_le_iff_mem.1 hS _ hxS), ?_⟩,
    sub_mem hxc (pow_mono h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [same]
  exact sub_mem ht (mapEnd_le_iff_mem.1 hT _ ht)

theorem length_grMap_inf₂ (h : Fil.Opp a b) (C : M.FChain) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : IsCut a b S) (hT : IsCut a b T) : lg (C.grMap ι S ⊓ C.grMap ι T) = lg (S ⊓ T) := by
  have constantOfNorm : ∀ j, ∃ e, IsGradingIdempotent a b e ∧ mapEnd e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (mapEnd_one U).le⟩, mapEnd_one ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (mapEnd_zero U).trans_le bot_le⟩, mapEnd_zero ⊤⟩
    · exact exists_isGradingIdempotent h t
  rw [← C.degen.lengthGr ι (S ⊓ T), ← inf_idem (C.degen.gr ι (S ⊓ T))]
  refine (C.length_grMap_inf S T).trans (Eq.trans ?_ (C.length_grMap_inf _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := constantOfNorm j.succ
  rw [inf_idem, subquotientRestrict_inf_of_idem _ he.1 image (hS e he) (hT e he)]

theorem exists_grAlong_sup (a : M.F) : ∃ (N : FiniteLengthSystem.{0} K) (d : Degen M N) (a' : N.F), IsGrAlong d a a' ∧
    ∀ b, Fil.Opp a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), IsCut a b S → IsCut a b T →
      d.gr ι (S ⊔ T) = d.gr ι S ⊔ d.gr ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, gr, -⟩ := exists_grAlong_ultra M a (Act.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', gr, fun b h ι _ S T hS hT => ?_⟩
  set d := U.degen fun i => (C i).degen
  have meet : lg (d.gr ι S ⊓ d.gr ι T) = lg (S ⊓ T) := by
    rw [U.degen_gr, U.degen_gr, ← U.cls_inf, U.length_cls]
    exact (congrArg _ (funext fun i => length_grMap_inf₂ h (C i) (hC i) hS hT)).trans (ultralimit_const _)
  refine (ValLat.eq_of_le_of_val_le ((d.gr ι).mono.le_map_sup S T) ?_).symm
  have := length_modular₂ (d.gr ι S) (d.gr ι T)
  rw [val_eq_length, val_eq_length, d.lengthGr]
  rw [meet, d.lengthGr, d.lengthGr] at this
  linarith [length_modular₂ S T]

theorem length_column {v : ι → K} (hv : v ≠ 0) (U : M.Sub Unit) : lg (M := M) (U.col v) = lg U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
  refine length_map_of_ker (ker_eq_bot (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem gr_col (d : Degen M N) (v : ι → K) (U : M.Sub Unit) : d.gr ι (U.col v) = (d.gr Unit U).col v := by
  refine (ValLat.eq_of_le_of_val_le (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | hv
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, map_zero_matrix, map_zero_matrix, d.gr_bot]
  · exact ((d.lengthGr ι _).trans ((length_column hv U).trans ((d.lengthGr Unit U).symm.trans (length_column hv _).symm))).le

section Sum
variable {d : Degen M N} (sup : ∀ S T : M.Sub ι, IsCut a b S → IsCut a b T → d.gr ι (S ⊔ T) = d.gr ι S ⊔ d.gr ι T)
include sup

theorem gr_iSup_col {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, Fil.KeepsSub a b (U i)) :
    IsCut a b (⨆ i, (U i).col (v i) : M.Sub ι) ∧
      d.gr ι (⨆ i, (U i).col (v i)) = ⨆ i, ((d.gr Unit (U i)).col (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨isCut_bot, d.gr_bot⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(isCut_col _ (hU i)).sup ih.1, by rw [sup _ _ (isCut_col _ (hU i)) ih.1, ih.2, gr_col]⟩
end Sum

section Gr
variable {d : Degen M N} {a' : N.F} (gr : IsGrAlong d a a') (h : Fil.Opp a b)
include gr h

theorem fil_opp_eq : d.fil b = a' := by
  have opp : Fil.Opp (d.fil a) (d.fil b) :=
    d.fil_opp h (Fil.dist_mapVal_of_inner _ _ _ ((coneInner_comm _ _).trans ((gr.ip_eq b).trans (coneInner_comm _ _))))
  exact gr.opp.cancel (gr.keeps b) gr.opp.keeps_right (Eq.trans opp.symm (Eq.symm gr.opp.symm))

theorem fil_box_opp {y : M.F} (hy : Fil.Keeps a b y) : d.fil (y ⊞₂ b) = d.fil y ⊞₂ a' := by
  rw [d.fil_box, fil_opp_eq gr h]
  rw [fil_opp_eq gr h, gr.opp.inner_eq_neg_inner (gr.keeps y), gr.ip_eq, h.inner_eq_neg_inner hy]
end Gr

theorem two_gradings {a b b' : M.F} (h : Fil.Opp a b) (h' : Fil.Opp a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Fil.Keeps a b (x i) ∧ Fil.Keeps a b' (x i))
    (hy : ∀ k, Fil.Keeps a b (y k) ∧ Fil.Keeps a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    lg (M := M) ((⨆ i, col (v i) ((x i).step (α i))) ⊔ (⨆ k, col (v' k) ((y k ⊞₂ b).step (β k)))) =
    lg (M := M) ((⨆ i, col (v i) ((x i).step (α i))) ⊔ (⨆ k, col (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', gr, sup⟩ := exists_grAlong_sup a
  have read : ∀ c, Fil.Opp a c → (∀ i, Fil.Keeps a c (x i)) → (∀ k, Fil.Keeps a c (y k)) →
      lg (M := M) ((⨆ i, col (v i) ((x i).step (α i))) ⊔ (⨆ k, col (v' k) ((y k ⊞₂ c).step (β k)))) =
      lg (M := N) ((⨆ i, col (v i) ((d.fil (x i)).step (α i))) ⊔
        (⨆ k, col (v' k) ((d.fil (y k) ⊞₂ a').step (β k)))) := fun c hc kx ky => by
    obtain ⟨cut₁, e₁⟩ := gr_iSup_col (sup c hc ρ) v fun i => kx i (α i)
    obtain ⟨cut₂, e₂⟩ := gr_iSup_col (sup c hc ρ) v' fun k => hc.keeps_box (ky k) hc.keeps_right (β k)
    rw [← d.lengthGr, sup c hc ρ _ _ cut₁ cut₂, e₁, e₂]
    simp only [← d.fil_step, fil_box_opp gr hc (ky _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end AbcFoundations.JetTheory.Rigidity
