module

public import AbcConjecture.Foundations.JetTheory.Projections

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem finsetBoxSum_empty₃ (u : σ → X) : finsetBoxSum ∅ u = 0 := by simp [finsetBoxSum]
@[simp] theorem finsetBoxSum_singleton₂ (a : σ) (u : σ → X) : finsetBoxSum {a} u = u a := by simp [finsetBoxSum]
theorem finsetBoxSum_congr₃ (h : ∀ i ∈ s, u i = v i) : finsetBoxSum s u = finsetBoxSum s v := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finsetBoxSum (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • finsetBoxSum s u = finsetBoxSum s fun i => c • u i := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact HCone.smul_zero c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, smul_box, ih, List.map_cons, List.foldr_cons]
theorem finsetBoxSum_eq_zero (h : ∀ i ∈ s, u i = 0) : finsetBoxSum s u = 0 := by
  rw [finsetBoxSum_congr₃ (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, HCone.smul_zero], ← smul_finsetBoxSum,
    HCone.zero_smul]

end AbcFoundations.JetTheory

namespace AbcFoundations.HCone.FlatCone
open JetTheory
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : FlatCone 𝒦)
include h

theorem isCone : IsCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finsetBoxSum_mem (hu : ∀ i ∈ s, u i ∈ 𝒦) : finsetBoxSum s u ∈ 𝒦 := h.isCone.finsetBoxSum₂ hu
theorem subcone {𝒦' : Set X} (h' : IsCone 𝒦') (sub : 𝒦' ⊆ 𝒦) : FlatCone 𝒦' :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, ip z x = ip z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, ← e y hy, e x hx, coneInner_comm y x]
  ring
theorem inner_finsetBoxSum {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : ip z (finsetBoxSum s u) = ∑ i ∈ s, ip z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finsetBoxSum_mem hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem finsetBoxSum_box₂ (hu : ∀ i ∈ s, u i ∈ 𝒦) (hv : ∀ i ∈ s, v i ∈ 𝒦) :
    finsetBoxSum s (fun i => u i ⊞₂ v i) = finsetBoxSum s u ⊞₂ finsetBoxSum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (hv i hi)
  refine h.ext (h.finsetBoxSum_mem huv) (h.box _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hv)) fun z hz => ?_
  rw [h.add _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hv) z hz, h.inner_finsetBoxSum hz huv, h.inner_finsetBoxSum hz hu, h.inner_finsetBoxSum hz hv,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hv i hi) z hz
theorem finsetBoxSum_single₂ {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : finsetBoxSum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.finsetBoxSum_mem mem) hu fun z hz => ?_
  rw [h.inner_finsetBoxSum hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, coneInner_zero_right]]
theorem finsetBoxSum_prod {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    finsetBoxSum Finset.univ w = finsetBoxSum Finset.univ fun a => finsetBoxSum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (finsetBoxSum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.finsetBoxSum_mem fun b _ => hw _
  refine h.ext (h.finsetBoxSum_mem fun q _ => hw q) (h.finsetBoxSum_mem fun a _ => inner a) fun z hz => ?_
  rw [h.inner_finsetBoxSum hz fun q _ => hw q, h.inner_finsetBoxSum hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.inner_finsetBoxSum hz fun b _ => hw _).symm
theorem finsetBoxSum_range {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    finsetBoxSum (Finset.range n) w = finsetBoxSum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.finsetBoxSum_mem hr) (h.finsetBoxSum_mem fun i _ => hw i i.2) fun z hz => ?_
  rw [h.inner_finsetBoxSum hz hr, h.inner_finsetBoxSum hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem finsetBoxSum_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : finsetBoxSum Finset.univ u = finsetBoxSum Finset.univ (u ∘ i) := by
  refine h.ext (h.finsetBoxSum_mem fun a _ => hu a) (h.finsetBoxSum_mem fun b _ => hu _) fun z hz => ?_
  rw [h.inner_finsetBoxSum hz fun a _ => hu a, h.inner_finsetBoxSum (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, coneInner_zero_right]) fun _ => rfl).symm
theorem box_box_comm {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have hbd := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ hbd) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ hbd z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem finsetBoxSum_two₂ [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ finsetBoxSum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.assoc (hu a) (hu b) (h.finsetBoxSum_mem fun i _ => hu i),
    ← finsetBoxSum_insert h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← finsetBoxSum_insert h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end AbcFoundations.HCone.FlatCone
