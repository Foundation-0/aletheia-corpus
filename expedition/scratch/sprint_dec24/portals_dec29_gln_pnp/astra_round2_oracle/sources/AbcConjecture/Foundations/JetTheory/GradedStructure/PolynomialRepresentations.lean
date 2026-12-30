module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Steinberg
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergExtension.LocalRings
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergExtension.CoefficientRings

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure PolyRep (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  ρ_lower : ∀ α, (ρ (lowerM α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  ρ_upper : ∀ β, (ρ (upperM β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  ρ_diag : ∀ t : Kˣ, (ρ (diagonalSL2 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def RegAt (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def locAt (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, RegAt s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def HasVal (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ locAt (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem regAt_iff {s : OnePoint K} {r : RatFunc K} : RegAt s r ↔ r ∈ SteinbergExtension.reg s := SteinbergExtension.mem_reg.symm
private theorem tmul_mem_locAt {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ SteinbergExtension.reg s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ locAt s S := Submodule.subset_span ⟨r, x, regAt_iff.2 hr, hx, rfl⟩
private theorem contract_mem {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ locAt s S) : SteinbergExtension.contract (RatFunc K) f w ∈ SteinbergExtension.reg s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [SteinbergExtension.contract_tmul]
    exact SteinbergExtension.smul_mem_reg _ (regAt_iff.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact SteinbergExtension.smul_mem_reg _ ha
theorem HasVal.unique {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : HasVal c w x) (h' : HasVal c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (SteinbergExtension.contract (RatFunc K) f) e
  simp only [map_add, map_smul, SteinbergExtension.contract_tmul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine SteinbergExtension.eq_zero_of_C_eq (c := c) (sub_mem (contract_mem f hu') (contract_mem f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def PolyRep.Stable {n : ℕ} (R : PolyRep K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem smul_baseChange_mem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ SteinbergExtension.reg s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ locAt s S) :
    r • T.baseChange (RatFunc K) w ∈ locAt s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact tmul_mem_locAt (mul_mem hr (regAt_iff.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem series_mem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ SteinbergExtension.reg s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ locAt s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ locAt s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => smul_baseChange_mem (pow_mem hr l) (hT l) hw
private theorem HasVal.zero (c : K) : HasVal c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem HasVal.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : HasVal c w x) (h' : HasVal c w' x') :
    HasVal c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem HasVal.smul_baseChange {c : K} (r : SteinbergExtension.reg (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : HasVal c w x) :
    HasVal c (r.1 • T.baseChange (RatFunc K) w) (SteinbergExtension.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := SteinbergExtension.exists_taylor r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (tmul_mem_locAt hr' trivial) (smul_baseChange_mem r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (SteinbergExtension.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem HasVal.series {c : K} (r : SteinbergExtension.reg (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : HasVal c w x) :
    HasVal c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, SteinbergExtension.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using HasVal.zero c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.smul_baseChange (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem elementary_induction {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (lowerM a)) (hu : ∀ a, p (upperM a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : lowerM (0 : A) = 1 := by simpa using SteinbergExtension.lowerM_add (0 : A) 0
  have h₀' : upperM (0 : A) = 1 := by simpa using SteinbergExtension.upperM_add (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (lowerM (A := A)) ∪ Set.range upperM) := by
    rw [closure_elementary]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := lowerM (-a)) (by rw [← SteinbergExtension.lowerM_add, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := upperM (-a)) (by rw [← SteinbergExtension.upperM_add, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem exists_lift {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, RegAt s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (SteinbergExtension.reg s), SpecialLinearGroup.map (SteinbergExtension.reg s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, regAt_iff.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (SteinbergExtension.reg s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def PolyRep.rep {n : ℕ} (R : PolyRep K W n) : SteinbergExtension.Rep K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (lowerM a), fun a b => by rw [SteinbergExtension.lowerM_add, map_mul], R.ρ_lower⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (upperM a), fun a b => by rw [SteinbergExtension.upperM_add, map_mul], R.ρ_upper⟩
  u_e _ := rfl
  v_e _ := rfl
private theorem PolyRep.exists_ext_field [Infinite K] {n : ℕ} (R : PolyRep K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (lowerM α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (upperM β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (diagonalSL2 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, hv, hd, hc⟩ := R.rep.exists_ext F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have hϱ : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [hϱ, hc, SteinbergExtension.coe_const, hΘ, one_smul]; rfl
  · rw [hϱ, hu, SteinbergExtension.OnePar.coe_unit, SteinbergExtension.OnePar.ser, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hϱ, hv, SteinbergExtension.OnePar.coe_unit, SteinbergExtension.OnePar.ser, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hϱ, hd, R.rep.coe_h₀ _ (fun i => -2 * i - 1) R.π R.ρ_diag, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem PolyRep.exists_ext [Infinite K] {n : ℕ} (R : PolyRep K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (upperM β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (diagonalSL2 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, RegAt s (g i j)) → ∀ S, R.Stable S →
        ∀ w ∈ locAt s S, (ϱ g).1 w ∈ locAt s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, RegAt (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, HasVal c w x → HasVal c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, hv, hd⟩ := R.exists_ext_field (RatFunc K)
  refine ⟨ϱ, hc, hv, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_lift g hg
    clear hg
    induction g using elementary_induction with
    | hl a =>
      intro w hw
      rw [SteinbergExtension.map_lowerM, hu]
      exact series_mem a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [SteinbergExtension.map_upperM, hv]
      exact series_mem a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := exists_lift g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (SteinbergExtension.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using elementary_induction with
    | hl a =>
      intro w x hw
      rw [SteinbergExtension.map_lowerM, SteinbergExtension.map_lowerM, hu, R.ρ_lower]
      exact hw.series a _ _
    | hu a =>
      intro w x hw
      rw [SteinbergExtension.map_upperM, SteinbergExtension.map_upperM, hv, R.ρ_upper]
      exact hw.series a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end AbcFoundations.JetTheory
