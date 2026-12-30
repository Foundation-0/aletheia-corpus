import PCurvature.Hull.Boxes.Parts.Conj
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open NumberField Module Real
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ κ κ' Λ Λ' : Type} [Fintype κ] [Fintype κ'] [Fintype Λ] [Fintype Λ'] {𝔞 𝔟 : Ideal (𝓞 F)}

theorem finite_quot (h : 𝔞 ≠ ⊥) : Finite (𝓞 F ⧸ 𝔞) := (Ideal.absNorm_ne_zero_iff _).1 (mt Ideal.absNorm_eq_zero_iff.1 h)

theorem ncard_pos (h : 𝔞 ≠ ⊥) (f : Matrix Λ κ (𝓞 F)) (Z) : (0 : ℝ) < ((fun v => Ideal.Quotient.mk 𝔞 ∘ f.mulVec v) '' lattice Z).ncard :=
  have := finite_quot h
  Nat.cast_pos.2 <| (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 0, Z.zero_mem, rfl⟩

theorem length_le_length (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) {f : Matrix Λ κ (𝓞 F)} {f' : Matrix Λ' κ' (𝓞 F)} {Z Z'} (g : (κ → 𝓞 F) →+ κ' → 𝓞 F)
    (hg : ∀ v ∈ lattice Z, g v ∈ lattice Z') (h : ∀ v ∈ lattice Z, (∀ k, f'.mulVec (g v) k ∈ 𝔟) → ∀ k, f.mulVec v k ∈ 𝔞) :
    length 𝔞 f Z ≤ length 𝔟 f' Z' := by
  have := finite_quot h𝔟
  let p v := Ideal.Quotient.mk 𝔞 ∘ f.mulVec v
  refine log_le_log (ncard_pos h𝔞 f Z) (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun y => Ideal.Quotient.mk 𝔟 ∘ f'.mulVec (g (p.invFunOn (lattice Z) y))) (fun y hy => ⟨_, hg _ (p.invFunOn_mem hy), rfl⟩) ?_))
  intro x hx y hy e
  rw [← p.invFunOn_eq hx, ← p.invFunOn_eq hy]
  have := h (p.invFunOn (lattice Z) x - p.invFunOn (lattice Z) y) (Z.sub_mem (p.invFunOn_mem hx) (p.invFunOn_mem hy))
  simp only [map_sub, Matrix.mulVec_sub, Pi.sub_apply, ← Ideal.Quotient.eq] at this
  exact funext (this (congrFun e))

theorem length_mul_le (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (f : Matrix Λ κ (𝓞 F)) (Z) : length (𝔞 * 𝔟) f Z ≤ length 𝔞 f Z + card Λ * log 𝔟.absNorm := by
  have h0 : 𝔞 * 𝔟 ≠ ⊥ := mul_ne_zero h𝔞 h𝔟
  have := finite_quot h0
  let p := (Ideal.Quotient.factor (Ideal.le_of_dvd (dvd_mul_right 𝔞 𝔟))).toAddMonoidHom.compLeft Λ
  have hp : Function.Surjective p := (Ideal.Quotient.factor_surjective (Ideal.le_of_dvd (dvd_mul_right 𝔞 𝔟))).comp_left
  have key (S) : (p ⁻¹' S).ncard = S.ncard * Nat.card p.ker := by
    let e := QuotientAddGroup.quotientKerEquivOfSurjective p hp
    rw [Nat.mul_comm, ← Set.ncard_preimage_of_injective_subset_range e.injective (s := S) (by simp)]
    exact (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet p.ker (e ⁻¹' S))).trans (Nat.card_prod _ _)
  have hk : Nat.card p.ker = 𝔟.absNorm ^ card Λ := by
    have h (𝔞 : Ideal (𝓞 F)) : Nat.card (Λ → 𝓞 F ⧸ 𝔞) = 𝔞.absNorm ^ card Λ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Λ)]; rfl
    have := key .univ
    rw [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ, h, h, map_mul, mul_pow] at this
    exact (mul_left_cancel₀ (pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.1 h𝔞)) this).symm
  rw [length, length, ← log_pow, ← log_mul (ncard_pos h𝔞 f Z).ne' (pow_ne_zero _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 h𝔟)))]
  refine log_le_log (ncard_pos h0 f Z) ?_
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, ← hk, ← key]
  exact Set.ncard_le_ncard (Set.image_subset_iff.2 fun v hv => ⟨v, hv, rfl⟩)

theorem length_anti (h𝔟 : 𝔟 ≠ ⊥) (h : 𝔟 ≤ 𝔞) (f : Matrix Λ κ (𝓞 F)) (Z) : length 𝔞 f Z ≤ length 𝔟 f Z :=
  length_le_length (ne_bot_of_le_ne_bot h𝔟 h) h𝔟 (.id _) (fun _ => id) fun _ _ hv k => h (hv k)

theorem length_conj_le (τ : F ≃ₐ[ℚ] F) {β : 𝓞 F} (hβ : β ≠ 0) (f : Matrix Λ κ (𝓞 F)) {Z Z' : Submodule F (κ → F)} (h : ∀ v ∈ Z, τ ∘ v ∈ Z') :
    length (.span {β}) f Z ≤ length (.span {τ • β}) (f.map (τ • ·)) Z' := by
  let e := MulSemiringAction.toRingEquiv _ (𝓞 F) τ
  refine length_le_length (by simpa) (by simpa [smul_eq_zero_iff_eq]) (e.toAddMonoidHom.compLeft κ) (fun v hv => h _ hv) fun v _ hv k => ?_
  rw [Ideal.mem_span_singleton, ← map_dvd_iff e]
  exact (Ideal.mem_span_singleton.1 (hv k)).trans (e.toRingHom.map_mulVec f v k).symm.dvd

theorem exists_pow_eq_span (h : 𝔞 ≠ ⊥) : ∃ c > 0, ∃ β ≠ 0, 𝔞 ^ c = .span {β} := by
  have := pow_card_eq_one (x := ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h⟩)
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at this
  obtain ⟨β, hβ⟩ := this
  exact ⟨_, Fintype.card_pos, β, fun h0 => pow_ne_zero _ h (hβ.trans (by simp [h0])), hβ⟩

variable [Fintype m] [Fintype σ] [DecidableEq σ] {W M : ℕ}

omit [Fintype Λ] in
theorem onJets_resize {R : Type} [CommRing R] (f : Matrix Λ m R) (x : Jet m σ W R) :
    (onJets f M).mulVec (resize M x) = resize M ((onJets f W).mulVec x) := by
  have {W} (x : Jet m σ W R) (k) : (onJets f W).mulVec x k = ∑ j, f k.1 j * x (j, k.2) := by
    simp [onJets, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  ext k
  by_cases h : ∀ s, (k.2 s : ℕ) < W <;> simp [this, resize_apply, h]

omit [NumberField F] [Fintype m] [DecidableEq σ] in
theorem resize_mem_lattice {Z : Submodule F (Jet m σ W F)} {Y} (h : Z.map (resize M) ≤ Y) (v) (hv : v ∈ lattice Z) : resize M v ∈ lattice Y :=
  h ⟨_, hv, (comp_resize (algebraMap (𝓞 F) F) v).symm⟩

omit [NumberField F] [Fintype m] [DecidableEq σ] in
theorem map_resize_le (hW : W ≤ M) {Z : Submodule F (Jet m σ W F)} {Y} (h : Y ≤ Z.map (resize M)) : Y.map (resize W) ≤ Z := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h hy
  rwa [resize_resize hW]

theorem length_le_pad (h𝔞 : 𝔞 ≠ ⊥) (hW : W ≤ M) (f : Matrix Λ m (𝓞 F)) {Z : Submodule F (Jet m σ W F)} {Y} (h : Z.map (resize M) ≤ Y) :
    length 𝔞 (onJets f W) Z ≤ length 𝔞 (onJets f M) Y := by
  refine length_le_length h𝔞 h𝔞 (resize M).toAddMonoidHom (resize_mem_lattice h) fun v _ hv => ?_
  rw [← resize_resize hW v, onJets_resize]
  exact forall_resize (P := (· ∈ 𝔞)) (zero_mem _) hv

theorem length_pad_le (h𝔞 : 𝔞 ≠ ⊥) (hW : W ≤ M) (f : Matrix Λ m (𝓞 F)) {Z : Submodule F (Jet m σ W F)} {Y} (h : Y ≤ Z.map (resize M)) :
    length 𝔞 (onJets f M) Y ≤ length 𝔞 (onJets f W) Z := by
  refine length_le_length h𝔞 h𝔞 (resize W).toAddMonoidHom (resize_mem_lattice (map_resize_le hW h)) fun v hY hv => ?_
  obtain ⟨z, -, hz : _ = algebraMap (𝓞 F) F ∘ v⟩ := h hY
  have : resize M (resize W v) = v := RingOfIntegers.coe_injective.comp_left (by simp only [comp_resize, ← hz, resize_resize hW])
  rw [← this, onJets_resize]
  exact forall_resize (P := (· ∈ 𝔞)) (zero_mem _) hv

end PCurvatureTheory.Hull.Boxes
