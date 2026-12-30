import PCurvature.Hull.Lengths.Smith

noncomputable section
namespace PCurvatureTheory.Hull.Lengths
open NumberField Module Real Matrix IsDedekindDomain
open Fintype (card)
variable {F κ Λ : Type} [Field F] [NumberField F] [Fintype κ] [DecidableEq κ] [Fintype Λ] {Z Z' : Submodule F (κ → F)} {P P' : Matrix κ κ (𝓞 F)}
  (𝔭 : HeightOneSpectrum (𝓞 F)) (n : ℕ)
set_option linter.unusedSectionVars false

variable (Z) in
def ints : Submodule (𝓞 F) (κ → 𝓞 F) := (Z.restrictScalars (𝓞 F)).comap ((Algebra.linearMap _ F).compLeft κ)

variable (P Z) in
structure Projects : Prop where
  mem (v) : P *ᵥ v ∈ ints Z
  fix : ∀ v ∈ ints Z, P *ᵥ v = v

variable (Z) in
theorem exists_projects : ∃ P, Projects Z P := by
  let f := Z.mkQ.restrictScalars (𝓞 F) ∘ₗ (Algebra.linearMap (𝓞 F) F).compLeft κ
  have k v : v ∈ ints Z ↔ f.rangeRestrict v = 0 := (Submodule.Quotient.mk_eq_zero Z).symm.trans (Submodule.coe_eq_zero (x := f.rangeRestrict v))
  have : IsTorsionFree (𝓞 F) ((κ → F) ⧸ Z) := .trans_faithfulSMul _ F _
  have := finitePresentation_of_finite (𝓞 F) (LinearMap.range f)
  have : Projective (𝓞 F) (LinearMap.range f) := Flat.projective_of_finitePresentation
  obtain ⟨s, h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun v => ?_, fun v m => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · rw [k, LinearMap.sub_apply, map_sub, sub_eq_zero]; exact (LinearMap.congr_fun h _).symm
  · simp [(k v).1 m]

variable (F) in
theorem exists_round : ∃ c, ∀ x : F, ∃ y : 𝓞 F, house (x - y) ≤ c := by
  let b := integralBasis F
  refine ⟨∑ j, house (b j), fun x => ⟨∑ j, ⌊b.repr x j⌋ • RingOfIntegers.basis F j, ?_⟩⟩
  refine (le_of_eq (congrArg _ ?_)).trans ((house_sum_le_sum_house _ fun j => (Int.fract (b.repr x j) : ℚ) * b j).trans (Finset.sum_le_sum fun j _ => ?_))
  · conv_lhs => arg 1; rw [← b.sum_repr x]
    simp [Int.fract, sub_mul, b, Rat.smul_def, -Int.self_sub_floor]
  refine (house_mul_le ..).trans (mul_le_of_le_one_left (house_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun φ => ?_))
  rw [canonicalEmbedding.apply_at, map_ratCast, Complex.norm_ratCast]
  exact_mod_cast Int.abs_fract.trans_le (Int.fract_lt_one _).le

variable (Z) in
def Spanned (r : ℝ) : Prop := Z ≤ .span F {v | v ∈ Z ∧ Low r v}

theorem Spanned.exists_near {r c} (h : Spanned Z r) (p : 0 ≤ r) (round : ∀ x : F, ∃ y : 𝓞 F, house (x - y) ≤ c) {v} (m : v ∈ Z) :
    ∃ w ∈ ints Z, ∀ k, house (v k - w k) ≤ card κ * (c * r) := by
  obtain ⟨s, sub, e, li⟩ := exists_linearIndependent F {v | v ∈ Z ∧ Low r v}
  have := li.setFinite.fintype
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F (v := ((↑) : s → κ → F)) (x := v)).1 (by simpa [e] using h m)
  choose y l using round
  have z := (house_nonneg _).trans (l 0)
  refine ⟨∑ j : s, y (x j) • @id (κ → 𝓞 F) fun k => ⟨j.1 k, ((sub j.2).2 k).1⟩, sum_mem fun j _ => Submodule.smul_mem _ _ (sub j.2).1, fun k => ?_⟩
  refine (le_of_eq (congrArg _ ?_)).trans ((house_sum_le_sum_house .univ fun j => (x j - y (x j)) * j.1 k).trans ?_)
  · simp [sub_mul]; rfl
  refine (Finset.sum_le_sum fun j _ => (house_mul_le ..).trans (mul_le_mul (l _) ((sub j.2).2 k).2 (house_nonneg _) z)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  simpa using li.fintype_card_le_finrank

theorem Spanned.exists_small {r c} (h : Spanned Z r) (p : 0 ≤ r) (round : ∀ x : F, ∃ y : 𝓞 F, house (x - y) ≤ c) {q : 𝓞 F} (z : q ≠ 0) {v}
    (m : v ∈ ints Z) : ∃ w ∈ ints Z, ∀ k, q ∣ w k - v k ∧ house (w k : F) ≤ house (q : F) * (card κ * (c * r)) := by
  obtain ⟨w, mem, l⟩ := h.exists_near p round (Z.smul_mem (q : F)⁻¹ m)
  refine ⟨v - q • w, sub_mem m (Submodule.smul_mem _ _ mem), fun k => ⟨by simp, ?_⟩⟩
  refine le_trans (le_of_eq (congrArg _ ?_)) ((house_mul_le ..).trans (mul_le_mul_of_nonneg_left (l k) (house_nonneg _)))
  simp [mul_sub, z]

namespace Projects
variable (h : Projects Z P)
include h

theorem compl_mul : (1 - P) * P = 0 := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, sub_mulVec, h.fix _ (h.mem v)]; simp

theorem length_eq (𝔞) (f : Matrix Λ κ (𝓞 F)) : length 𝔞 f Z = len 𝔞 (f * P) := by
  rw [length, show lattice Z = .range P.mulVec from Set.ext fun v => ⟨fun m => ⟨v, h.fix v m⟩, fun ⟨w, e⟩ => e ▸ h.mem w⟩, ← Set.range_comp, len, count,
    ← (Ideal.Quotient.mk_surjective (I := 𝔞)).comp_left.range_comp]
  congr 4
  ext v u
  exact (congrArg _ (congrFun (mulVec_mulVec ..) u)).trans (RingHom.map_mulVec ..)

theorem le_len : finrank F Z * (n * logNorm 𝔭) ≤ len (𝔭.asIdeal ^ n) P := by
  have pos := logNorm_pos 𝔭
  have : Z ≤ LinearMap.ker ((1 - P).map (algebraMap _ F)).mulVecLin := fun v m => by
    obtain ⟨d, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) v
    choose w e using k
    replace e : algebraMap _ F ∘ w = (d.1 : F) • v := funext e
    rw [← Submodule.smul_mem_iff _ (s := (d.1 : F)) (by simp), ← e] at m ⊢
    exact funext fun u => (RingHom.map_mulVec ..).symm.trans (by simp [sub_mulVec, h.fix w m])
  have l : (((1 - P).map (algebraMap _ F)).rank + finrank F Z : ℝ) ≤ card κ :=
    mod_cast (Nat.add_le_add_left (Submodule.finrank_mono this) _).trans_eq ((LinearMap.finrank_range_add_finrank_ker _).trans (by simp))
  have k := len_add_le 𝔭 n P (1 - P)
  grw [add_sub_cancel, len_le 𝔭 n (1 - P)] at k
  rw [show len (𝔭.asIdeal ^ n) (1 : Matrix κ κ _) = card κ * (n * logNorm 𝔭) by rw [← diagonal_one, len_diagonal]; simp [left, pos]] at k
  nlinarith [show 0 ≤ n * logNorm 𝔭 by positivity]

theorem congruent (h' : Projects Z' P') {k : ℕ} {d : ℝ} (l : k * logNorm 𝔭 < n * logNorm 𝔭)
    (short : len (𝔭.asIdeal ^ n) ((1 - P') * P) ≤ d * (n * logNorm 𝔭 - k * logNorm 𝔭)) : Congruent (𝔭.asIdeal ^ k) d Z Z' := by
  classical
  obtain ⟨r, -, c, f, -, e⟩ := exists_diagonal 𝔭 n ((1 - P') * P)
  obtain ⟨p, q, f⟩ := f.lift
  let s : Finset (Fin r) := {j | c j ∉ 𝔭.asIdeal ^ k}
  have few : s.card ≤ d := by
    refine le_of_mul_le_mul_right (le_trans ?_ short) (sub_pos.2 l)
    rw [e, ← nsmul_eq_mul]
    exact (s.card_nsmul_le_sum _ _ fun j m => le_left 𝔭 k (Finset.mem_filter.1 m).2 _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => left_nonneg ..)
  let g := ((q.map (algebraMap _ F)).submatrix ((↑) : s → _) id).mulVecLin ∘ₗ Z.subtype
  refine ⟨(LinearMap.ker g).map Z.subtype, Submodule.map_subtype_le .., ?_, fun v ⟨w, m, eq⟩ => ⟨P' *ᵥ v, h'.mem v, fun u => ?_⟩⟩
  · grw [← few, Submodule.finrank_map_subtype_eq, ← g.finrank_range_add_finrank_ker, (LinearMap.range g).finrank_le]
    simp [add_comm]
  have mem : v ∈ ints Z := by have := w.2; rwa [show w.1 = _ from eq] at this
  have : (((1 - P') * P - p * diagonal c * q) *ᵥ v + p *ᵥ diagonal c *ᵥ q *ᵥ v : κ → 𝓞 F) u ∈ 𝔭.asIdeal ^ k := by
    refine add_mem (sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (f u j))) 
      (Ideal.sum_mem _ (t := .univ) fun j _ => Ideal.mul_mem_left _ (p u j) (?_ : (diagonal c *ᵥ q *ᵥ v) j ∈ _))
    · exact_mod_cast le_of_mul_le_mul_right l.le (logNorm_pos 𝔭)
    rw [mulVec_diagonal]
    by_cases b : c j ∈ 𝔭.asIdeal ^ k
    · exact Ideal.mul_mem_right _ _ b
    suffices algebraMap _ F ((q *ᵥ v) j) = 0 by simp_all
    rw [RingHom.map_mulVec, ← show w.1 = algebraMap _ F ∘ v from eq]
    exact congrFun m ⟨j, by simpa [s]⟩
  simpa [sub_mulVec, ← mulVec_mulVec, h.fix v mem] using this

end Projects
end PCurvatureTheory.Hull.Lengths
