import GaussianModel.Foundations.CodesAndCurves.Rigidity.ImageSlopes
import GaussianModel.Foundations.RiemannRoch.Regular

noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L K : Lin} [World L] [World K] {ι : Type} [Finite ι] {P : Class L} {Φ : L.Sub (ι ⊕ Unit)} {Y Y' : L.Sub ι} {d : ℝ}

theorem map_pack (φ : PartialRankEmbedding P K) (m : P Φ) (y : P Y) : φ (pack Φ Y) = pack (φ Φ) (φ Y) := by
  rw [pack, pack, φ.map_map _ (by in_class), φ.map_inf m (P.comap y), φ.map_comap _ y]

theorem isPacking_map (φ : PartialRankEmbedding P K) (m : P Φ) (p : IsPacking Φ) : IsPacking (φ Φ) := by
  have k {κ : Type} [Finite κ] (f : Mat _ κ) (e : Φ ⊓ ker f = ⊥) : φ Φ ⊓ ker f = ⊥ := by
    simpa [φ.map_inf m (P.comap P.bot), φ.map_comap _ P.bot] using congrArg (φ ·) e
  exact ⟨⟨_, by rw [← φ.map_map _ m, p.packs.map_fst, φ.map_pow (P.packBase m)]⟩, by rw [← φ.map_map _ m, p.target, φ.map_top], k _ p.3, k _ p.4⟩

theorem bundle_of_bundle_pack (p : IsPacking Φ) (b : Bdl Φ) (i : Indep Y Φ) (h : Bdl (pack Φ Y)) : Bdl Y := by
  have k := Bdl.pack (Bdl.packAlong (κ := ι) b) (Bdl.left (κ := ι) (Bdl.unpack b h))
  rwa [p.packs.unpack_pack, show (Y ⊓ (packBase Φ).pow ι).left ι = Y.left ι ⊓ (packBase Φ).pow _ by ext; aesop, (p.along ι).pack_inf_base,
    p.pack_left i] at k

theorem exists_packing (h : P.Ample) (ι : Type) [Finite ι] [Nonempty ι] {κ : Type} [Finite κ] (Y : L.Sub κ) :
    ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ ∧ Indep Y Φ :=
  have ⟨_, c, o⟩ := exists_on Y
  have ⟨Φ, p, m, o'⟩ := h.exists_packing ι c
  ⟨Φ, p, m, _, o, o'⟩

structure Scales (φ : PartialRankEmbedding P K) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  copious : P.IsCopyClosedClass
  map_perm {ι : Type} [Finite ι] (g) {Y : L.Sub ι} : P Y → φ (perm g Y) = perm g (φ Y)
  bdl {ι : Type} [Finite ι] {Y : L.Sub ι} : P Y → Bdl Y → Bdl (φ Y)
  ht_eq {ι : Type} [Finite ι] {Y : L.Sub ι} : P Y → Bdl Y → ht (φ Y) = d * ht Y
  h0_eq {ι : Type} [Finite ι] {Y' Y : L.Sub ι} : P Y' → P Y → IsSubbundlePair Y' Y → ∀ t, h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t

theorem Ratio.scales {Z : Flow} {C : Square L Z} [C.Wide] {φ : PartialRankEmbedding C.Alg K} (R : Ratio φ d) : Scales φ d := by
  suffices k : ∀ {ι : Type} [Finite ι] {Y' Y : L.Sub ι}, C.Alg Y' → C.Alg Y → IsSubbundlePair Y' Y →
      Bdl (φ Y) ∧ ht (φ Y) = d * ht Y ∧ ∀ t, h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t from
    ⟨R.nonneg, C.copious_alg, R.map_perm, fun y b => (k y y ⟨b, b, le_rfl⟩).1, fun y b => (k y y ⟨b, b, le_rfl⟩).2.1, fun y' y h => (k y' y h).2.2⟩
  intro ι _ Y' Y y' y h
  cases isEmpty_or_nonempty ι
  · have e (Y : L.Sub ι) : Y = ⊥ := le_bot_iff.1 fun x _ => Subsingleton.elim x 0
    rw [e Y, e Y']; simp
  obtain ⟨Φ, p, c, i⟩ := exists_packing C.ample ι (Y'.prod Y)
  obtain ⟨i', i⟩ := i.of_prod
  have a := C.const_alg c; have n := C.const_neutral c; have n' := R.neutral c; have q := isPacking_map φ a p
  have j' := R.indep y' a i'; have j := R.indep y a i
  have s : IsSubbundlePair (pack Φ Y') (pack Φ Y) := ⟨Bdl.pack n.1 h.1, Bdl.pack n.1 h.2, pack_mono h.3⟩
  have k := R.isSubbundlePair_image_of_algebraic (C.Alg.pack a y') (C.Alg.pack a y) s; have e := R.ht_eq (C.Alg.pack a y) s.2
  have e' := R.h0_eq (C.Alg.pack a y') (C.Alg.pack a y) s
  simp only [map_pack φ a, y, y'] at k e e'
  replace k : IsSubbundlePair (φ Y') (φ Y) := ⟨bundle_of_bundle_pack q n'.1 j' k.1, bundle_of_bundle_pack q n'.1 j k.2, φ.mono y' y h.3⟩
  have z : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [q.ht_pack n' k.2, p.ht_pack n h.2, mul_div_assoc', div_left_inj' z] at e
  exact ⟨k.2, e, fun t => by have e := e' t; rwa [q.h0_pack n' k, p.h0_pack n h, mul_div_assoc', div_left_inj' z] at e⟩

namespace Scales
variable {φ : PartialRankEmbedding P K} (S : Scales φ d) (y' : P Y') (y : P Y) (h : IsSubbundlePair Y' Y)
include S y' y h

theorem isSubbundlePair_image : IsSubbundlePair (φ Y') (φ Y) := ⟨S.bdl y' h.1, S.bdl y h.2, φ.mono y' y h.3⟩

theorem slopes_eq : slopes (φ Y') (φ Y) = (slopes Y' Y).map (d * ·) := by
  have q := S.isSubbundlePair_image y' y h
  refine GaussianFoundations.slopes_eq q ((integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_slopes h).const_mul d)) fun w => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  obtain rfl | n := eq_or_ne d 0
  · rw [h0_neutral ⟨q.1, by simpa using S.ht_eq y' h.1⟩ ⟨q.2, by simpa using S.ht_eq y h.2⟩ q.3, φ.rk_eq y, φ.rk_eq y', mul_comm]
    simp [slopes_univ h]
  rw [← mul_div_cancel₀ w n, S.h0_eq y' y h, h0_eq_integral h, ← integral_const_mul]
  simp only [mul_max_of_nonneg _ _ S.nonneg, mul_add, mul_zero]

theorem step_eq (steps : P.HasSteps) (p : 0 < d) (a : ℝ) : step (φ Y') (φ Y) (d * a) = φ (step Y' Y a) := by
  have q := S.isSubbundlePair_image y' y h; have s := steps h y' y
  refine le_antisymm (ge_of_tendsto ((φ.tendsto_iff (.of_forall s) (s a)).2 ((tendsto_step h a).mono_left (nhdsWithin_mono a Set.Iio_subset_Iic_self)))
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)) ?_
  · have k := S.isSubbundlePair_image (s b) y (subquotient_step_right h b)
    refine (step_mono q k (φ.mono y' (s b) (le_step h b)) le_rfl _).trans (step_eq_left k ((slopesLe_iff k).2 ?_) (mul_lt_mul_of_pos_left l p)).le
    rw [← mul_neg, S.h0_eq (s b) y (subquotient_step_right h b), (slopesLe_step h b).h0_eq (subquotient_step_right h b) (by simp), mul_zero]
  · refine le_step_of_max q (S.bdl (s a) (bundle_step h a)) (φ.mono y' (s a) (le_step h a)) (φ.mono (s a) y (step_le h a)) ?_
    rw [← mul_neg, S.h0_eq y' y h, h0_step h, S.ht_eq y' h.1, S.ht_eq (s a) (bundle_step h a), φ.rk_eq y', φ.rk_eq (s a)]; linarith

end Scales
end GaussianFoundations.Rigid
