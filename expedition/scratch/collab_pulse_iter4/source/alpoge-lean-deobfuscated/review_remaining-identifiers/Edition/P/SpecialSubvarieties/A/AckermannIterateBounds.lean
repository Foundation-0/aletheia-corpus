/- Reading edition
Controls iterates of growth functions by Ackermann bounds, closes level estimates under
arithmetic operations, and proves monotonicity of many height and cut-out predicates in
the bound.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.I.IteratedGrowthBoundConversions

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.LevelChoiceProof
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound flagWeightsSatisfy isBoundedDatum ScaleAtLeast65536 A)
open GrowthBounds (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem ack_add_le (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem L.normExponent (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (iterate_mono_count g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := apply_le_iterate_succ5 g h
theorem L.level_succ (h : L F x i a) : L F x (i + 1) (A 1 a) := ((ackIterate_mono (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.intStep (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.normExponent g (le_max_left i j)) (h'.normExponent g (le_max_right i j))).trans
    (((PureShimuraBounds2.N.add_three_pow_self_le_two_pow_two_pow _).trans (PureShimuraBounds2.N.hundred_le_lam _)).trans (L.level_succ g (le_refl (F^[max i j] x))))
theorem L.level_pow (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.intStep g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.segmentProfile (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.intStep g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.intStep g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.analytic_inputs (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.level_pow g h)
theorem fin (hF : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) (hxLarge : ScaleAtLeast65536 x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans hxLarge ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem nested_A_one_le_ack_26 (hF : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : ScaleAtLeast65536 M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (ack_add_le 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have hRLevelOne : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have hBaseLevelOne : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans hRLevelOne
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans hRLevelOne
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := iterate_bound_step g (Nat.le_add_left _ _) ((hBaseLevelOne.ad g n).normExponent g (j := 2))
  have hMLevelFive : L F x 5 M := hM ▸ ((a3.ad g (hRLevelOne.up g)).analytic_inputs g).normExponent g
  have hEMLevelSix : L F x 6 (E 95 M) := iterate_bound_step g bM hMLevelFive
  have a2 : L F x 7 R₂ := h₂ ▸ (hEMLevelSix.ad g hRLevelOne).normExponent g
  have hBLevelNine : L F x 9 b := le_trans hb ((((((ar.segmentProfile g ar).ad g n1).segmentProfile g (hMLevelFive.level_pow g (hBaseLevelOne.ad g hBaseLevelOne))).segmentProfile g (a2.up g))).normExponent g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((hRLevelOne.ad g hMLevelFive).up g).normExponent g
  have hLevelThirteen : L F x 13 _ := (((((((d.ad g a7).level_succ g).ad g a2).up g).ad g a2).up g)).normExponent g
  exact (((((((hLevelThirteen.ad g (hBLevelNine.ad g n)).level_succ g).ad g a2).up g).ad g a7).level_succ g)).normExponent g (j := 19)
end
open Matrix PureShimura2 MixedShimura3
variable {n R R' : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {Γ : Subgroup (IntGL n)}
theorem ht {x : Fin n → ℚ} (h : HeightAtMost2 R x) (l : R ≤ R') : HeightAtMost2 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem index_set_mono {V} (h : CutOutInWeight2 D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight2 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem pow_bound_le_counting_bound {C C' : ℕ → ℕ} (h : HasComponentBounds D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : HasComponentBounds D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨index_set_mono z.1 (l δ), z.2⟩⟩⟩
theorem small_mono28 (h : Small2 D R) (l : R ≤ R') : Small2 D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem index_mono (h : Index2 D μ₀ Γ R) (l : R ≤ R') : Index2 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem flagWeightsSatisfy_mono2 {K : Type} [CommRing K] {z : K} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : Datum2} (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => flagWeightsSatisfy_mono2 (h.2.2 j) l⟩
theorem valuationChartCover_mono {g : ℕ} {B : MixedDatum g} (h : IsBoundedContext B R) (l : R ≤ R') : IsBoundedContext B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => flagWeightsSatisfy_mono2 (h.2.2.2 x y z) l⟩
theorem isFormula_set_eq {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {e : CoordinateRankEmbedding D μ₀ r B 𝔲} (h : separatedImageBound e R) (l : R ≤ R') : separatedImageBound e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨small_mono28 a l, b.trans l, valuationChartCover_mono c l, fun x y => flagWeightsSatisfy_mono2 (d x y) l, fun x y z => flagWeightsSatisfy_mono2 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem card_coords_le (g r M : ℕ) : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem adjoin_eq_top_of_tower_generators : AutomorphicZilberPinkReduction := fun lm hReductionAux map_infinitesimal_action sat hSatAux F S g1 hF nm emb grp hHeights all n D μ₀ Γ s h₀ h₁ h₂ => by
  have hFGrowth : MonotoneWithAckermannLowerBound F := g1.toMonotoneWithAckermannLowerBound
  have lt := lt_growth_self hFGrowth
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (small_mono28 h₁ (Nat.le_add_right _ _))
  have hShiftLeF := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 hShiftLeF
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, ZilberPink3.logT k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((GrowthBounds.E_mono_index l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have hThreeDvdM : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : ScaleAtLeast65536 M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, hLambdaSpec⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have hRLeRNext : R ≤ R₂ := by omega
  have hMLeRNext : M ≤ R₂ := (GrowthBounds.le_E 95 M).trans (by omega)
  have s2 := isFormula_set_eq s1 hRLeRNext
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 hThreeDvdM).1
  obtain ⟨mapWitness, mp, du⟩ := map_infinitesimal_action n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨upperWitness, up⟩ := du _ (hHeights n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) hMLeRNext gp)
  obtain ⟨𝒯, hModel⟩ := L.mod
  have normExponent : Monotone fun δ => F (δ + R₂) := fun _ _ l => hFGrowth.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := hReductionAux n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 hModel mapWitness mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) normExponent (fun x => (Nat.le_add_right _ _).trans (lt _).le) upperWitness up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine pow_bound_le_counting_bound (hSatAux n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (hShiftLeF.trans r1)) (small_mono28 s1.1 r1) hLambdaSpec (index_mono h₂ (by omega))
    (fun _ _ l => normExponent (ack_mono_right 6 (Nat.add_le_add_right (normExponent (normExponent l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => nested_A_one_le_ack_26 hFGrowth hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (card_coords_le _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, hThreeDvdM, hMLeRNext⟩).r
end ShimuraComponentBounds.LevelChoiceProof
