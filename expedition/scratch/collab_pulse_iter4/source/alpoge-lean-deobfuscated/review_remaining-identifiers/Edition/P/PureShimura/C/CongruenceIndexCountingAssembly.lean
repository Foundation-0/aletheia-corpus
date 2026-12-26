/- Reading edition
Counts cosets and orbits via relative indices and covers by p-adic congruence subgroups,
then combines quotient, projector, unipotent and torus inputs into the final index
inequality.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.R.RelativeIndexRatioUnderConjugation
import P.PureShimura.P.PadicCongruenceCoverCount
import P.PureShimura.N.NilpotentExponentialUnipotents
import P.PureShimura.L.LagrangeWeightProjectorBounds
import P.PureShimura.S.Sl2TripleExponentialTorusAction

set_option autoImplicit false

namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)

section LocalCoordinates
variable {Γ : Type} [Group Γ]

theorem relIndex_le_card_of_cover (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem finite_ncard_le_of_cover {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def orbitUnder {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem ncard_orbit_eq_relIndex {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (orbitUnder Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = orbitUnder Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, orbitUnder, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem exists_separated_subset {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have hkNotMem : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkNotMem
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ idx10 ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_card_partition_eq {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ hImageEq
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h hImageEq
    · exact h

end LocalCoordinates

section TracePairing
open Matrix

theorem inv_prime_pow_le_norm_three {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeL8)).trans h2

theorem beta_pos_of_three {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : withinBounds L (padicVal l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have hDetCast2 : (killingMatrix2 L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(killingMatrix2 L ℚ_[3]).det‖ ≤ 1 := by
      rw [hDetCast2]
      exact Padic.norm_int_le_one _
    have hThreeDvdFactorial : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 hThreeDvdFactorial
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have hFactorialDetValLe : (padicVal 3).ν (((2 * c).factorial : ℚ_[3]) * (killingMatrix2 L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (killingMatrix2 L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have hNuGeOne : (1 : ℝ) ≤ (padicVal 3).ν (((2 * c).factorial : ℚ_[3]) * (killingMatrix2 L ℚ_[3]).det) := by
        simpa using h1
      exact hNuGeOne.trans hFactorialDetValLe
    norm_num at this
  · exact h0

theorem matBound_mono3 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : RationalPeriodMap v r A) (hr : r ≤ r') : RationalPeriodMap v r' A := fun i j => (h i j).trans hr

theorem vecBound_mono3 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : Vec2 n K}
    (h : logT v r x) (hr : r ≤ r') : logT v r' x := fun i => (h i).trans hr

theorem vecBound_neg2 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : Vec2 n K}
    (h : logT v r x) : logT v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem vecBound_sub4 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : Vec2 n K}
    (h : logT v r x) (h' : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (vecBound_neg2 h')

theorem matBound_sub2 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : RationalPeriodMap v r A) (h' : RationalPeriodMap v r B) : RationalPeriodMap v r (A - B) := fun i => vecBound_sub4 (h i) (h' i)

theorem vecBound_zero2 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : logT v r (0 : Vec2 n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem congruence_mono2 {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    congruenceSubgroup3 L (padicVal l) r ≤ congruenceSubgroup3 L (padicVal l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨b1, hInvBound8⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matBound_mono3 a2 h⟩, ⟨b1, matBound_mono3 hInvBound8 h⟩⟩⟩

theorem flagApprox_mono {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] (h' : Vec2 n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    filtrationApproxSubgroup L (padicVal l) h' r ≤ filtrationApproxSubgroup L (padicVal l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨b1, hInvBound8⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨b1, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, hYMem20, y2, hYBound31⟩ := a2 i x m s p q
    exact ⟨y, hYMem20, y2, vecBound_mono3 hYBound31 (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, hYMem20, y2, hYBound31⟩ := hInvBound8 i x m s p q
    exact ⟨y, hYMem20, y2, vecBound_mono3 hYBound31 (mul_le_mul_of_nonneg_right h p)⟩

theorem lower_invariant_of_commute {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] {g : SquareMatrix n K} {h : Vec2 n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem lower_invariant_of_fix {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] {g : SquareMatrix n K} (hg : harm L g) {h : Vec2 n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact lower_invariant_of_commute L hc i

theorem mem_flagApprox_of_fix {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] (h : Vec2 n ℚ_[l]) (r : ℝ)
    (g : padicGL n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ vecStabilizer h) (one_le_I_two : RationalPeriodMap (padicVal l) 1 g.1) (alpha_add_three_le_two_pow_I_two : RationalPeriodMap (padicVal l) 1 (g⁻¹).1) :
    g ∈ filtrationApproxSubgroup L (padicVal l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨one_le_I_two, fun i x m s p q => ?_⟩, ⟨alpha_add_three_le_two_pow_I_two, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, lower_invariant_of_fix L h1 f1 i x m, ?_, ?_⟩
    · simpa using one_le_I_two.mul_vec_eq_of_cm_fixed_torsion q zero_le_one p
    · rw [sub_self]; exact vecBound_zero2 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, lower_invariant_of_fix L h2 f2 i x m, ?_, ?_⟩
    · simpa using alpha_add_three_le_two_pow_I_two.mul_vec_eq_of_cm_fixed_torsion q zero_le_one p
    · rw [sub_self]; exact vecBound_zero2 (by positivity)

theorem centralizer_anti {n : ℕ} {K : Type} [Field K] {S T : Set (SquareMatrix n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ genericFiberMap S) : g ∈ genericFiberMap T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem centralizer_pair {n : ℕ} {K : Type} [Field K] {p q : SquareMatrix n K} {g : GL (Fin n) K}
    (hp : g ∈ genericFiberMap {p}) (hq : g ∈ genericFiberMap {q}) : g ∈ genericFiberMap {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem level_three_props {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] {g : padicGL n l} (hg : g ∈ ProductExpansionNormBounds L l) :
    g ∈ G L ℚ_[l] ∧ RationalPeriodMap (padicVal l) 1 g.1 ∧ RationalPeriodMap (padicVal l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨b1, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, b1⟩

theorem congruence_le_G {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : padicGL n l} (hg : g ∈ congruenceSubgroup3 L (padicVal l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}

theorem P_le_Kprime (d : SameWeightHeightLe L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := beta_pos_of_three L d.ok.1
  have hLPos12 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, hMemRight⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨congruence_mono2 L ?_ hKr, flagApprox_mono L _ ?_ hMemRight⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_prime_pow_le_norm_three _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeL8 (by omega))

theorem congruence_le_Kprime (d : SameWeightHeightLe L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have hLPos12 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have hInvPowAbsLe : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeL8 hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨congruence_mono2 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_prime_pow_le_norm_three _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨b1, hInvBound8⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x hxMem9 s p q => ⟨x, hxMem9, q, ?_⟩⟩, ⟨b1, fun i x hxMem9 s p q => ⟨x, hxMem9, q, ?_⟩⟩⟩
    · have := a2.mul_vec_eq_of_cm_fixed_torsion q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact vecBound_mono3 this (mul_le_mul_of_nonneg_right hInvPowAbsLe p)
    · have := hInvBound8.mul_vec_eq_of_cm_fixed_torsion q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact vecBound_mono3 this (mul_le_mul_of_nonneg_right hInvPowAbsLe p)

theorem mem_P_of_props (d : SameWeightHeightLe L l c a β B δ w t) (hB : B) (C : ℕ) (k : padicGL n l) (hKMem6 : k ∈ ProductExpansionNormBounds L l)
    (hKMemFiber : k ∈ genericFiberMap {δ.1, w.1}) (hWidthMem : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨hValMem4, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L hKMem6
  have hd : k ∈ genericFiberMap {δ.1} := centralizer_anti (by simp) hKMemFiber
  have hw : k ∈ genericFiberMap {w.1} := centralizer_anti (by simp) hKMemFiber
  obtain ⟨_, hMemInf, hSubgroupSpec⟩ := d.ww.2.2 k hValMem4
  obtain ⟨hMemInfLeft, hMemInfRight⟩ := Subgroup.mem_inf.1 (hMemInf hd)
  have he : k ∈ genericFiberMap {d.e} := hSubgroupSpec hB (Subgroup.mem_inf.2 ⟨hw, hMemInfLeft⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨hWidthMem, centralizer_pair he hw⟩, ?_⟩, mem_flagApprox_of_fix L _ _ k hValMem4 hMemInfLeft one_le_I_two alpha_add_three_le_two_pow_I_two⟩, mem_flagApprox_of_fix L _ _ k hValMem4 hMemInfRight one_le_I_two alpha_add_three_le_two_pow_I_two⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end TracePairing

section LatticeEstimates2
open Matrix

theorem matrix_eq_of_mulVec_eq5 {n : ℕ} {K : Type} [Field K] {A B : SquareMatrix n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem ad_sub4 {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (x y : Vec2 n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_zero4 {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] : ad L K (0 : Vec2 n K) = 0 := by
  simp [ad]

theorem ad_center_mulVec2 {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) (y : Vec2 n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply matrix_eq_of_mulVec_eq5
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := PureShimura2.L.ad_mul_vec_antisymm (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [PureShimura2.L.ad_mul_vec_antisymm (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem weight_zero_disjoint_lower {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] (h : Vec2 n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem G_commute_center {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}

theorem e1_ad_relations (d : SameWeightHeightLe L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, hCutCondition, _, ex, hCutSpec⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact ad_center_mulVec2 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← ad_center_mulVec2 L ce, hCutSpec, ad_zero4]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, hCutCondition, sub_self, mul_zero]
  · rw [← ce, c2]

theorem t_fixes_complement_e1 (d : SameWeightHeightLe L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply matrix_eq_of_mulVec_eq5
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : SquareMatrix n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (e1_ad_relations d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem flagApprox_transfer (d : SameWeightHeightLe L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : SquareMatrix n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : RationalPeriodMap (padicVal l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → logT (padicVal l) s x →
      ∃ y ∈ lo L d.h' i, logT (padicVal l) s y ∧ logT (padicVal l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → logT (padicVal l) s x →
      ∃ y ∈ lo L d.h' i, logT (padicVal l) s y ∧ logT (padicVal l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have hLPos12 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, hProjectionAux, ce⟩ := e1_ad_relations d
  have hComplementBound : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β) (1 - d.e₁) := matBound_sub2 (matBound_mono3 entryBound_one (one_le_pow₀ hOneLeL8)) d.rowSchedule.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := lower_invariant_of_commute L c1 i x hx
  have hProjectedBound : logT (padicVal l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := hComplementBound.mul_vec_eq_of_cm_fixed_torsion hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, hApproxBound11⟩ := hq i _ hx₁ _ (by positivity) hProjectedBound
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hOneLeL8 (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have hImageMemZeroWeight : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, hProjectionAux, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (hImageMemZeroWeight _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := lower_invariant_of_commute L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (weight_zero_disjoint_lower L d.h' (by omega : i < 0))) _ (hImageMemZeroWeight x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine vecBound_sub4 (by simpa using hp1.mul_vec_eq_of_cm_fixed_torsion hxs zero_le_one hs) (vecBound_mono3 hApproxBound11 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeL8))
  · rw [sub_sub_cancel]
    refine vecBound_mono3 hApproxBound11 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem conj_mem_Kprime (d : SameWeightHeightLe L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : padicGL n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ ProductExpansionNormBounds L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨hConjMemG, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L h3
  have hTMemG : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, hqMemRight⟩ := Subgroup.mem_inf.1 hq
  have hqMemG : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨hMemInter2, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 hMemInter2
    exact congruence_le_G L h4
  obtain ⟨⟨_, hUnitCondition⟩, ⟨_, hInvUnitCondition⟩⟩ := (Submonoid.mem_units_iff _ _).1 hqMemRight
  obtain ⟨hCutAux2, hCutBound2⟩ := t_fixes_complement_e1 d hB
  obtain ⟨hLatticeEstimate2, hLatticeBound⟩ := G_commute_center L hqMemG d.cut.1
  obtain ⟨hLatticeEstimatePrime, jacobian_valuation_bound_of_prime⟩ := G_commute_center L hConjMemG d.cut.1
  have hCommComplement : ∀ M : SquareMatrix n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨one_le_I_two, ?_⟩, ⟨alpha_add_three_le_two_pow_I_two, ?_⟩⟩⟩
  · refine flagApprox_transfer d C hC q.1 _ hLatticeEstimatePrime ?_ one_le_I_two hUnitCondition
    rw [Units.val_mul, Units.val_mul, mul_assoc, hCutAux2, mul_assoc, hCommComplement _ hLatticeEstimate2, ← mul_assoc, hCutBound2]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at alpha_add_three_le_two_pow_I_two jacobian_valuation_bound_of_prime ⊢
    refine flagApprox_transfer d C hC (q⁻¹).1 _ jacobian_valuation_bound_of_prime ?_ alpha_add_three_le_two_pow_I_two hInvUnitCondition
    rw [Units.val_mul, Units.val_mul, mul_assoc, hCutAux2, mul_assoc, hCommComplement _ hLatticeBound, ← mul_assoc, hCutBound2]

end LatticeEstimates2

section GoodReduction4
open Matrix

theorem matBound_of_eigen_decomp {n : ℕ} (L : LieLattice2 n) {l : ℕ} [Fact l.Prime] (x : Vec2 n ℚ_[l]) (hx : residualTerm2 L 2 x)
    (M : SquareMatrix n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → SquareMatrix n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, RationalPeriodMap (padicVal l) B₀ (π i))
    (hRNonneg6 : 0 ≤ R) (hB0 : 0 ≤ B₀) : RationalPeriodMap (padicVal l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : SquareMatrix n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have hMEqT : M = T := matrix_eq_of_mulVec_eq5 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [hMEqT]
  intro p q
  show (padicVal l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine nu_sum_le _ (mul_nonneg hRNonneg6 hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) hRNonneg6

theorem inv_mulVec_eigen {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : Vec2 n K} {lam : K} (hLamNeZero2 : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ hLamNeZero2, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem torus_bound_of_projectors (hGoodReduction : GoodReductionBound2) (c : ℕ) : ∃ expConst : ℕ, ∀ (n : ℕ) (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : padicGL n l) (d : SameWeightHeightLe L l c a β B δ w t), B → Control (padicVal l) ((l : ℝ) ^ (2 * a + expConst * β)) t := by
  obtain ⟨expConst, hG⟩ := hGoodReduction c
  refine ⟨expConst, fun n L l _ a β B δ w t d hB => ?_⟩
  have hLPos12 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hTwoLeC : 2 ≤ c := by have := d.ok.1.1; omega
  have hGSpec := hG n L ℚ_[l] (padicVal l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : residualTerm2 L 2 d.x := d.ty.1.isBounded_iff2.2.1
  have hxc : residualTerm2 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : logT (padicVal l) ((l : ℝ) ^ β) d.x := d.rowSchedule.1 d.x (by simp)
  choose π _ hGoodRed hπ using fun i : ℤ => hGSpec d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ expConst := by positivity
  have hRNonneg6 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + expConst * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ expConst := by
    rw [← pow_mul, ← pow_add, mul_comm β expConst]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matBound_of_eigen_decomp L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ hGoodRed hRNonneg6 hB0,
    matBound_of_eigen_decomp L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ hGoodRed hRNonneg6 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hOneLeL8 (by push_cast; nlinarith)
  · intro i y hy
    exact inv_mulVec_eigen (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hOneLeL8 (by push_cast; nlinarith)

end GoodReduction4

section LieLatticeBounds
open Matrix

theorem unipotentWord_mem_generated {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (Vec2 n K)} {h : Vec2 n K} {r : ℝ} {u : GL (Fin n) K} (hu : UniformResiduesBelowDepth L v c V h r u) : u ∈ generatedGroup L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (generatedGroup L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem generated_normal_under_auto {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), ExponentVector L y g → harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : harm L m.1) : ∀ g ∈ generatedGroup L K, m * g * m⁻¹ ∈ generatedGroup L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem G_preserves_bracket {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : harm L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end LieLatticeBounds

section OrbitCounting
variable {Γ : Type} [Group Γ]

theorem relIndex_inf_of_le (A middleGroup L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ middleGroup).relIndex L = middleGroup.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A middleGroup L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem orbit_mem_iff {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ orbitUnder Q y) :
    ∀ w, w ∈ orbitUnder Q z ↔ w ∈ orbitUnder Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem mem_orbit_self3 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ orbitUnder Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem index_count_assembly (H ProductExpansionNormBounds interGroup intersection P auxSubgroup : Subgroup Γ) (t : Γ) (Good : Γ → Prop) (R : Γ → Γ → Prop)
    (A HasBoundedEqualityExpansion RepSubgroupConjAndIndex frameCard hNPos4 : ℕ) (hA : 0 < A)
    (hHK : H ≤ ProductExpansionNormBounds) (hPLeH : P ≤ H) (hTMem12 : t ∈ interGroup) (hK3 : intersection ≤ ProductExpansionNormBounds) (hIntersectionLeAmbient : intersection ≤ interGroup)
    (hMemIntersection : ∀ g ∈ ProductExpansionNormBounds, g ∈ interGroup → g ∈ intersection)
    (hCosetCover : ∀ k ∈ P, ∃ m ∈ intersection, ∃ u, Good u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, Good u → u ∈ auxSubgroup) (hconj : ∀ m ∈ intersection, ∀ g ∈ auxSubgroup, m * g * m⁻¹ ∈ auxSubgroup)
    (hUniform3 : ∀ u, Good u →
      A ≤ HasBoundedEqualityExpansion * ProductExpansionNormBounds.relIndex (interGroup ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (intersection.map (MulAut.conj t).toMonoidHom).relIndex (interGroup ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ RepSubgroupConjAndIndex)
    (transfer_data : ∀ S : Subgroup Γ, S ≤ interGroup → intersection.relIndex S ≠ 0 → S.relIndex intersection ≠ 0 →
      S.relIndex (intersection.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (intersection.map (MulAut.conj t).toMonoidHom) * intersection.relIndex S =
        S.relIndex intersection * (intersection.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (frame5 : Finset Γ) (hFrameCard : frame5.card ≤ frameCard) (hFrameMem4 : ∀ a ∈ frame5, a ∈ intersection) (hFrameCovers : ∀ m ∈ intersection, ∃ a ∈ frame5, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ hNPos4 ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (hConjLift : ∀ k ∈ P, ∃ g ∈ auxSubgroup, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ intersection, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ interGroup, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ auxSubgroup, z⁻¹ * g * k * t ∈ ProductExpansionNormBounds) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ auxSubgroup, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * frameCard * hNPos4 * S.card := by
  classical
  obtain ⟨S, hSP, hSetSpec, hSetCover⟩ := exists_separated_subset (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep hNPos4 hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (frame5 ×ˢ Y).image (fun p => p.1 • p.2)
  have hWCardLe : W.card ≤ frameCard * Y.card := by
    calc W.card ≤ (frame5 ×ˢ Y).card := Finset.card_image_le
      _ = frame5.card * Y.card := Finset.card_product _ _
      _ ≤ frameCard * Y.card := Nat.mul_le_mul_right _ hFrameCard
  have hStable4 : ∀ m ∈ intersection, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := hFrameCovers (m * a) (intersection.mul_mem hm (hFrameMem4 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := hFrameCovers 1 intersection.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let IsCheapDecodable : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ orbitUnder intersection y)
  have hOrbitCoe : ∀ y ∈ W, (IsCheapDecodable y : Set (Γ ⧸ H)) = orbitUnder intersection y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact hStable4 q hq y hy
  have hOrbitCard : ∀ y ∈ W, (IsCheapDecodable y).card = (MulAction.stabilizer Γ y).relIndex intersection := by
    intro y hy
    rw [← ncard_orbit_eq_relIndex, ← hOrbitCoe y hy, Set.ncard_coe_finset]
  have hOrbitContained : ∀ y ∈ W, y ∈ IsCheapDecodable y ∧ IsCheapDecodable y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, mem_orbit_self3 intersection y⟩, Finset.filter_subset _ _⟩
  have hOrbitEqOfMem : ∀ y z, z ∈ orbitUnder intersection y → IsCheapDecodable z = IsCheapDecodable y := by
    intro y z h
    ext w
    simp only [IsCheapDecodable, Finset.mem_filter, orbit_mem_iff intersection h w]
  have hOrbitEqOrDisjoint : ∀ y ∈ W, ∀ y' ∈ W, IsCheapDecodable y = IsCheapDecodable y' ∨ Disjoint (IsCheapDecodable y) (IsCheapDecodable y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ IsCheapDecodable y ∧ z ∈ IsCheapDecodable y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← hOrbitEqOfMem y z (Finset.mem_filter.1 h1).2, ← hOrbitEqOfMem y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := sum_card_partition_eq W IsCheapDecodable hOrbitContained hOrbitEqOrDisjoint
  have hY' : ∀ y ∈ Y, ∃ m ∈ intersection, ∃ u, Good u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, hCosetRelation⟩ := hCosetCover k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 hCosetRelation⟩
  choose! Mf hMf repChoice hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ IsCheapDecodable y) → rep (IsCheapDecodable y) ∈ Y ∧ rep (IsCheapDecodable y) ∈ IsCheapDecodable y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have hOrbitRepresentative : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ IsCheapDecodable y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, intersection.inv_mem (hFrameMem4 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * repChoice (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (orbitUnder intersection (pt o)).Finite then h.toFinset else ∅
  set K₂ := intersection.map (MulAut.conj t).toMonoidHom with hKTwoDef
  have hKLeAmbient : K₂ ≤ interGroup := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact interGroup.mul_mem (interGroup.mul_mem hTMem12 (hIntersectionLeAmbient hy)) (interGroup.inv_mem hTMem12)
  have hOpCardBound : ∀ y ∈ W, (Op (IsCheapDecodable y)).card * A ≤ HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * (IsCheapDecodable y).card ∧
      pt (IsCheapDecodable y) ∈ orbitUnder intersection (pt (IsCheapDecodable y)) ∧ (Op (IsCheapDecodable y) : Set (Γ ⧸ H)) = orbitUnder intersection (pt (IsCheapDecodable y)) := by
    intro y hy
    obtain ⟨hRepMem, hRepOrbit⟩ := hrep y hy (hOrbitRepresentative y hy)
    set y₀ := rep (IsCheapDecodable y) with hy₀
    set u := repChoice y₀
    have hu2 : Good u := hUf y₀ hRepMem
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have hRepSmul : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ hRepMem).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hPrimeMemOrbit : y' ∈ orbitUnder intersection y := by
      have h1 : y' ∈ orbitUnder intersection y₀ :=
        ⟨(Mf y₀)⁻¹, intersection.inv_mem (hMf y₀ hRepMem), (congrArg (fun z => (Mf y₀)⁻¹ • z) hRepSmul).trans (inv_smul_smul _ _)⟩
      exact (orbit_mem_iff intersection (Finset.mem_filter.1 hRepOrbit).2 y').1 h1
    have hCardEqStabilizerIndex : (IsCheapDecodable y).card = (MulAction.stabilizer Γ y').relIndex intersection := by
      rw [hOrbitCard y hy, ← ncard_orbit_eq_relIndex, ← ncard_orbit_eq_relIndex]
      congr 1
      ext w
      exact (orbit_mem_iff intersection hPrimeMemOrbit w).symm
    set S : Subgroup Γ := interGroup ⊓ MulAction.stabilizer Γ y' with hS4
    have hSLeInter : S ≤ interGroup := inf_le_left
    obtain ⟨hSubgroupCondition, hRelIndexBound⟩ := hUniform3 u hu2
    have hRelIndexEq : ProductExpansionNormBounds.relIndex S = intersection.relIndex S := by
      have e1 : ProductExpansionNormBounds ⊓ S = intersection ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨hMemIntersection g h.1 (hSLeInter h.2), h.2⟩, fun h => ⟨hK3 h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right ProductExpansionNormBounds S, ← Subgroup.inf_relIndex_right intersection S, e1]
    have hSK : intersection.relIndex S ≠ 0 := by
      intro h0
      rw [hRelIndexEq, h0, mul_zero] at hSubgroupCondition
      omega
    have hRelIndexNeZero : S.relIndex intersection ≠ 0 := by
      rw [relIndex_inf_of_le interGroup _ intersection hIntersectionLeAmbient, ← hCardEqStabilizerIndex]
      exact Finset.card_ne_zero.2 ⟨y, (hOrbitContained y hy).1⟩
    obtain ⟨hm1, hIndexSpec⟩ := transfer_data S hSLeInter hSK hRelIndexNeZero
    have hPointEqInvSmul : pt (IsCheapDecodable y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (IsCheapDecodable y))).relIndex intersection = S.relIndex K₂ := by
      have hConjCompInvEqId : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [hPointEqInvSmul, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hS4, relIndex_inf_of_le interGroup _ K₂ hKLeAmbient,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ intersection (MulAut.conj t).injective, Subgroup.map_map, hConjCompInvEqId,
        Subgroup.map_id]
    have hfin : (orbitUnder intersection (pt (IsCheapDecodable y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [ncard_orbit_eq_relIndex, hstab]
      exact hm1
    have hOpSetEq : (Op (IsCheapDecodable y) : Set (Γ ⧸ H)) = orbitUnder intersection (pt (IsCheapDecodable y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have hOpCard : (Op (IsCheapDecodable y)).card = S.relIndex K₂ := by
      rw [← hstab, ← ncard_orbit_eq_relIndex, ← hOpSetEq, Set.ncard_coe_finset]
    refine ⟨?_, mem_orbit_self3 intersection _, hOpSetEq⟩
    rw [hOpCard, hCardEqStabilizerIndex, ← relIndex_inf_of_le interGroup _ intersection hIntersectionLeAmbient]
    have hKTwoRelIndexLe : K₂.relIndex S ≤ RepSubgroupConjAndIndex := hRelIndexBound
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (HasBoundedEqualityExpansion * intersection.relIndex S) := by
          rw [← hRelIndexEq]; exact Nat.mul_le_mul_left _ hSubgroupCondition
      _ = HasBoundedEqualityExpansion * (S.relIndex K₂ * intersection.relIndex S) := by ring
      _ = HasBoundedEqualityExpansion * (S.relIndex intersection * K₂.relIndex S) := by rw [hIndexSpec]
      _ ≤ HasBoundedEqualityExpansion * (S.relIndex intersection * RepSubgroupConjAndIndex) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKTwoRelIndexLe)
      _ = HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * S.relIndex intersection := by ring
  let V : Finset (Γ ⧸ H) := (W.image IsCheapDecodable).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', hoMem⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨IsCheapDecodable y, ho', ?_⟩
    have hO := (hOpCardBound y hy).2.2
    have h1 : o ∈ orbitUnder intersection (pt (IsCheapDecodable y)) := by rw [← hO]; exact hoMem
    have h2 : k • o ∈ orbitUnder intersection (pt (IsCheapDecodable y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, intersection.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have hKtMemY : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y hKtMemY
    obtain ⟨hRepMem, hRepOrbit⟩ := hrep y hy (hOrbitRepresentative y hy)
    set y₀ := rep (IsCheapDecodable y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 hRepOrbit).2
    have hM := hMf y₀ hRepMem
    have hU := hUf y₀ hRepMem
    have hRepFormula := hMU y₀ hRepMem
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ intersection := intersection.mul_mem (intersection.inv_mem ha) hM
    have hKtCosetEq : ((k * t : Γ) : Γ ⧸ H) = ((m * repChoice y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * repChoice y₀ * t : Γ) : Γ ⧸ H) := by rw [hRepFormula]
        _ = ((m * repChoice y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * repChoice y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 hKtCosetEq.symm
    refine ⟨m * t, interGroup.mul_mem (hIntersectionLeAmbient hm) hTMem12, ?_, m * (repChoice y₀)⁻¹ * m⁻¹, hconj m hm _ (auxSubgroup.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨IsCheapDecodable y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (hOpCardBound y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (IsCheapDecodable y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * repChoice y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * repChoice y₀ * t) = ((m * repChoice y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (hOpCardBound y hy).2.1
    · have : (m * t)⁻¹ * (m * (repChoice y₀)⁻¹ * m⁻¹) * k * t = (m * repChoice y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, hConjLift k (hSP k hk), fun k' hk' hr => hSetSpec k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image IsCheapDecodable, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image IsCheapDecodable, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image IsCheapDecodable, HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (hOpCardBound y hy).1
      _ = HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * (frameCard * Y.card) := Nat.mul_le_mul_left _ hWCardLe
      _ ≤ HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * (frameCard * (hNPos4 * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSetCover)
      _ = HasBoundedEqualityExpansion * RepSubgroupConjAndIndex * frameCard * hNPos4 * S.card := by ring

end OrbitCounting

section RelativeIndex
variable {Γ : Type} [Group Γ]

theorem map_conj_subgroupOf (interGroup intersection : Subgroup Γ) (hK3 : intersection ≤ interGroup) (z : interGroup) :
    (intersection.subgroupOf interGroup).map (MulAut.conj z).toMonoidHom =
      (intersection.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf interGroup := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, hK3 hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem conj_map_le (interGroup intersection : Subgroup Γ) (hK3 : intersection ≤ interGroup) {z : Γ} (hz : z ∈ interGroup) :
    intersection.map (MulAut.conj z).toMonoidHom ≤ interGroup := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact interGroup.mul_mem (interGroup.mul_mem hz (hK3 hy)) (interGroup.inv_mem hz)

theorem relIndex_conj_of_inversion (hM : RelIndexConjInversion) (interGroup intersection S : Subgroup Γ) (t s : Γ) (hTMem12 : t ∈ interGroup) (hSMem8 : s ∈ interGroup)
    (hst : s * t * s⁻¹ = t⁻¹) (hK3 : intersection ≤ interGroup) (hSLeInter : S ≤ interGroup)
    (hcomm : ∀ z ∈ interGroup, intersection.relIndex (intersection.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : intersection.relIndex S ≠ 0) (h2 : S.relIndex intersection ≠ 0) :
    S.relIndex (intersection.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (intersection.map (MulAut.conj t).toMonoidHom) * intersection.relIndex S =
        S.relIndex intersection * (intersection.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := map_conj_subgroupOf interGroup intersection hK3
  have hw : (⟨s, hSMem8⟩ : interGroup) * ⟨t, hTMem12⟩ * (⟨s, hSMem8⟩ : interGroup)⁻¹ = (⟨t, hTMem12⟩ : interGroup)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : interGroup, (intersection.subgroupOf interGroup).relIndex ((intersection.subgroupOf interGroup).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (conj_map_le interGroup intersection hK3 z.2)]
    exact hcomm z z.2
  have hNuGeOne : (intersection.subgroupOf interGroup).relIndex (S.subgroupOf interGroup) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hSLeInter]; exact h1
  have h2' : (S.subgroupOf interGroup).relIndex (intersection.subgroupOf interGroup) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hK3]; exact h2
  obtain ⟨a1, a2⟩ := hM interGroup (intersection.subgroupOf interGroup) (S.subgroupOf interGroup) ⟨t, hTMem12⟩ ⟨s, hSMem8⟩ hw hc hNuGeOne h2'
  have hle : intersection.map (MulAut.conj t).toMonoidHom ≤ interGroup := conj_map_le interGroup intersection hK3 hTMem12
  rw [tr ⟨t, hTMem12⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf hSLeInter, Subgroup.relIndex_subgroupOf hK3,
    Subgroup.relIndex_subgroupOf hSLeInter] at a2
  exact ⟨a1, a2⟩

end RelativeIndex

section CosetActions
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem covering_by_congruence (hC : PadicCosetCountBound) (L : LieLattice2 n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (padicGL n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], Control (padicVal l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ ProductExpansionNormBounds L l := by
  have hLPos12 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, congruence_mono2 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact inv_prime_pow_le_norm_three j hj

theorem exists_pow_bound (z : padicGL n l) : ∃ N : ℕ, Control (padicVal l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have hOneLeL8 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hOneLeL8
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem twoSided_inv {b : ℝ} {z : padicGL n l} (h : Control (padicVal l) b z) : Control (padicVal l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem twoSided_conj {N : ℕ} {z k : padicGL n l} (hz : Control (padicVal l) ((l : ℝ) ^ N) z) (hKUnit : RationalPeriodMap (padicVal l) 1 k.1)
    (hkBound6 : RationalPeriodMap (padicVal l) 1 (k⁻¹).1) : Control (padicVal l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul hKUnit (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul hkBound6 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem twoSided_mono {b b' : ℝ} {z : padicGL n l} (h : Control (padicVal l) b z) (hb : b ≤ b') : Control (padicVal l) b' z :=
  ⟨matBound_mono3 h.1 hb, matBound_mono3 h.2 hb⟩

end CosetActions

section IntersectionBounds
open Matrix

theorem index_bound_of_inputs (hQuotientFamily : boundedQuotientFamily) (hQuotientBounds : Sl2CaseConjugateInverse) (hProjectionBounds : Sl2CaseConjugateBounded) (hProjectorReal : BoundedProjectorRealization) (hRealizationInput : RelIndexConjInversion) (hProjectionInput : PadicCosetCountBound)
    (exists_extension2 : NilpotentExpEstimates) (hGoodReduction : GoodReductionBound2) : Sl2CaseOrbitCount := by
  intro c
  obtain ⟨dBound, hD⟩ := hQuotientFamily c
  obtain ⟨tBound, hT⟩ := hQuotientBounds c
  obtain ⟨mBound, hM⟩ := hProjectionBounds c
  obtain ⟨sBound, hS⟩ := hProjectorReal c
  obtain ⟨eBound, hE⟩ := exists_extension2 c
  obtain ⟨expConst, hG⟩ := torus_bound_of_projectors hGoodReduction c
  refine ⟨max (max dBound tBound) (max (max mBound sBound) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, hCT⟩, ⟨hCM, hCS⟩, hOneLeC⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨tScale, hT'⟩ := hT C hCT
  obtain ⟨firstScale, hM'⟩ := hM C hCM
  obtain ⟨secondScale, hS'⟩ := hS C hCS
  refine ⟨expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have hlPrime : l.Prime := Fact.out
  have hlPos : 0 < l := hlPrime.pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast hlPrime.one_lt.le
  have hβ := beta_pos_of_three L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set intersection := ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1} with hIntersectionDef
  set interGroup := G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} with hAmbientDef
  have hTMem12 : t ∈ interGroup := d.tt.1
  have hTMemG : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hTMem12).1
  obtain ⟨tWitness, s, hSMem8, hst⟩ := hT' n L l a β B δ w t d hB
  have hESpec := (hE n L ℚ_[l] (padicVal l) ((l : ℝ) ^ β) d.ok.1).2.1
  have hGSpec2 := hG n L l a β B δ w t d hB
  have hIntersectionLeAmbient : intersection ≤ interGroup := fun g hg =>
    Subgroup.mem_inf.2 ⟨(level_three_props L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have hIntersectionLeLeft : intersection ≤ ProductExpansionNormBounds L l := inf_le_left
  have hMemIntersection : ∀ g ∈ ProductExpansionNormBounds L l, g ∈ interGroup → g ∈ intersection := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have hPLeInf := P_le_Kprime d C hOneLeC
  have hPLeLeft : d.P C ≤ ProductExpansionNormBounds L l := hPLeInf.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (level_three_props L (hPLeLeft hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ genericFiberMap {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact centralizer_anti (by simp) h5
  have hTripleMulMemG : ∀ x y z : padicGL n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ interGroup, intersection.relIndex (intersection.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := exists_pow_bound z
    obtain ⟨s', _, hs'⟩ := covering_by_congruence hProjectionInput L (2 * N) β hβ
    refine (relIndex_le_card_of_cover intersection (ProductExpansionNormBounds L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨hValMem4, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hIntersectionLeLeft hk)
      have hzMemG : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (hTripleMulMemG _ _ _ hzMemG hValMem4 ((G L ℚ_[l]).inv_mem hzMemG)) (twoSided_conj hN one_le_I_two alpha_add_three_le_two_pow_I_two)
    · intro g hg g' hg' h3
      have hle := conj_map_le interGroup intersection hIntersectionLeAmbient hz
      exact hMemIntersection _ h3 (interGroup.mul_mem (interGroup.inv_mem (hle hg)) (hle hg'))
  have hProjectionInput2 := conj_mem_Kprime d hB C hOneLeC
  obtain ⟨sY, _, hsY⟩ := covering_by_congruence hProjectionInput L (2 * (2 * a + expConst * β)) β hβ
  have hCosetSetFinite : {y : padicGL n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : padicGL n l) : padicGL n l ⧸ d.K') = y}.Finite := by
    refine (finite_ncard_le_of_cover _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ ProductExpansionNormBounds L l then
      ((h.choose * t : padicGL n l) : padicGL n l ⧸ d.K') else ((1 : padicGL n l) : padicGL n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hValMem4, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hPLeLeft hk)
    have hb : Control (padicVal l) ((l : ℝ) ^ (2 * (2 * a + expConst * β))) (t⁻¹ * k * t) := by
      have := twoSided_conj (twoSided_inv hGSpec2) one_le_I_two alpha_add_three_le_two_pow_I_two
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem hTMemG) hValMem4 hTMemG) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ ProductExpansionNormBounds L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨hkReal, hChosenClose3⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hProjectionInput2 _ ((d.P C).mul_mem ((d.P C).inv_mem hkReal) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (ProductExpansionNormBounds L l).mul_mem ((ProductExpansionNormBounds L l).inv_mem hChosenClose3) h3
  obtain ⟨s0, hCoverCardBound, hs0⟩ := hProjectionInput n L l 0 (C * β)
  let chooseNearby : padicGL n l → padicGL n l := fun a' =>
    if h : ∃ m ∈ intersection, a'⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let frame5 := (s0.filter (fun a' => ∃ m ∈ intersection, a'⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹)).image chooseNearby
  have hFrameCard : frame5.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hCoverCardBound
  have hFrameMem4 : ∀ a' ∈ frame5, a' ∈ intersection := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [chooseNearby, dif_pos hb']
    exact hb'.choose_spec.1
  have hFrameCovers : ∀ m ∈ intersection, ∃ a' ∈ frame5, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨boundWitness, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hIntersectionLeLeft hm)
    obtain ⟨b, hb, hApproximation⟩ := hs0 m boundWitness ⟨by simpa using one_le_I_two, by simpa using alpha_add_three_le_two_pow_I_two⟩
    have hex : ∃ m ∈ intersection, b⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, hApproximation⟩
    refine ⟨chooseNearby b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [chooseNearby, dif_pos hex]
    obtain ⟨hm0, hChosenClose⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ intersection := intersection.mul_mem (intersection.inv_mem hm0) hm
    have hWidthMem : hex.choose⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (congruenceSubgroup3 L (padicVal l) _).mul_mem ((congruenceSubgroup3 L (padicVal l) _).inv_mem hChosenClose) hApproximation
    exact mem_P_of_props d hB C _ (hIntersectionLeLeft hmem) (Subgroup.mem_inf.1 hmem).2 hWidthMem
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (padicGL n l ⧸ d.K'), T.card ≤ l ^ ((2 * (firstScale * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l) →
        ((k * t : padicGL n l) : padicGL n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, hFirstCoverCardBound, hs1⟩ := covering_by_congruence hProjectionInput L (firstScale * β) β hβ
    let F : padicGL n l → padicGL n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ ProductExpansionNormBounds L l then
        ((h.choose * t : padicGL n l) : padicGL n l ⧸ d.K') else ((1 : padicGL n l) : padicGL n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans hFirstCoverCardBound, ?_⟩
    rintro k hk ⟨g, hg, hControl4, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have hkMemG := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem hkMemG) hg hkMemG
    have hConjFixesE : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : padicGL n l) : SquareMatrix n ℚ_[l]), hControl4,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have hMemInter2 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ ProductExpansionNormBounds L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have hFirstScaleSpec := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' hConjFixesE hMemInter2
    have hConjMemG : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem hTMemG) (hPG _ hq) hTMemG
    obtain ⟨a', ha', h4⟩ := hs1 _ hConjMemG hFirstScaleSpec
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ ProductExpansionNormBounds L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨hkReal, hChosenClose2⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hProjectionInput2 _ ((d.P C).mul_mem ((d.P C).inv_mem hkReal) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (ProductExpansionNormBounds L l).mul_mem ((ProductExpansionNormBounds L l).inv_mem hChosenClose2) h4
  have hUniform3 : ∀ u, UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (secondScale * β) * (ProductExpansionNormBounds L l).relIndex (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) ∧
      (intersection.map (MulAut.conj t).toMonoidHom).relIndex
        (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) ≤ l ^ ((2 * (secondScale * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨secondWitness, hSecondScaleSpec⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨secondWitness, ?_⟩
    obtain ⟨s2, hSecondCoverCardBound, hSecondCover⟩ := covering_by_congruence hProjectionInput L (secondScale * β) β hβ
    refine ((relIndex_le_card_of_cover (intersection.map (MulAut.conj t).toMonoidHom) ((ProductExpansionNormBounds L l).map (MulAut.conj t).toMonoidHom)
      (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans hSecondCoverCardBound)
    · intro g hg
      have hgMemAmbient : g ∈ interGroup := (Subgroup.mem_inf.1 hg).1
      have hgMemG : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hgMemAmbient).1
      obtain ⟨a', ha', h4⟩ := hSecondCover _ (hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem hTMemG) hgMemG hTMemG) (hSecondScaleSpec g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, hConjEq⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hConjEq
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← hConjEq]; group
      have hkMemAmbient : k ∈ interGroup := by
        rw [hk']
        exact interGroup.mul_mem (interGroup.mul_mem (interGroup.inv_mem hTMem12)
          (interGroup.mul_mem (interGroup.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) hTMem12
      refine Subgroup.mem_map.2 ⟨k, hMemIntersection k hk hkMemAmbient, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hConjEq
  have hConjLift : ∀ k ∈ d.P C, ∃ g ∈ generatedGroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (generatedGroup L ℚ_[l]).mul_mem tWitness
      (generated_normal_under_auto L hESpec k (G_preserves_bracket L (hPG k hk)) _ ((generatedGroup L ℚ_[l]).inv_mem tWitness)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact hPLeInf hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ ProductExpansionNormBounds L l := by
    rintro k _ k' _ ⟨g, hg, hControl4, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [hControl4]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (ProductExpansionNormBounds L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : padicGL n l) : padicGL n l ⧸ d.K') = ((k' * t : padicGL n l) : padicGL n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, hSSpec, hCoverSpec⟩ := index_count_assembly d.K' (ProductExpansionNormBounds L l) interGroup intersection (d.P C) (generatedGroup L ℚ_[l]) t
    (fun u => UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l)
    (l ^ a) (l ^ (secondScale * β)) (l ^ ((2 * (secondScale * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (firstScale * β) + β) * n ^ 2))
    (pow_pos hlPos a) inf_le_left hPLeInf hTMem12 hIntersectionLeLeft hIntersectionLeAmbient hMemIntersection
    (hD' n L l a β B δ w t d)
    (fun u hu => unipotentWord_mem_generated L (padicVal l) hu)
    (fun m hm g hg => generated_normal_under_auto L hESpec m (G_preserves_bracket L (level_three_props L (hIntersectionLeLeft hm)).1) g hg)
    hUniform3
    (fun S' hSubgroupLe h1 h2 => relIndex_conj_of_inversion hRealizationInput interGroup intersection S' t s hTMem12 hSMem8 hst hIntersectionLeAmbient hSubgroupLe hcomm h1 h2)
    hCosetSetFinite.toFinset (fun y => hCosetSetFinite.mem_toFinset)
    frame5 hFrameCard hFrameMem4 hFrameCovers
    hrefl hsymm hsep hN1 hConjLift
  have hLocalBoundLeTotal : expConst ≤ expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, hPLeLeft, congruence_le_Kprime d _ (by omega), hTMemG,
    twoSided_mono hGSpec2 (pow_le_pow_right₀ hOneLeL8 (Nat.add_le_add_left (Nat.mul_le_mul hLocalBoundLeTotal le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(hSSpec k hk).1, (hSSpec k hk).2.1,
      fun k' hk' g hg hControl4 h3 => (hSSpec k hk).2.2 k' hk' ⟨g, hg, hControl4, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (secondScale * β) + β) * n ^ 2 ≤ (2 * secondScale + 1) * c ^ 2 * β := by
    calc (2 * (secondScale * β) + β) * n ^ 2 = ((2 * secondScale + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * secondScale + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * secondScale + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (firstScale * β) + β) * n ^ 2 ≤ (2 * firstScale + 1) * c ^ 2 * β := by
    calc (2 * (firstScale * β) + β) * n ^ 2 = ((2 * firstScale + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * firstScale + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * firstScale + 1) * c ^ 2 * β := by ring
  have hExponentSumLe : secondScale * β + (2 * (secondScale * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (firstScale * β) + β) * n ^ 2 ≤
      (expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β := by
    have e : (expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β =
        expConst * β + (secondScale * β + (2 * secondScale + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * firstScale + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have hPowerProductLe : l ^ (secondScale * β) * l ^ ((2 * (secondScale * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (firstScale * β) + β) * n ^ 2) ≤
      l ^ ((expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hlPos hExponentSumLe
  calc V.card * l ^ a ≤ l ^ (secondScale * β) * l ^ ((2 * (secondScale * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (firstScale * β) + β) * n ^ 2) * S.card := hCoverSpec
    _ ≤ _ := Nat.mul_le_mul_right _ hPowerProductLe

end IntersectionBounds

theorem index_bound (hQuotientFamily : boundedQuotientFamily) (hProjectionBounds : Sl2CaseConjugateBounded) (hProjectorReal : BoundedProjectorRealization) : Sl2CaseOrbitCount :=
  index_bound_of_inputs hQuotientFamily (sl2_case_conj_inverse unipotent_exponential_bounds) hProjectionBounds hProjectorReal relIndex_conj_inversion congruence_cover_count unipotent_exponential_bounds good_reduction_bound_holds2

end PureShimura2.PadicLevelBounds
