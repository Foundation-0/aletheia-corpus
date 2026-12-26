/- Reading edition
Develops weight-space, filtration and block-idempotent identities for a Lie lattice over
ℚ_l, bounding conjugated exponentials and assembling the bounded quotient family statement
from projection, unipotent, exponential and finiteness inputs.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.T.TorusConjugationProjectorBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)

section LatticeField
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]

theorem eq_zero_of_mulVec_ad_eq_zero (hk : (killingMatrix2 L K).det ≠ 0) {M : SquareMatrix n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (Vec2 n K) := Submodule.span K (Set.range fun p : Vec2 n K × Vec2 n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra hNonzero
    obtain ⟨f, hfNeZero, hLeKer⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hNonzero)
    let w : Vec2 n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : Vec2 n K := (killingMatrix2 L K)⁻¹ *ᵥ w
    have hka : killingMatrix2 L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ killingMatrix2 L K *ᵥ v = f v := fun v => by
      rw [PureShimura2.L.killing_symm, hfw, dotProduct_comm, hka]
    have hAdOrth : ∀ x y, a ⬝ᵥ killingMatrix2 L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact hLeKer (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura2.L.killing_ad_mulVec_left (L := L) x a (Pi.single i 1)
      rw [hAdOrth, neg_zero, PureShimura2.L.killing_symm] at this
      simpa [single_dotProduct] using this
    have hAdZero : ad L K a = 0 := matrix_eq_of_mulVec_eq4 fun y => by rw [PureShimura2.L.ad_mul_vec_antisymm, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura2.L.killing_eq_trace_ad_mul (L := L) (Pi.single i 1) a
      rw [hAdZero, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply hfNeZero
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply matrix_eq_of_mulVec_eq4
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem lieCenter_commute (hk : (killingMatrix2 L K).det ≠ 0) {z z' : SquareMatrix n K} (hz : z ∈ lieCenter L K) (hz' : z' ∈ lieCenter L K) :
    z * z' = z' * z := by
  have hzComm : ∀ x, z * ad L K x = ad L K x * z := hz
  have hzPrimeComm : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := eq_zero_of_mulVec_ad_eq_zero hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← ad_center_mulVec hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, hzComm, ← mulVec_mulVec]
    have hComm15 : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, hzComm, ← mulVec_mulVec]
    have hMulVecComm : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← ad_center_mulVec hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, hComm15, hMulVecComm, sub_self]
  exact sub_eq_zero.1 this

theorem mem_wt_neg_iff {h y : Vec2 n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [mem_weightSpace_iff3, mem_weightSpace_iff3, PureShimura2.L.ad_neg, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem weightsBounded_neg2 {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) : residualTerm2 L c (-h) := by
  unfold residualTerm2 at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (mem_wt_neg_iff.2 (by simpa using hy))

variable [CharZero K]
theorem exp_mul_of_mul_eq_zero {N P : SquareMatrix n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : SquareMatrix n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem mul_exp_of_mul_eq_zero {N P : SquareMatrix n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : SquareMatrix n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem adjoin_mulVec_mem_of_invariant {A p : SquareMatrix n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (Vec2 n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end LatticeField

section Basic3
variable {R : Type} [Ring R]
theorem block_unit_mul_inv_eq_one {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem block_unit_conj_mul {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem commute_block_unit {g e z : R} (hzg2 : z * g = g * z) (hzg : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) hzg2 * e + g * hzg - hzg
end Basic3

section Lemmas3
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem mem_range_iff_mulVec_fixed {y : Vec2 n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.main_of_bounds.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem range_isLieSub : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [mem_range_iff_mulVec_fixed] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.main_of_bounds.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem range_centerless : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [mem_range_iff_mulVec_fixed] at ha
  refine (d.ty.1.main_of_bounds.2.2 a ha).2 (matrix_eq_of_mulVec_eq4 fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem mulVec_e1_of_fixed {y : Vec2 n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem ad_mul_compl_e1_eq_zero {y : Vec2 n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← mulVec_e1_of_fixed d hy]
    exact ad_center_mulVec d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem exp_fixes_compl_e1 {y : Vec2 n ℚ_[l]} {g : padicGL n l} (hy : d.e *ᵥ y = y) (hg : ExponentVector L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨exp_mul_of_mul_eq_zero hg.1 (ad_mul_compl_e1_eq_zero d hy).1, mul_exp_of_mul_eq_zero hg.1 (ad_mul_compl_e1_eq_zero d hy).2⟩

theorem list_prod_fixes_compl_e1 (s : List (padicGL n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem unipotentProduct_fixes_compl_e1 {c' : ℕ} {h : Vec2 n ℚ_[l]} {r : ℝ} {u : padicGL n l}
    (hu : UniformResiduesBelowDepth L (padicVal l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact list_prod_fixes_compl_e1 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact exp_fixes_compl_e1 d ((mem_range_iff_mulVec_fixed d).1 (Submodule.mem_inf.1 hy).1) hex

theorem exp_rel_unique {y : Vec2 n ℚ_[l]} {g g' : padicGL n l} (h1 : ExponentVector L y g) (h2 : ExponentVector L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem commute_w_of_unipotentProduct (hconj : ∀ y g (k : padicGL n l), ExponentVector L y g → harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : Vec2 n ℚ_[l]} {r : ℝ} {u : padicGL n l}
    (hu : UniformResiduesBelowDepth L (padicVal l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (mem_G_preserves_and_centralizes d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have hwComm : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (mem_range_iff_mulVec_fixed d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := exp_rel_unique h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => hwComm x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [hwComm g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end Lemmas3

section LatticeValuation
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K}

theorem matBound_one_of_sub_one {M : SquareMatrix n K} {ε : ℝ} (h : RationalPeriodMap v ε (M - 1)) (hε : ε ≤ 1) : RationalPeriodMap v 1 M := by
  have := RationalPeriodMap.add (matBound_mono h hε) (entryBound_one (v := v))
  simpa using this

theorem matBound_mul_sub_one {A B : SquareMatrix n K} {ε ε' : ℝ} (hA : RationalPeriodMap v 1 A) (hB : RationalPeriodMap v ε (B - 1)) (hA' : RationalPeriodMap v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : RationalPeriodMap v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact RationalPeriodMap.add (matBound_mono (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (matBound_mono hA' (le_max_right _ _))

theorem mem_width_bounds {r : ℝ} {g : GL (Fin n) K} (h : g ∈ congruenceSubgroup3 L v r) : RationalPeriodMap v |r| (g.1 - 1) ∧ RationalPeriodMap v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem mem_width_of_bounds {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : RationalPeriodMap v 1 g.1) (h2 : RationalPeriodMap v 1 g⁻¹.1)
    (h3 : RationalPeriodMap v |r| (g.1 - 1)) (h4 : RationalPeriodMap v |r| (g⁻¹.1 - 1)) : g ∈ congruenceSubgroup3 L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem mem_filtrationGroup_of_bounds {h : Vec2 n K} {r : ℝ} {g : GL (Fin n) K} (h1 : RationalPeriodMap v 1 g.1) (h2 : RationalPeriodMap v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ filtrationApproxSubgroup L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem exists_close_bounded_vector {h : Vec2 n K} {M : SquareMatrix n K} {i : ℤ} {x y : Vec2 n K} {s ε : ℝ} (hM : RationalPeriodMap v 1 M) (hs : 0 ≤ s)
    (hx : logT v s x) (hy : y ∈ lo L h i) (he : logT v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, logT v s y ∧ logT v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : logT v s (M *ᵥ x) := by simpa using hM.mul_vec_eq_of_cm_fixed_torsion hx zero_le_one hs
  have h2 : logT v s (M *ᵥ x - y) := vecBound_mono2 he (by nlinarith)
  have := vecBound_sub3 h1 h2
  simpa using this

theorem mulVec_mem_wt_of_aut {g g' : SquareMatrix n K} (hg : harm L g) {h y : Vec2 n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [mem_weightSpace_iff3] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem mulVec_mem_lo_of_aut {g : SquareMatrix n K} (hg : harm L g) {h y : Vec2 n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact mem_lowerWeight_of_le hj (mulVec_mem_wt_of_aut (g' := g) hg hz)
  exact this hy

theorem weightsBounded_aut_mulVec {c : ℕ} {g : GL (Fin n) K} (hg : harm L g.1) {h : Vec2 n K} (hz : residualTerm2 L c h) : residualTerm2 L c (g.1 *ᵥ h) := by
  unfold residualTerm2 at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (mulVec_mem_wt_of_aut (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end LatticeValuation

section Estimates16
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

include d in
theorem killing_det_ne_zero6 : (killingMatrix2 L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem prime_ne_three_of_beta_zero (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (killingMatrix2 L ℚ_[3]).det = (((killingMatrix2 L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (killingMatrix2 L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (killingMatrix2 L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (killingMatrix2 L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (killingMatrix2 L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (killingMatrix2 L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem norm_three_bounds : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ one_le_prime_real, le_rfl⟩

include d in
theorem pow_ratio_le_norm_three (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have hlPos7 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := prime_ne_three_of_beta_zero d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (norm_three_bounds (l := l)).1
    rw [div_le_iff₀ (pow_pos hlPos7 _), le_inv_mul_iff₀ hlPos7]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ one_le_prime_real (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ one_le_prime_real (by nlinarith)

theorem mem_P_properties {C : ℕ} {k : padicGL n l} (hk : k ∈ d.P C) : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ genericFiberMap {d.e, w.1} ∧ k ∈ vecStabilizer (d.x - d.e *ᵥ d.x) ∧ k ∈ filtrationApproxSubgroup L (padicVal l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ filtrationApproxSubgroup L (padicVal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [SameWeightHeightLe.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end Estimates16

section Construction7
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]

theorem ad_commute_of_ad_mulVec_eq_zero {a b : Vec2 n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := PureShimura2.L.ad_bracket_eq_commutator (L := L) a b
  rw [h, PureShimura2.L.ad_zero] at this
  exact sub_eq_zero.1 this.symm

theorem projector_mulVec_mem_wt {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) (ρ : ℤ → SquareMatrix n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : Vec2 n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := matrix_eq_of_eq_on_weights hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact mem_weightSpace_iff3.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [mem_weightSpace_iff3, mulVec_mulVec, this, smul_mulVec]

theorem eq_sum_weight_projections {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) (ρ : ℤ → SquareMatrix n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : Vec2 n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : SquareMatrix n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := matrix_eq_of_eq_on_weights hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end Construction7

section Reduction9
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem ad_x_commute_ad_h : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [mem_weightSpace_iff3] using d.ty.1.isBounded_iff2.2.2.1
  exact (ad_commute_of_ad_mulVec_eq_zero h0).symm

theorem ad_x_preserves_range {y : Vec2 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [mem_range_iff_mulVec_fixed] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, ad_x_mul_e_eq d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.main_of_bounds.1]

theorem ad_h_preserves_range {y : Vec2 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  range_isLieSub d d.h ((mem_range_iff_mulVec_fixed d).2 d.ty.1.mem.1) y hy

theorem eq_zero_of_large_x_weight {depth9 : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) {y : Vec2 n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (hLower34 : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : logT (padicVal l) ((l : ℝ) ^ β) d.h := d.rowSchedule.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.isBounded_iff2.1 hb {i}
  have hProjWeight : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [eq_sum_weight_projections d.ty.1.isBounded_iff2.1 ρ hProjWeight y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := adjoin_mulVec_mem_of_invariant (hρ i).1 _ (fun z hz => ad_h_preserves_range d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    adjoin_mulVec_mem_of_invariant (hρ i).1 (wt L d.x k) (fun z hz => mulVec_mem_weight_of_commute (ad_x_commute_ad_h d).symm hz) y hyx
  have h3 := projector_mulVec_mem_wt d.ty.1.isBounded_iff2.1 ρ hProjWeight i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (hProjWeight 0 (-j) z (mem_wt_neg_iff.1 hz)).2 (by omega)
      simpa using this
    simpa using hle hLower34
  · by_contra hNonzero
    exact hk (d.ty.1.binaryValuation _ i k ((mem_range_iff_mulVec_fixed d).1 h1) h3 h2 hNonzero hi).1

theorem t0_inv_mulVec_bound {depth9 : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) {y : Vec2 n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (hLower34 : y ∈ lo L (-d.h) (-1)) (hy : logT (padicVal l) r y) :
    logT (padicVal l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ depth9 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := exists_weight_projectors d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := matrix_eq_sum_projectors d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => torus_inv_mulVec_weight d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [PureShimura2.L.ad_neg, mul_neg, neg_mul, ad_x_commute_ad_h d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ depth9 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine nu_sum_le _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ one_le_prime_real
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.mul_vec_eq_of_cm_fixed_torsion hy (by positivity) hr p) ((padicVal l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := eq_zero_of_large_x_weight d hg
      (adjoin_mulVec_mem_of_invariant (hπ i).1 _ (fun z hz => ad_x_preserves_range d hz) y hyV)
      (adjoin_mulVec_mem_of_invariant (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => mulVec_mem_lower_of_commute hxh (-1) hz) y hLower34)
      (projector_mulVec_mem_wt d.ty.1.isBounded_iff2.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end Reduction9

section Main3
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem exp_commute_of_ad_commute {z : Vec2 n ℚ_[l]} {M : SquareMatrix n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : padicGL n l} (hG' : ExponentVector L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem t_inv_commute_ad_h_prime : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨hMem112, hConj13⟩ := t_mem_G_fixes_hPrime d
  obtain ⟨⟨-, hSubmoduleSpec⟩, -, -⟩ := mem_G_preserves_and_centralizes hMem112
  have htInvFixH : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← hConj13]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [hSubmoduleSpec, htInvFixH]

theorem conj_exp_mem_K_prime {depth9 exponentE exponentG C : ℕ} (hC : exponentE + depth9 + exponentG + 2 ≤ C) (hg : BoundedWeightProjectors L l β depth9 c)
    (hgu : generatedGroup L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : padicGL n l), ExponentVector L y g → harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hNilpotent6 : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, ExponentVector L y g ∧ ExponentVector L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      logT (padicVal l) r y → RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ exponentE * r) (g.1 - 1))
    {q : padicGL n l} {y : Vec2 n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (hLower34 : y ∈ lo L (-d.h) (-1))
    (hy : logT (padicVal l) (((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : ExponentVector L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have hlPos7 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlNeZero : (l : ℝ) ≠ 0 := hlPos7.ne'
  have hNonneg6 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨hMem112, hConj13⟩ := t_mem_G_fixes_hPrime d
  obtain ⟨⟨hComm17, hSubmoduleSpec⟩, -, -⟩ := mem_G_preserves_and_centralizes hMem112
  have hQ : ExponentVector L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq hSubmoduleSpec
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hScaledBound : logT (padicVal l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ depth9 * (((l : ℝ) ^ β) ^ exponentG *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.rowSchedule.2.2.2.2.mul_vec_eq_of_cm_fixed_torsion (t0_inv_mulVec_bound d hg hr0 hyV hLower34 hy) hNonneg6 (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ depth9 * (((l : ℝ) ^ β) ^ exponentG *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : logT (padicVal l) (((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ hScaledBound
  have hPowRatioLe : ((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos hlPos7 _)]
    calc ((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((depth9 + exponentG) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_prime_real (by nlinarith)) hNonneg6
  have hPowRatioNonneg : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', hgLift, hDoubleBound, hgSpec⟩ := hNilpotent6 _ hQ.1
  have hConjEq : t⁻¹ * q * t = g' := exp_rel_unique hQ hgLift
  obtain ⟨g'', hgDoublePrime, -, hgDoublePrimeSpec⟩ := hNilpotent6 (-(t⁻¹.1 *ᵥ y)) (by rw [PureShimura2.L.ad_neg]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [hConjEq]; exact exp_rel_unique hDoubleBound hgDoublePrime
  have hε : ((l : ℝ) ^ β) ^ exponentE * (((l : ℝ) ^ β) ^ (depth9 + exponentG + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact pow_ratio_le_norm_three d _ C (by omega)
  have hn3 := norm_three_bounds (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have hConjSubOne : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, hConjEq]; exact matBound_mono (hgSpec _ hPowRatioNonneg hPowRatioLe hz) hε
  have hConjInvSubOne : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact matBound_mono (hgDoublePrimeSpec _ hPowRatioNonneg hPowRatioLe (fun i => by simpa using hz i)) hε
  have hConjBound : RationalPeriodMap (padicVal l) 1 (t⁻¹ * q * t).1 := matBound_one_of_sub_one hConjSubOne (by rw [h3a]; exact hn3.2)
  have hConjInvBound : RationalPeriodMap (padicVal l) 1 (t⁻¹ * q * t)⁻¹.1 := matBound_one_of_sub_one hConjInvSubOne (by rw [h3a]; exact hn3.2)
  have hqMemG : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have hConjMemG : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem hMem112) hqMemG) hMem112
  have hConjMemNorm : t⁻¹ * q * t ∈ ProductExpansionNormBounds L l := show _ ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ from
    mem_width_of_bounds hConjMemG hConjBound hConjInvBound hConjSubOne hConjInvSubOne
  have hAdInvZero : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := mulVec_e1_of_fixed d ((mem_range_iff_mulVec_fixed d).1 hyV)
    rw [mulVec_mulVec, ← t_inv_commute_ad_h_prime d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), ad_hPrime_mul_e1_eq_zero d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    exp_commute_of_ad_commute (show Commute (ad L ℚ_[l] d.h') _ from ad_commute_of_ad_mulVec_eq_zero hAdInvZero).symm hQ
  have hInvSpec : ExponentVector L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [hConjEq]; exact hDoubleBound
  have hAdNegInvZero : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, hAdInvZero, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    exp_commute_of_ad_commute (show Commute (ad L ℚ_[l] d.h') _ from ad_commute_of_ad_mulVec_eq_zero hAdNegInvZero).symm hInvSpec
  have hConjMemSet : t⁻¹ * q * t ∈ filtrationApproxSubgroup L (padicVal l) d.h' ((l : ℝ) ^ a)⁻¹ := mem_filtrationGroup_of_bounds hConjBound hConjInvBound
    (fun i x hx s hs hxs => ⟨_, mulVec_mem_lower_of_commute c1.eq i hx, by simpa using hConjBound.mul_vec_eq_of_cm_fixed_torsion hxs zero_le_one hs,
      by rw [sub_self]; exact vecBound_zero (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, mulVec_mem_lower_of_commute c2.eq i hx, by simpa using hConjInvBound.mul_vec_eq_of_cm_fixed_torsion hxs zero_le_one hs,
      by rw [sub_self]; exact vecBound_zero (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨hConjMemNorm, hConjMemSet⟩

end Main3

section Defs2
variable {R : Type} [Ring R]
theorem block_unit_left_mul_inv {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem block_inv_mul_eq {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem block_commute_unipotent {u k e : R} (hu1 : e * u = u * e) (hComm14 : (1 - e) * k = k * (1 - e)) (hLeft15 : (1 - e) * u = 1 - e)
    (hRight12 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + hComm14 * u + k * hLeft15 - hRight12 * k - hComm14
theorem block_mul_compl_idem {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end Defs2

section Setup4
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem t0_inv_t_commute_ad_h_prime : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨hMem112, hConj13⟩ := t_mem_G_fixes_hPrime d
  obtain ⟨⟨hComm17, -⟩, -, -⟩ := mem_G_preserves_and_centralizes hMem112
  have hCommTAdH : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [hComm17, hConj13]
  have hCommAd : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := t_inv_commute_ad_h_prime d
  have hCommTZeroAdH := torus_commute_of_commute_ad d (M := ad L ℚ_[l] d.h') (ad_x_commute_ad_hPrime d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact hCommTZeroAdH.2.mul_left hCommTAdH
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact hCommAd.mul_left hCommTZeroAdH.1

theorem conj_list_prod (s : List (padicGL n l)) (x : padicGL n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem unipotentProduct_mono2 {c' : ℕ} {V : Submodule ℚ_[l] (Vec2 n ℚ_[l])} {h : Vec2 n ℚ_[l]} {r r' : ℝ} {u : padicGL n l}
    (hu : UniformResiduesBelowDepth L (padicVal l) c' V h r u) (hr : r ≤ r') : UniformResiduesBelowDepth L (padicVal l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, vecBound_mono2 hyr hr, hex⟩⟩

end Setup4

section Comparison4
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem conj_block_bounds {C : ℕ} (hC : 4 ≤ C) {κ Y : padicGL n l} (hParamBound9 : κ ∈ filtrationApproxSubgroup L (padicVal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (hClose7 : RationalPeriodMap (padicVal l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    RationalPeriodMap (padicVal l) 1 Y.1 ∧ RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → logT (padicVal l) s x → ∃ y ∈ lo L d.h' i, logT (padicVal l) s y ∧
      logT (padicVal l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have hlPos7 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := one_le_prime_pow2 (l := l) β
  have hNonneg6 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.rowSchedule.2.2.2.1
  have hmi := d.rowSchedule.2.2.2.2
  have hClose6 : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β) (1 - d.e₁) := matBound_sub (matBound_mono entryBound_one hb1) d.rowSchedule.2.2.1
  have hAbs : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hlPos7 _))
  have hYSubOne : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have hPowCubeLe : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos hlPos7 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ one_le_prime_real (by nlinarith)
  have hYBound2 : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [hYSubOne]; exact (hmi.mul (hClose6.mul hClose7 hNonneg6 (abs_nonneg _)) hNonneg6 (by positivity)).mul hm (by positivity) hNonneg6
  have h3 := pow_ratio_le_norm_three d 3 C (by omega)
  have hCoeffLe : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [hAbs]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have hYSubOneBound : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact matBound_mono hYBound2 hCoeffLe
  have hYUnitBound : RationalPeriodMap (padicVal l) 1 Y.1 := matBound_one_of_sub_one hYSubOneBound (by rw [h3a]; exact (norm_three_bounds (l := l)).2)
  refine ⟨hYUnitBound, hYSubOneBound, fun i x hx s hs hxs => ?_⟩
  obtain ⟨hCommLeft, hCommRight⟩ := t0_inv_t_commute_ad_h_prime d
  have hMaxBound := mulVec_mem_lower_of_commute hCommLeft.eq i hx
  obtain ⟨y₁, hy₁, -, hy1Spec⟩ := flagApprox_mem_spec hParamBound9 i _ hMaxBound ((l : ℝ) ^ β * s) (mul_nonneg hNonneg6 hs) (hm.mul_vec_eq_of_cm_fixed_torsion hxs hNonneg6 hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have hCommAdProj : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    mulVec_mem_lower_of_commute hCommRight.eq i (Submodule.add_mem _ (mulVec_mem_lower_of_commute ce i hMaxBound) (mulVec_mem_lower_of_commute hCommAdProj i hy₁))
  have hYDiff : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have hEstimate := hmi.mul_vec_eq_of_cm_fixed_torsion (hClose6.mul_vec_eq_of_cm_fixed_torsion hy1Spec hNonneg6 (mul_nonneg (abs_nonneg _) (mul_nonneg hNonneg6 hs))) hNonneg6
    (mul_nonneg hNonneg6 (mul_nonneg (abs_nonneg _) (mul_nonneg hNonneg6 hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hlPos7 _))
  have hAbsInvEq : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hlPos7 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [hAbsInvEq, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right hPowCubeLe (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← hYDiff] at hEstimate
  exact exists_close_bounded_vector hYUnitBound hs hxs hy₀ (vecBound_mono2 hEstimate hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_real)) (abs_nonneg _)

end Comparison4

section Final2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem exists_m1_of_small_centralizer {g : padicGL n l} (hMem114 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (hComm16 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : RationalPeriodMap (padicVal l) ε (g.1 - 1)) (h2 : RationalPeriodMap (padicVal l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : padicGL n l, m₁ ∈ ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨hUnitLeft, hUpper24⟩, hMem113, hBoundRight⟩ := mem_G_preserves_and_centralizes hMem114
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := hMem113 _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := hBoundRight _ d.cut.1
  let m₁ : padicGL n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), block_unit_mul_inv_eq_one (Units.mul_inv g) c2 he,
    block_unit_mul_inv_eq_one (Units.inv_mul g) c1 he⟩
  have hOneSubMemCenter : (1 - d.e₁) ∈ lieCenter L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have hPreservesAd : harm L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, PureShimura2.L.ad_add, ← mulVec_mulVec, hUnitLeft.ad_mulVec_eq_conj (Units.mul_inv g), ad_center_mulVec d.cut.1, ad_center_mulVec hOneSubMemCenter]
      simp only [mul_assoc]
    rw [hx]
    exact block_unit_conj_mul (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have hInvHomogeneous : harm L m₁⁻¹.1 := hPreservesAd.inv2 (Units.mul_inv m₁)
  have hcz : ∀ z ∈ lieCenter L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    commute_block_unit (hMem113 z hz) (lieCenter_commute (killing_det_ne_zero6 d) hz d.cut.1)
  have hCenterCommutesInv : ∀ z ∈ lieCenter L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    commute_block_unit (hBoundRight z hz) (lieCenter_commute (killing_det_ne_zero6 d) hz d.cut.1)
  have hm1MemG : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨hPreservesAd, hInvHomogeneous⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 hCenterCommutesInv⟩⟩
  have hNonneg6 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hClose6 := d.rowSchedule.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have hInvSubOne : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have hSubOneBound : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact matBound_mono (h1.mul hClose6 hε0 hNonneg6) hε
  have hInvSubOneBound : RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [hInvSubOne, h3a]; exact matBound_mono (h2.mul hClose6 hε0 hNonneg6) hε
  have hThreeNorm := (norm_three_bounds (l := l)).2
  have hm1Mem : m₁ ∈ ProductExpansionNormBounds L l := show _ ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ from
    mem_width_of_bounds hm1MemG (matBound_one_of_sub_one hSubOneBound (by rw [h3a]; exact hThreeNorm)) (matBound_one_of_sub_one hInvSubOneBound (by rw [h3a]; exact hThreeNorm)) hSubOneBound hInvSubOneBound
  have hMulProjEq : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := block_mul_compl_idem he
  have hProjFixes : d.e₁ *ᵥ d.h = d.h := mulVec_e1_of_fixed d d.ty.1.mem.1
  have hInvFixes2 : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ vecStabilizer d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, hProjFixes, hgh, sub_mulVec, one_mulVec, hProjFixes, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, hProjFixes, hInvFixes2, sub_mulVec, one_mulVec, hProjFixes, sub_self, add_zero]⟩
  have hδ : m₁ ∈ genericFiberMap {δ.1} := (d.ww.2.2 m₁ hm1MemG).1 hMulProjEq hfx
  have hwG := (mem_G_preserves_and_centralizes d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have hwgComm : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, hComm16, Units.val_mul]
  have hCommInv2 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, hComm16, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := commute_block_unit hwgComm hwe
  have hwInvComm : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := commute_block_unit hCommInv2 hwe
  have hDeltaAux := centralizer_commute hδ
  have hm1Centralizer : m₁ ∈ genericFiberMap {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact hDeltaAux.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact hDeltaAux.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hwInvComm⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨hm1Mem, hm1Centralizer⟩, rfl⟩

end Final2

theorem bounded_quotient_family_of_inputs2 (hBase53 : factorization3) (hU : UnipotentWordTranslation) (hE : NilpotentExpEstimates) (hG : GoodReductionBound2) : boundedQuotientFamily := by
  intro c
  obtain ⟨exponentG, hCF⟩ := hBase53 c
  obtain ⟨routeSlots, hCU⟩ := hU c
  obtain ⟨exponentE, hCE⟩ := hE c
  obtain ⟨depth9, hCG⟩ := hG c
  refine ⟨2 * (exponentE + depth9 + exponentG + routeSlots + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (padicVal l) _ d.ok.1
  have hU' := hCU n L ℚ_[l] (padicVal l) _ d.ok.1
  have hCEApp := hCE n L ℚ_[l] (padicVal l) _ d.ok.1
  have hg : BoundedWeightProjectors L l β depth9 c := hCG n L ℚ_[l] (padicVal l) _ d.ok.1
  intro k hk
  have hlPos7 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLtL : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow2 β
  have hNonneg6 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hLPowCPos : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hlPos7 _
  obtain ⟨hkBound, hkAux, -, hKPos, hkRest⟩ := mem_P_properties d hk
  obtain ⟨hkLeG, hkSpec, hki⟩ := congruence_mem_props hkBound
  obtain ⟨hInvAbsLeOne, hSpecK⟩ := mem_width_bounds hkBound
  obtain ⟨⟨hkPowLeTwoH, hPowLe⟩, hCommK, hCommKInv⟩ := mem_G_preserves_and_centralizes hkLeG
  have hce := centralizer_commute hkAux
  have heCommKInv : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hWKComm : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have hBridge : logT (padicVal l) ((l : ℝ) ^ β) d.h := d.rowSchedule.1 d.h (by simp)
  have hHMem : d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_mulVec_fixed d).2 d.ty.1.mem.1
  have hz := d.ty.1.isBounded_iff2.1
  have hAbs : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 hLPowCPos)
  have hz2 : residualTerm2 L c (k⁻¹.1 *ᵥ d.h) := weightsBounded_aut_mulVec (g := k⁻¹) hPowLe hz
  have hKInvHMem : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_mulVec_fixed d).2 (by
    rw [mulVec_mulVec, heCommKInv, ← mulVec_mulVec, d.ty.1.mem.1])
  have hKKInvH : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hDiffBound : logT (padicVal l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := hSpecK.mul_vec_eq_of_cm_fixed_torsion hBridge (abs_nonneg _) hNonneg6
    rw [hAbs, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ hLPowCPos (pow_le_pow_right₀ one_le_prime_real (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have hScaleLe : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left hNonneg6 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_real))
  have hPowLeC : ((l : ℝ) ^ β) ^ exponentG ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_prime_real (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have hProdLtOne : ((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hlPos7 _), one_mul]
    exact hPowLeC.trans_lt (pow_lt_pow_right₀ hOneLtL (by have := d.ok.2; omega))
  have hPerI : ∀ i, IsBoundedApproximation (padicVal l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := mulVec_mem_lo_of_aut hkPowLeTwoH (Submodule.mem_inf.1 hx).2; rwa [hKKInvH] at this
      obtain ⟨y, hy, hyAux, hySpec⟩ := flagApprox_mem_spec (inv_mem hKPos) i _ hkx s hs (by simpa using hkSpec.mul_vec_eq_of_cm_fixed_torsion hxs zero_le_one hs)
      refine ⟨y, hy, hyAux, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at hySpec; exact hySpec
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(mem_range_iff_mulVec_fixed d).2 ?_, mulVec_mem_lo_of_aut hPowLe hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, heCommKInv, ← mulVec_mulVec, (mem_range_iff_mulVec_fixed d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', hUSpec⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz hBridge (range_isLieSub d) hHMem hr0 hrs hScaleLe).1
    (range_centerless d) hz2 hKInvHMem hDiffBound hProdLtOne hPerI

  have hProdLe : ((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := hProdLtOne.le.trans hb1
  have hProdNonneg : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hProdNonnegAlt : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ exponentG * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have hProdLeAlt : ((l : ℝ) ^ β) ^ exponentG * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hNonneg6 (by rw [mul_inv_le_iff₀ hLPowCPos, one_mul]; exact hPowLeC)
  have hNegBridge : logT (padicVal l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using hBridge i
  have hUMem := (hU' _ d.h _ hz hBridge (range_isLieSub d) hHMem hProdNonneg hProdLe).2 u hu
  have hUPrimeMem := (hU' _ (-d.h) _ (weightsBounded_neg2 hz) hNegBridge (range_isLieSub d) (neg_mem hHMem) hProdNonnegAlt hProdLeAlt).2 u' hu'
  have hUInvMem := (hU' _ d.h _ hz hBridge (range_isLieSub d) hHMem hProdNonneg hProdLe).2 u⁻¹ hUMem.2.2.1
  have hUPrimeInvMem := (hU' _ (-d.h) _ (weightsBounded_neg2 hz) hNegBridge (range_isLieSub d) (neg_mem hHMem) hProdNonnegAlt hProdLeAlt).2 u'⁻¹ hUPrimeMem.2.2.1
  have huG : u ∈ G L ℚ_[l] := hCEApp.1 hUMem.1
  have hUPrimeG : u' ∈ G L ℚ_[l] := hCEApp.1 hUPrimeMem.1
  have hMem114 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem hkLeG huG) hUPrimeG
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← hUSpec, hKKInvH]
  have hwk : w * k = k * w := Units.ext (by simpa using hWKComm)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [commute_w_of_unipotentProduct d hCEApp.2.1 hu]; group
  have hComm15 : k * u * (w * u') = k * u * u' * w := by rw [commute_w_of_unipotentProduct d hCEApp.2.1 hu']; group
  have hComm16 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans hComm15)
  have hLeNormThree : ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := pow_ratio_le_norm_three d (routeSlots + exponentG + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have hScaleLeOne : ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (hLeNormThree.trans (norm_three_bounds (l := l)).2)
  have hPowProdLe : ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ hLPowCPos (pow_le_pow_right₀ one_le_prime_real (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ exponentG * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ exponentG * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have hAbsInvLe : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [hAbs]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matBound_mono hUMem.2.1 hPowProdLe
  have hUPrimePeriod : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := hUPrimeMem.2.1; rw [hε2] at this; exact this
  have hInvPeriod := matBound_mono hInvAbsLeOne hAbsInvLe
  have hku : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matBound_mul_sub_one hkSpec hu1 hInvPeriod hε0 hε0
  have hg1 : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matBound_mul_sub_one (matBound_one_of_sub_one hku hScaleLeOne) hUPrimePeriod hku hε0 hε0
  have hv1 : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := hUPrimeInvMem.2.1; rw [hε2] at this; exact this
  have hUPeriod := matBound_mono hUInvMem.2.1 hPowProdLe
  have hKSpecPeriod := matBound_mono hSpecK hAbsInvLe
  have hvu : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matBound_mul_sub_one (matBound_one_of_sub_one hv1 hScaleLeOne) hUPeriod hv1 hε0 hε0
  have hInvProdPeriod : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matBound_mul_sub_one (matBound_one_of_sub_one hvu hScaleLeOne) hKSpecPeriod hvu hε0 hε0
  obtain ⟨m₁, hm₁, hM1Spec⟩ := exists_m1_of_small_centralizer d hMem114 hgh hComm16 hε0 hg1 hInvProdPeriod hLeNormThree
  have hProdLeHalf : ((l : ℝ) ^ β) ^ exponentG * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (exponentG + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (exponentG + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_real (by
        calc C / 2 * β + β * (exponentG + 1) = (C / 2 + (exponentG + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (exponentG + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ hLPowCPos, le_inv_mul_iff₀ (pow_pos hlPos7 _)]; exact key
  have hUPrimeInv := unipotentProduct_mono2 hUPrimeMem.2.2.1 hProdLeHalf

  obtain ⟨hMem112, -⟩ := t_mem_G_fixes_hPrime d
  have hMem113 := (mem_G_preserves_and_centralizes hMem114).2.1
  have hComm14 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCommK _ d.cut.1]
  have hCutCommKInv : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCommKInv _ d.cut.1]
  have hLeft15 := (unipotentProduct_fixes_compl_e1 d hu).2
  have hUPrimeCut := unipotentProduct_fixes_compl_e1 d hu'
  have hCutProdEq : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, hComm14, mul_assoc k.1, hLeft15, mul_assoc, hUPrimeCut.2]
  obtain ⟨k₂, hK2Val, hK2InvVal⟩ : ∃ k₂ : padicGL n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, block_unit_left_mul_inv (Units.mul_inv k) (hCommK _ d.cut.1) d.cut.2.1, block_unit_left_mul_inv (Units.inv_mul k) (hCommKInv _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have hM1InvEq : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, hM1Spec, hK2Val]; exact block_inv_mul_eq (Units.inv_mul _) (hMem113 _ d.cut.1) hCutProdEq)
  have hK2Comm : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, hK2Val]
    exact block_commute_unipotent ((mem_G_preserves_and_centralizes hUPrimeG).2.1 _ d.cut.1) hComm14 hUPrimeCut.2 hUPrimeCut.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [hM1InvEq, ← hK2Comm, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hCutX := (torus_commute_of_commute_ad d (d.cut.1 d.x)).1
  have hT0Spec := (torus_fixes_complement_e1 d).1
  have hCutT0 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left hCutX.symm).eq.trans hT0Spec
  have hConjFix : ∀ κ : SquareMatrix n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ hKappaComm => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, hCutX.eq, hT0Spec]
    have hMulT0 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, hKappaComm, mul_assoc, hCutT0]
    have hConjT0 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, hMulT0, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [hConjT0]
  have hConjK2 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, hK2Val]; exact hConjFix _ hComm14
  have hConjK2Inv : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, hK2InvVal]
    exact hConjFix _ hCutCommKInv
  have A1 := conj_block_bounds d (C := C) (by omega) hkRest hInvAbsLeOne hConjK2
  have A2 := conj_block_bounds d (C := C) (by omega) (κ := k⁻¹) (inv_mem hkRest) hSpecK hConjK2Inv
  have hM1G : m₁ ∈ G L ℚ_[l] := (congruence_mem_props (Subgroup.mem_inf.1 hm₁).1).1
  have hK2G : k₂ ∈ G L ℚ_[l] := hM1InvEq ▸ mul_mem (inv_mem hM1G) hMem114
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ from
      mem_width_of_bounds (mul_mem (mul_mem (inv_mem hMem112) hK2G) hMem112) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     mem_filtrationGroup_of_bounds A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, hsSpec⟩ := hUMem.2.2.1
    rw [hs, conj_list_prod]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := hsSpec q hq
    exact conj_exp_mem_K_prime d (by omega) hg hCEApp.1 hCEApp.2.1 hCEApp.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, hUPrimeInv, ?_⟩
  rw [hX]; exact mul_mem hA hB

end PureShimura2.PadicLevelBounds
