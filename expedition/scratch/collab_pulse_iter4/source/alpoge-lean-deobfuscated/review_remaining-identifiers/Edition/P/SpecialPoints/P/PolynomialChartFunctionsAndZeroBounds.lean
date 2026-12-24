/- Reading edition
Defines functions given by bounded degree polynomials, proves closure and determinant
rules, bounds linearly independent families by (d+1)^N, and assembles analytic composition
vanishing estimates into a zero bound.
-/

import P.SpecialPoints.Z.ZilberPinkIntermediateStatements
import P.PureShimura.B.BoundedVectorWronskianComparison
import P.PureShimura.W.WeakSpecialOrbitInvolutions
import P.PureShimura.C.ChartTranslationJacobianIdentity

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.Z.PolynomialChartFunctions
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2 PureShimura2.H PureShimura2.Z PureShimura2.Z.wittDen
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def isChartPlace (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem isChartPlace.const (a : ℂ) : isChartPlace (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem isChartPlace.coord3 (j : Fin N) : isChartPlace 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem isChartPlace.mono (h : isChartPlace d f) (l : d ≤ d') : isChartPlace d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem isChartPlace.add : isChartPlace d f → isChartPlace d g → isChartPlace d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem isChartPlace.mul : isChartPlace d f → isChartPlace d' g → isChartPlace (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem isChartPlace.sum2 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, isChartPlace d (f j)) : isChartPlace d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem isChartPlace.abelianProd {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, isChartPlace d (f j)) :
    isChartPlace (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def termModel (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, isChartPlace d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem termModel.const (a : Matrix κ κ ℂ) : termModel (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem termModel.add (h : termModel d M) (h' : termModel d M') : termModel d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem termModel.mul (h : termModel d M) (h' : termModel d' M') : termModel (d + d') fun v => M v * M' v := fun i j => .sum2 _ fun k => (h i k).mul (h' k j)
theorem termModel.det (h : termModel d M) : isChartPlace (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .sum2 _ fun σ => ((isChartPlace.const (d := 0) _).mul (.abelianProd _ fun k => h (σ k) k)).mono (zero_add _).le
theorem isChartPlace.mem_hom_iff_intertwines (h : isChartPlace d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem independent_compositions_card_le {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, isChartPlace d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.mem_hom_iff_intertwines c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem le_ack2 {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
  have k : 2 * (x + 2) ^ 2 + 2 ≤ 2 ^ (x + 1 + 3) := by
    clear h
    induction x with
    | zero => norm_num
    | succ x ih => rw [show 2 ^ (x + 1 + 1 + 3) = 2 ^ (x + 1 + 3) * 2 from pow_succ _ _]; generalize 2 ^ (x + 1 + 3) = y at ih; nlinarith [Nat.zero_le (x * x)]
  refine (((ack_ack_lt_ack_max_add_two 3 3 (x + 1)).le.trans (ack_succ_right_le_ack_succ_left 5 x)).trans' ?_)
  have := Nat.pow_le_pow_right two_pos k
  have p : 0 < 2 ^ (2 * (x + 2) ^ 2) := by positivity
  have q : 0 < (x + 2) ^ 2 := by positivity
  rw [pow_add] at this
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)]
  omega
end

theorem coordinate_dim_le {D : Datum2} (c : ThetaCoordinateChange D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem matrix_point_map_polynomial_in_coords {D : Datum2} (c : ThetaCoordinateChange D) (g : SquareMatrix D.n ℂ) : ∃ f, isChartPlace (D.n * 2) f ∧ ∀ y ∈ D.X, D.idx5 g y = f (c.cd y) := by
  have a : termModel 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .sum2 _ fun k => isChartPlace.mul (d := 1) (d' := 0) (.sum2 _ fun l => isChartPlace.mul (d := 0) (d' := 1) (.const _) (.coord3 l)) (.const _)
  have b : termModel 2 fun v => D.e2 (c.B *ᵥ v) := ((termModel.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact isChartPlace.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((termModel.const (d := 0) (D.bracket2 D.y₀ * g)).mul b).mul (termModel.const (d := 0) (D.bracket2 D.y₀))).add
    (.const (1 - D.bracket2 D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem independent_matrix_functions_card_le {D : Datum2} (c : ThetaCoordinateChange D) {W : Set (Vec2 D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → SquareMatrix D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.idx5 (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.idx5 (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.idx5 (g a) x).symm.trans (congrFun z _))
  have n := coordinate_dim_le c
  refine le_ack2 ((independent_compositions_card_le (fun x : W => c.cd x) l fun a => (matrix_point_map_polynomial_in_coords c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem recursive_bound_le_four_pow_mul (N i : ℕ) : ∀ b, pre_finiteness_statement_holds N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [pre_finiteness_statement_holds]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [pre_finiteness_statement_holds, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem vanishing_bound_of_analytic_composition (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : smallCols s → Fin s → smallCols s) p (z : smallCols s → smallCols N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : smallCols N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, DerivBounded A i (fun w => z w j - z p j) p x) →
        DerivBounded A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, recursive_bound_le_four_pow_mul N i 1, fun s A p z r B x hA hz hrPos4 r1 hBOne x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ hrPos4.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) hrPos4 r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (weight_polynomial_matrix_bound hK hA hz hrPos4 a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem rowSchedule {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (MultiIndex2 s i) * 2 ≤ A 2 (s + i + n) := by
  refine (le_ack2 ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (MultiIndex2 s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : Datum2} {U y₁ y₂} (h : D.TorsionMatrixCompatibility U y₁) (m : y₂ ∈ D.subspaceSlice U y₁) : D.TorsionMatrixCompatibility U y₂ ∧ D.subspaceSlice U y₁ = D.subspaceSlice U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.ad_add, add_mulVec]
    exact add_mem (L.realSpan_isSub h.2.1 _ m.2 _ (L.cast_mem_realSpan e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (project2 U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem zero_estimate_assembly (cn : ProjectiveThetaImageInvariance) : LocalWronskianOrbitBounds := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := exists_poly_chart_representation c
  obtain ⟨ρ, g, g1, g2⟩ := exists_independent_spanning_family4 c (W := D.subspaceSlice U y₀) fun _ => And.left
  refine ⟨ρ, independent_matrix_functions_card_le c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, hMoveEq⟩ := move hU₀ m₁
  rw [hMoveEq] at g1 g2 ⊢
  have hSizeArithmetic := Lattice5.chart_translation_jacobian
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, hIndexSpec⟩ := vanishing_bound_of_analytic_composition i c.N
  have pa : ∀ (P : Poly2 c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, hrPos4, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, hBOne, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have hBLeTwoPowMulB : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := rowSchedule (coordinate_dim_le c) hn (s := s)
  generalize hk : Fintype.card (MultiIndex2 s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / blockMinGram D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, hTAdmissible, tt, rfl, hMidSpec⟩ := Lattice5.mid D U y₁ hU y hy
  refine ⟨t, hTAdmissible, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (Lattice5.map_ofReal hTAdmissible.1) x hx _ (Lattice5.movesTo_map_ofReal hTAdmissible hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : SquareMatrix ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, Lattice5.map_ofReal_mul_eq_one2 tt, mul_one, hM a _ (hMidSpec x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have hDetNormSq : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨hCoordLeft, -, hCoordRight⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (Lattice5.map_ofReal_mul_eq_one2 tt), Lattice5.map_ofReal_mul_eq_one2 tt, mul_one] at hCoordRight
  have hRhoNeZero : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => hCoordLeft (h y₁ ⟨hU.1, by simp⟩)
  have hDom := e ▸ (c.bij.2 _ hy.1).1
  have hCompAnalytic := (hSizeArithmetic D c t hTAdmissible _ hDom).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have hEventuallyMemDom := hz.continuousAt.eventually (c.op.1.mem_nhds hDom)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.idx5 (t.map ofReal) y₁ = κ at hCoordLeft hCoordRight
  obtain ⟨G, hGInl, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → smallCols c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have hGAnalyticAndBounded : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact hGInl a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans hBLeTwoPowMulB⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (hSizeArithmetic D c t hTAdmissible v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (hTAdmissible.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hCoordLeft), ← hκ, q0 _ hU.1]
    exact linear_combination_not_torsion (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at hGAnalyticAndBounded hj
  have := wronskian_norm_le_of_relation (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := combinedEvalFamily c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp hCompAnalytic).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self hCoordLeft]) (fun μ => by
      rw [combinedEvalFamily]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (hEventuallyMemDom.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((hGAnalyticAndBounded (σ μ) _ (mem_ball_self hrPos4)).1.comp_of_eq hCompAnalytic rfl :)) ((ev.and hEventuallyMemDom).mono fun u m μ => by
      have a1 := hMidSpec _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [combinedEvalFamily, Fintype.sum_sum_type]
      simp only [hGInl, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (hIndexSpec s A w _ r _ x hA hCompAnalytic hrPos4 r1 (hBLeTwoPowMulB.trans' hBOne) x1) _ (fun v m => (hGAnalyticAndBounded _ v m).1)
        (fun v m => (hGAnalyticAndBounded _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this hDetNormSq hCoordRight (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 hCoordLeft) hRhoNeZero

end PureShimuraBounds2.Z.PolynomialChartFunctions
