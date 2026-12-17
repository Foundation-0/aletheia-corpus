/- Reading edition
Defines isBinaryPowRestriction on StackedTensor, proving wordTensor closure, scaling,
and compact Flat covers under HasSpreadGain. For wordTensor, gives exponential bounds
from HasSequentialBound and ControlledApprox from congruence and valuation drop.
-/

module

public import P.Auxiliary.I.IntegralGridTensorApproximation
public import P.Auxiliary.S.SigmaTensorModularApproximation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SigmaTensorApproximation
variable {V : Type} {Input2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)]

abbrev StackedTensor (Input2 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : GridBoundary V m, Fin ν → Input2 s.1.2 × Wo s.1.2) → ℚ

abbrev stackedPositions (y : V → EuclideanPlane) (m : ℕ) (s : GridBoundary V m) : EuclideanPlane := gridLabel y s.1

def isBinaryPowRestriction (T : (∀ v, Input2 v × Wo v) → ℚ) (m R ν : ℕ) (a : StackedTensor Input2 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((gridFamily T m R).tensorPow ν).weightedContraction u θ

variable {T : (∀ v, Input2 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def flattenFinEquiv (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem wordProduct_isBinaryPowRestriction {a : ι → StackedTensor Input2 Wo m ν} (h : ∀ i, isBinaryPowRestriction T m R ν (a i)) (w : Fin n → ι) :
    isBinaryPowRestriction T m R (n * ν) fun x => wordTensor a w fun s => flattenFinEquiv _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hThetaNew, h'⟩ := (gridFamily T m R).exists_weightedContraction_tensorPow_eq_prod n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', hThetaNew, funext fun x => ?_⟩
  rw [h', wordTensor]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem isBinaryPowRestriction.exists_nonzero_mul_degree {a : StackedTensor Input2 Wo m ν} (h : isBinaryPowRestriction T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : StackedTensor Input2 Wo m (n * ν), isBinaryPowRestriction T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : GridBoundary V m → EuclideanPlane), G.val (mkLabeled a' p) = n * G.val (mkLabeled a p) := by
  have e : Equivalent (fun x => wordTensor (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => flattenFinEquiv _ n ν (x s))
      (tensorPow n a) := Equivalent.of_equiv3 (fun _ => flattenFinEquiv _ n ν) fun _ => rfl
  exact ⟨_, wordProduct_isBinaryPowRestriction (fun _ => h) _, e.2.toRatRestricts.ne_zero_of_ne_zero (tensorPow_ne_zero h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem exists_finite_cover [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (hSpreadGain : ∀ G ∈ K, HasSpreadGain G T y c) (hs : ∀ G ∈ K, s < G.val (mkLabeled T y)) (m : ℕ) :
    ∃ (r nu0 : ℕ), 0 < nu0 ∧ ∀ ν, nu0 ∣ ν → ∃ a : Fin r → StackedTensor Input2 Wo m ν, (∀ i, isBinaryPowRestriction T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (mkLabeled (a i) (stackedPositions y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : StackedTensor Input2 Wo m ν, isBinaryPowRestriction T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (mkLabeled a (stackedPositions y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, hEvalLower⟩ := exists_binary_grid_eval_lower_bound G h0 y (hSpreadGain G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ hEvalLower⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a hBinPow ha hValLower using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (mkLabeled (a G) (stackedPositions y m))})
    (fun G => isOpen_lt continuous_const (Flat.continuous_val2 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, hValLower _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : StackedTensor Input2 Wo m ν', (isBinaryPowRestriction T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (mkLabeled (a G) (stackedPositions y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (mkLabeled a' (stackedPositions y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (hBinPow G).exists_nonzero_mul_degree (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem abs_wordProduct_le_exp {a : ι → StackedTensor Input2 Wo m ν} (ha : ∀ i, isBinaryPowRestriction T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : HasSequentialBound T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(wordTensor a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := wordProduct_isBinaryPowRestriction ha w
  have := grid_pow_transform_abs_le (u := u) hT hR hθ fun s => (flattenFinEquiv _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem exists_controlledApprox_wordProduct (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, Input2 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (mkLabeled Y y) ≤ F.val (mkLabeled T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.halfSupportIntegral (stackedPositions y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → StackedTensor Input2 Wo m ν), (∀ i, isBinaryPowRestriction T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, ControlledApprox F (stackedPositions y m) (wordTensor a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (mkLabeled T y) + Flat.halfSupportIntegral y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exists_grid_pow_integral_approx F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := wordProduct_isBinaryPowRestriction ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : RatRestricts (fun z => A fun s => (flattenFinEquiv _ n ν).symm (z s)) A :=
    RatRestricts.sub' (fun _ => (flattenFinEquiv _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (flattenFinEquiv _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun hNeZero => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (flattenFinEquiv _ n ν).symm (z s)
  · refine (F.val_le_of_ratRestricts res _).trans ((h4 (res.ne_zero_of_ne_zero hNeZero)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end AuxiliaryTheory.PlanarValuation.SigmaTensorApproximation
