/- Reading edition
Shows bounded projective coordinates are monotone in the bound and preserved by
proportionality, tensor sign matrices, bounded linear maps, and locally rigid conditions,
with explicit growth of the bound.
-/

import P.SpecialPoints.B.BoundedHomogeneousImageEquations
import P.SpecialPoints.T.TripleTensorProportionalityBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight Matrix MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem boundedCoords_mono (h : HasBoundedProjectiveCoords R a) (l : R ≤ R') : HasBoundedProjectiveCoords R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => alg_bound_mono (u.2 i) l⟩⟩
theorem boundedCoords_of_proportional (h : HasBoundedProjectiveCoords R a) (p : NonzeroScalarProportional a a') : HasBoundedProjectiveCoords R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨dominanceTransferBound p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem signMatrix_proportional (h : NonzeroScalarProportional a a') (k : NonzeroScalarProportional b b') (l : NonzeroScalarProportional c c') : NonzeroScalarProportional (signMatrix a b c) (signMatrix a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [signMatrix, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem boundedCoords_signMatrix (g : ScaleAtLeast65536 R) (n : signMatrix a b c ≠ 0) (h : HasBoundedProjectiveCoords R a) (k : HasBoundedProjectiveCoords R b) (l : HasBoundedProjectiveCoords R c) : HasBoundedProjectiveCoords (A 1 R) (signMatrix a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := bounded_prod3 (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine alg_bound_mono ((congrArg _ ?_).mp this) (iterate_le_A_one_of_large g)
  simp only [signMatrix, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem vanishing_of_proportional_point {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : NonzeroScalarProportional (s y) a) : InZariskiClosure X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [eval_smul_of_homogeneous10 h, v y hy, mul_zero]
theorem exists_unique_normalized (n : a ≠ 0) : ∃ i p, NonzeroScalarProportional a p ∧ p i = 1 ∧ ∀ q, NonzeroScalarProportional a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem boundedCoords_of_local_rigidity (iso : LinearDescentOfTrivialTorsionFiber) {T : (κ × κ' × κ' → ℂ) → Prop} (d : coeffBound2 R T) (a0 : a ≠ 0) (exists_injective_family_of_distinct_fibers : b ≠ 0) (h : ∀ p₁ p, NonzeroScalarProportional a p₁ → NonzeroScalarProportional b p →
    T (signMatrix p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (signMatrix q.1 q.2 q.2) → NonzeroScalarProportional a q.1 ∧ NonzeroScalarProportional b q.2) : HasBoundedProjectiveCoords (A 16 R) b := by
  obtain ⟨⟨i, p₁, qFirst, e1, u1⟩, j, p, q, e, u⟩ := And.intro (exists_unique_normalized a0) (exists_unique_normalized exists_injective_family_of_distinct_fibers)
  have : levelPowerOperator (hFrame7 g) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 g) d).comp
  have k : coeffBound2 (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := predicate_bound_ack_six g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.le_ack_iterate2 1 R)) (le_ack_six_of_scale_bound g _) k ⟨e1, e, (h _ _ qFirst q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ qFirst q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact boundedCoords_of_proportional ⟨dominanceTransferBound q exists_injective_family_of_distinct_fibers, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (hOrderAux q)
theorem exists_bounded_linear_relation {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, HasBoundedProjectiveCoords R (z y) ∧ HasBoundedProjectiveCoords R (z' y)) {L : Matrix κ κ' ℂ} (hLPos10 : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ hasBoundedCoords ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 haStep using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : levelPowerOperator (hFrame7 g) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, smallCols ℂ (hFrame7 g) (x y) 0 := fun y => ⟨fun i => hx y ▸ haStep y i.1⟩
  have : ∀ y, smallCols ℂ (hFrame7 g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : coeffBound2 (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := predicate_bound_ack_six g
  have c1 : lexKey ℂ Unit ≤ A 1 R := le_ack_six_of_scale_bound g _
  have c2 : lexKey ℂ (Matrix κ κ' ℂ) ≤ A 1 R := le_ack_six_of_scale_bound g _
  have hAOne : ScaleAtLeast65536 (A 1 R) := g.trans (P.le_ack_iterate2 1 R)
  have l := P.le_ack_iterate2 2 (A 1 R)
  obtain ⟨L', ⟨l1, hLSecond⟩, hLConclusion⟩ := (everyAtom.complex_fiber_witnesses _ _ _ hAOne c1 c2 _ k () () L ⟨hLPos10, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, everyAtom.coordinate_height_transfer.1 _ _ _ (hAOne.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) hLConclusion, fun y hy i j => ?_⟩
  have := hLSecond ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem boundedCoords_mulVec {L : Matrix κ κ' ℂ} (l : hasBoundedCoords ℂ R L) (h : HasBoundedProjectiveCoords R b) (z : L *ᵥ b ≠ 0) : HasBoundedProjectiveCoords (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : levelPowerOperator (hFrame7 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : smallCols ℂ (hFrame7 g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : smallCols ℂ (hFrame7 g) L 0 := ⟨l⟩
  have k : hasBoundedCoords ℂ ((hFrame7 g).affineLineGrading 9) (L *ᵥ x) := degreeBlock _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => alg_bound_mono (k (i, ())) (double_ack_level_le_ack_six g 9)⟩

end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
