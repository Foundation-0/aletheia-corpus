/- Reading edition
Develops Cartan subalgebra calculus for weighted integral Lie lattices, including diagonal
adjoint action, coweight vectors, and surjective intertwining maps preserving Cartan
subalgebras and weights, plus families of mutually commuting sl2 triples.
-/

import P.PureShimura.N.NilpotentAdjointAndWeylMonomials
import P.PureShimura.G.GaloisTwistedSplitGadgets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2 AdmissibleRing)
variable {n N l l₀ : ℕ}

section
variable {L : LieLattice2 n} {π : SquareMatrix n ℂ} {x : Vec2 n ℂ}
def IsCompatibleDerivation (L : LieLattice2 n) (π : SquareMatrix n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def SupportingConsequences (L : LieLattice2 n) (W : Submodule ℂ (Vec2 n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem IsCompatibleDerivation.r (h : IsCompatibleDerivation L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem IsCompatibleDerivation.ignoreExtra (h : IsCompatibleDerivation L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [bracket_antisymm x, mulVec_neg, h.r, ← bracket_antisymm]
variable (k : (killingMatrix2 L ℂ).det ≠ 0)
include k
theorem eq_zero_of_killing_dotProduct_eq_zero (h : ∀ z, z ⬝ᵥ killingMatrix2 L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem eq_zero_of_ad_bracket_ad_eq_zero (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := eq_zero_of_killing_dotProduct_eq_zero k fun z => (killing_eq_trace_ad_mul _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem IsCompatibleDerivation.topPath (h : IsCompatibleDerivation L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (eq_zero_of_ad_bracket_ad_eq_zero k fun z y => by
  rw [← h.ignoreExtra x y, ← h.r, ← h.r, ← h.ignoreExtra, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem consequence_of_common_and_shared {W : Submodule ℂ (Vec2 n ℂ)} (w : SupportingConsequences L W) : ∃ π, IsCompatibleDerivation L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (killingMatrix2 L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ killingMatrix2 L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have hOrthAux : SupportingConsequences L ((toBilin' (killingMatrix2 L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [bracket_apply, ← neg_eq_zero, ← killing_ad_mulVec_left]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (killingMatrix2 L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', killing_symm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => eq_zero_of_ad_bracket_ad_eq_zero k fun z y => eq_zero_of_killing_dotProduct_eq_zero k fun v => by
      rw [bracket_antisymm x, mulVec_neg, dotProduct_neg, bracket_apply, ← killing_ad_mulVec_left, ← bracket_apply, bracket_antisymm _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (bracket_antisymm x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (killingMatrix2 L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : IsCompatibleDerivation L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← bracket_apply, ← bracket_apply, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (hOrthAux _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => eq_zero_of_ad_bracket_ad_eq_zero k fun z v => ?_⟩
  rw [← d.ignoreExtra, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : WeightedLieData N l} {H₀ : WeightedLieData n l₀} {x x' : Vec2 N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev basisVec3 (i : Fin N) : Vec2 N ℂ := Pi.single i 1
abbrev zeroWeightSpace (H : WeightedLieData N l) := supportedOn2 H ℂ {0}
def diagEntryForm (H : WeightedLieData N l) (i : Fin N) : Vec2 N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (adLinear H.L ℂ)
def FiniteCoords (H : WeightedLieData N l) (ν : Fin l → ℤ) (h : Vec2 N ℂ) : Prop := h ∈ zeroWeightSpace H ∧ ∀ i, diagEntryForm H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem coord_eq_ad_diag : diagEntryForm H i x = ad H.L ℂ x i i := rfl
theorem basis_vec_ne_zero : basisVec3 i ≠ 0 := fun e => by simpa using congrFun e i
theorem ad_eq_diagonal_of_cartan (h : x ∈ zeroWeightSpace H) : ad H.L ℂ x = diagonal (diagEntryForm H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, coord_eq_ad_diag]
  · rw [diagonal_apply_ne _ e, ad_eq_diagonal_of_weight_zero h, diagonal_apply_ne _ e]
theorem bracket_cartan_apply (h : x ∈ zeroWeightSpace H) (v i) : B H.L x v i = diagEntryForm H i x * v i := by rw [bracket_apply, ad_eq_diagonal_of_cartan h, mulVec_diagonal]
theorem bracket_cartan_basis (h : x ∈ zeroWeightSpace H) (i) : B H.L x (basisVec3 i) = diagEntryForm H i x • basisVec3 i := by rw [bracket_apply, ad_eq_diagonal_of_cartan h, SecondAuxIndex.diagonal_mulVec_single2]
theorem select_block_comp {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : selectCoordinateBlock (fun k => selectCoordinateBlock u (V k)) w = selectCoordinateBlock u (w ᵥ* V) := by
  simp only [selectCoordinateBlock, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => SecondAuxIndex.selectCoordinateBlock_zpow (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem exists_factorial_bound2 : IsGoodRing H ℂ ∧ AdmissibleRing H ℂ := let ⟨c, _, h⟩ := σ.std_properties; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem killingMatrix_det_ne_zero : (killingMatrix2 H.L ℂ).det ≠ 0 := (exists_factorial_bound2 σ).1.killingMatrix2.ne_zero
theorem exists_coord_eq_weight_sum (h : x ∈ zeroWeightSpace H) : ∃ t : Fin l → ℂ, ∀ i, diagEntryForm H i x = ∑ k, H.wt i k * t k :=
  (σ.ad_weight_zero_eq_diagonal h).imp fun t e i => by rw [coord_eq_ad_diag, e, degree4, diagonal_apply_eq]; rfl
theorem weight_coord_zero_of_zero_weight (h : x ∈ zeroWeightSpace H) (e : H.wt i = 0) : diagEntryForm H i x = 0 := by obtain ⟨t, u⟩ := exists_coord_eq_weight_sum σ h; simp [u, e]
theorem weight_coord_eq_of_eq_weight (h : x ∈ zeroWeightSpace H) (e : H.wt i = H.wt i') : diagEntryForm H i x = diagEntryForm H i' x := by obtain ⟨t, u⟩ := exists_coord_eq_weight_sum σ h; simp [u, e]
theorem coord_neg_of_weights_sum_zero (h : x ∈ zeroWeightSpace H) (e : H.wt i + H.wt i' = 0) : diagEntryForm H i' x = -diagEntryForm H i x := by
  obtain ⟨t, u⟩ := exists_coord_eq_weight_sum σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem exists_coweight_vector (ν) : ∃ h, FiniteCoords H ν h := by
  obtain ⟨y, e⟩ := (exists_factorial_bound2 σ).1.tripleUltrafilter (ad_degree_commutator (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (exists_factorial_bound2 σ).1.apply_eq_zero_of_ad_mem (e ▸ degree_mem_weightZero _), fun i => by simp [coord_eq_ad_diag, ← e, degree4, dotProduct]⟩
theorem reg2 : ∃ h ∈ zeroWeightSpace H, (∀ a, H.wt a ≠ 0 → diagEntryForm H a h ≠ 0) ∧ ∀ a b, diagEntryForm H a h = diagEntryForm H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (exists_factorial_bound2 σ).1.reg2
  have : ∀ a, diagEntryForm H a h = d a := fun a => by rw [coord_eq_ad_diag, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem cartan_eq_zero_of_simple_coords (h : x ∈ zeroWeightSpace H) (e : ∀ i k, H.wt i = Pi.single k 1 → diagEntryForm H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := exists_coord_eq_weight_sum σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (exists_factorial_bound2 σ).1.inj (by simp [ad_eq_diagonal_of_cartan h, u, this])
theorem cartan_bracket_eq_zero (h : x ∈ zeroWeightSpace H) (h' : x' ∈ zeroWeightSpace H) : B H.L x x' = 0 := funext fun i => (bracket_cartan_apply h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (weight_coord_zero_of_zero_weight σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem mem_cartan_of_centralizes2 (e : ∀ h ∈ zeroWeightSpace H, B H.L h x = 0) : x ∈ zeroWeightSpace H := fun i f => by
  obtain ⟨h, m, a, -⟩ := reg2 σ
  exact (mul_eq_zero.1 ((bracket_cartan_apply m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem exists_weight_vector (h : x ∈ zeroWeightSpace H) (e : ∀ i, ∃ z : ℤ, diagEntryForm H i x = z) : ∃ ν, ∀ i, diagEntryForm H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := exists_coord_eq_weight_sum σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem coweight_injective {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem basis_mem_of_invariant_submodule {W : Submodule ℂ (Vec2 N ℂ)} (w : ∀ h ∈ zeroWeightSpace H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    basisVec3 i ∈ W := by
  obtain ⟨h, c, -, a⟩ := reg2 σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (diagEntryForm H a h - diagEntryForm H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (diagEntryForm H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, bracket_cartan_apply c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (diagEntryForm H i h - diagEntryForm H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => diagEntryForm H b h - diagEntryForm H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : SquareMatrix N ℂ}
theorem IsCompatibleDerivation.exists_fourth_root_of_vanishing (h : IsCompatibleDerivation H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ basisVec3 i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ basisVec3 b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ basisVec3 b ∈ zeroWeightSpace H := mem_cartan_of_centralizes2 σ fun y m => by rw [← h.r, cartan_bracket_eq_zero σ m (single_mem_supportedOn (S := {0}) f), mulVec_zero]
    refine cartan_eq_zero_of_simple_coords σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (basis_vec_ne_zero (i := i))
    rw [← bracket_cartan_basis c, ← h.ignoreExtra, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem IsCompatibleDerivation.mapVector (h : IsCompatibleDerivation H.L π) (e : H.wt i ≠ 0) : π *ᵥ basisVec3 i = π i i • basisVec3 i := SecondAuxIndex.mapVector fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := reg2 σ
  have := congrFun₂ (h y).eq a i
  rw [ad_eq_diagonal_of_cartan m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem root_bracket_eq_coroot {m ν} (c : LocalPowers H i i' m ν) (a : FiniteCoords H ν x) : B H.L (basisVec3 i) (basisVec3 i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((exists_factorial_bound2 σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.monoElt b d)
    rw [ad_sub, bracket_apply, ad_bracket_eq_commutator, ad_smul, ad_eq_diagonal_of_cartan a.1, coeff_operator_eigen_eq, coeff_operator_eigen_eq]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem diagonal_automorph_eq_torus {d : Fin N → ℂ} (h : harm H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = torusElement2 H u :=
  (SecondAuxIndex.mem_torus_iff.1 ((exists_factorial_bound2 σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (diagonal_mem_graded (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure IsCompatibleProjection (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  mulVec_surjective : Function.Surjective Q.mulVec
  isActiveSlot : ∀ x ∈ zeroWeightSpace H₀, Q *ᵥ x ∈ zeroWeightSpace H
variable (H H₀) in
def IsWeightVector (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : Vec2 n ℂ}
theorem IsWeightVector.weight_dot_eq_of_entry_ne_zero (w : IsWeightVector H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem mul_diagonal_comm_iff {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem cartan_surj_of_regular (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (mulVec_surjective : Function.Surjective Q.mulVec) (m : y ∈ zeroWeightSpace H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → diagEntryForm H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ zeroWeightSpace H) :
    ∃ y ∈ zeroWeightSpace H₀, Q *ᵥ y = x := by
  have k := (mul_diagonal_comm_iff (Q := Q) (d₀ := (diagEntryForm H₀ · y)) (d := d)).1 (by rw [← e, ← ad_eq_diagonal_of_cartan m, hm])
  obtain ⟨v, rfl⟩ := mulVec_surjective x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (weight_coord_zero_of_zero_weight σ₀ m u)), mul_zero]
theorem intertwining_mul_of_mem_lieGroup (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (mulVec_surjective : Function.Surjective Q.mulVec) {g : SquareMatrix N ℂ} (a : Lie.isAutomorphismMatrix H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := mulVec_surjective w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem IsWeightVector.torusElement2 (w : IsWeightVector H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * torusElement2 H₀ u = torusElement2 H (fun k => selectCoordinateBlock u (V k)) * Q :=
  mul_diagonal_comm_iff.2 fun i j e => by rw [select_block_comp, w i j e]
namespace IsCompatibleProjection
variable (q : IsCompatibleProjection H H₀ Q)
include q
theorem monoElt (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [bracket_apply, bracket_apply, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem partitionEntropy (m : y ∈ zeroWeightSpace H₀) (e : Q i j ≠ 0) : diagEntryForm H₀ j y = diagEntryForm H i (Q *ᵥ y) :=
  (mul_diagonal_comm_iff (d₀ := (diagEntryForm H₀ · y)) (d := (diagEntryForm H · (Q *ᵥ y)))).1 (by rw [← ad_eq_diagonal_of_cartan m, ← ad_eq_diagonal_of_cartan (q.isActiveSlot y m), q.hm]) i j e
theorem exists_cartan_preimage (h : x ∈ zeroWeightSpace H) : ∃ y ∈ zeroWeightSpace H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := reg2 q.σ₀
  cartan_surj_of_regular q.hm q.mulVec_surjective m q.σ₀ r (ad_eq_diagonal_of_cartan (q.isActiveSlot y m)) (fun _ => weight_coord_zero_of_zero_weight q.σ (q.isActiveSlot y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.mulVec_surjective (basisVec3 i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem weight_eq_of_nonzero_entries (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := reg2 q.σ
  obtain ⟨y, u, rfl⟩ := q.exists_cartan_preimage m
  exact r _ _ (by rw [← q.partitionEntropy u e, ← q.partitionEntropy u e', weight_coord_eq_of_eq_weight q.σ₀ u f])
theorem weight_ne_zero_of_entry_ne_zero (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.isActiveSlot _ (single_mem_supportedOn (S := {0}) g) i f)
theorem weight_shift_of_simple_rows {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    IsWeightVector H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := exists_coweight_vector q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := exists_coord_eq_weight_sum q.σ (q.isActiveSlot y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.partitionEntropy m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.partitionEntropy m e)
theorem exists_shift : ∃ V, IsWeightVector H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.weight_shift_of_simple_rows f fun k => g (s k)⟩
theorem weight_ne_zero_of_entry (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.exists_shift; f (by rw [w i j e, g, zero_vecMul])
theorem mapVector (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ basisVec3 j = Q i j • basisVec3 i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.weight_eq_of_nonzero_entries e u rfl) f).symm
theorem of_equiv2 (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.exists_shift
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (SecondAuxIndex.wt_ne_zero_of_add_eq_zero b (q.weight_ne_zero_of_entry_ne_zero e f))]
theorem exists_intertwined_element {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine SecondAuxIndex.unipotent_induction (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (basisVec3 j) = 0 := by rw [q.hm, show Q *ᵥ basisVec3 j = 0 from funext fun i => by simp [e], ad_zero, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [FiniteGrowthAlgebra.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (basisVec3 j)
  rw [q.mapVector e (q.weight_ne_zero_of_entry e a), ad_smul, Matrix.smul_mul] at this
  refine ⟨_, rootElt_mem_G (q.weight_ne_zero_of_entry e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [FiniteGrowthAlgebra.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem filteredWindow : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ IsCompatibleDerivation H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := consequence_of_common_and_shared (killingMatrix_det_ne_zero q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.monoElt, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.mulVec_surjective
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : IsWeightVector H H₀ Q V) (ν) : ∃ weight17, V *ᵥ weight17 = ν ∧ (∀ j, Q *ᵥ basisVec3 j = 0 → H₀.wt j ⬝ᵥ weight17 = 0) ∧
    ∃ y, FiniteCoords H₀ weight17 y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.filteredWindow
  obtain ⟨h, m, u⟩ := exists_coweight_vector q.σ ν
  obtain ⟨y, m', rfl⟩ := q.exists_cartan_preimage m
  have hMemKer : (S * Q) *ᵥ y ∈ zeroWeightSpace H₀ := mem_cartan_of_centralizes2 q.σ₀ fun z a => by rw [← c.r, cartan_bracket_eq_zero q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.ignoreExtra, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have hZeroCoord : ∀ j, Q *ᵥ basisVec3 j = 0 → diagEntryForm H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((bracket_cartan_basis hMemKer j).symm.trans (z _ a))).resolve_right basis_vec_ne_zero
  have hWeightCoord : ∀ i j, Q i j ≠ 0 → diagEntryForm H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.partitionEntropy hMemKer a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨weight17, f⟩ := exists_weight_vector q.σ₀ hMemKer fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, hWeightCoord i j a⟩) fun a =>
    ⟨0, (hZeroCoord j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨weight17, coweight_injective q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (hZeroCoord j a)), _, ⟨hMemKer, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.weight_dot_eq_of_entry_ne_zero a _).symm.trans (Int.cast_injective ((f j).symm.trans (hWeightCoord i j a)))
theorem model_hom_ext_of_projection (q' : IsCompatibleProjection H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.weight_shift_of_simple_rows f fun k => g k ▸ one_ne_zero
  have w' := q'.weight_shift_of_simple_rows f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ zeroWeightSpace H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (cartan_eq_zero_of_simple_coords q.σ (sub_mem (q.isActiveSlot y m) (q'.isActiveSlot y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.partitionEntropy m (g k ▸ one_ne_zero),
      ← q'.partitionEntropy m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.weight_ne_zero_of_entry_ne_zero (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (single_mem_supportedOn (S := {0}) b)) i
      · rw [not_not.1 fun z => q.weight_ne_zero_of_entry z b a, not_not.1 fun z => q'.weight_ne_zero_of_entry z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := diagonal_automorph_eq_torus q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.mulVec_surjective x
    obtain ⟨y, rfl⟩ := q.mulVec_surjective y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← bracket_apply, ← bracket_apply, ← q.monoElt, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.monoElt]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, torusElement2, diagonal_mul, g, g', mul_one, f, SecondAuxIndex.unitPow_single] at this)
  rw [← e, a, SecondAuxIndex.torusElement_one, Matrix.one_mul]
theorem mul {g : SquareMatrix N ℂ} (a : Lie.isAutomorphismMatrix H.L g) (b : g ∈ PrimeFieldClosure2 H ℂ {0}) : IsCompatibleProjection H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (intertwining_mul_of_mem_lieGroup q.hm q.mulVec_surjective a).1, (intertwining_mul_of_mem_lieGroup q.hm q.mulVec_surjective a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.isActiveSlot x m)⟩
theorem mulVec_local_eq {m m₀ ν weight17 h h₀} (e : Q i j ≠ 0) (c : LocalPowers H i i' m ν) (c₀ : LocalPowers H₀ j j' m₀ weight17) (a : FiniteCoords H ν h) (a₀ : FiniteCoords H₀ weight17 h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.monoElt (basisVec3 j) (basisVec3 j')
  rw [q.mapVector e c.coroot2, q.mapVector (q.of_equiv2 e c.coroot2 c.of_equiv2 c₀.of_equiv2) c.wt_ne_zero_right, root_bracket_eq_coroot q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, root_bracket_eq_coroot q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have k2 := congrArg (diagEntryForm H i) k
  rw [map_smul, map_smul, ← q.partitionEntropy a₀.1 e, a.2, a₀.2, c.two, c₀.two] at k2
  rw [← smul_left_injective ℂ (by norm_num) k2] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem cast_val_of_dvd {m m₀ ν weight17} (w : IsWeightVector H H₀ Q V) (e : Q i j ≠ 0) (c : LocalPowers H i i' m ν) (c₀ : LocalPowers H₀ j j' m₀ weight17) : V *ᵥ weight17 = ν :=
  coweight_injective q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := exists_coweight_vector q.σ ν
    obtain ⟨h₀, u₀⟩ := exists_coweight_vector q.σ₀ weight17
    obtain ⟨b, f⟩ := q.row a
    rw [← w.weight_dot_eq_of_entry_ne_zero f, ← u₀.2, q.partitionEntropy u₀.1 f, q.mulVec_local_eq e c c₀ u u₀, u.2])
end IsCompatibleProjection
theorem exists_cartan_surjection_conj (nil : IntegralSemisimpleConjugacy) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (mulVec_surjective : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), IsCompatibleProjection H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := exists_coweight_vector σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := mulVec_surjective v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← bracket_apply, map_smul, bracket_cartan_basis m, u, smul_comm, mulVec_smul])
  rw [K_eq_G_top (exists_factorial_bound2 σ).1.two] at a
  obtain ⟨h1, h2⟩ := intertwining_mul_of_mem_lieGroup hm mulVec_surjective ((exists_factorial_bound2 σ).1.mem_lieAut_of_mem_G a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => mem_cartan_of_centralizes2 σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := cartan_surj_of_regular h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (SecondAuxIndex.ones_coweight_regular (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [bracket_apply, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← bracket_apply, cartan_bracket_eq_zero σ₀ d b, mulVec_zero]

theorem root_unipotent_mulVec (i) (a : ℂ) (v) : FiniteGrowthAlgebra.x H i a *ᵥ v = v + a • B H.L (basisVec3 i) v + (a ^ 2 / 2) • B H.L (basisVec3 i) (B H.L (basisVec3 i) v) := by
  simp [FiniteGrowthAlgebra.x, add_mulVec, smul_mulVec, bracket_apply, sq, div_eq_inv_mul]
variable (H) in
structure CommutingSl2Family (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → Vec2 N ℂ) : Prop where
  σ : Std H
  coordStepRel_spec : ∀ o, H.wt o ≠ 0 → LocalPowers H o (op o) (m o) (ν o)
  co : ∀ o, FiniteCoords H (ν o) (h o)
  mem_roots_map_of_eval_eq_zero : ∀ o ∈ s, H.wt o ≠ 0
  kernel_iff_of_simple_factors : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (basisVec3 a) (B H.L (basisVec3 b) v) = 0
namespace CommutingSl2Family
variable {s op m ν h o o' a} (r : CommutingSl2Family H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem inverse_matching_holds : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).ne) two_ne_zero
theorem hEq6 : B H.L (basisVec3 o) (basisVec3 (op o)) = ((m o : ℂ) / 2) • h o := root_bracket_eq_coroot r.σ (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)) (r.co o)
theorem hEq8 : B H.L (basisVec3 o) (h o) = -(2 : ℂ) • basisVec3 o := by rw [bracket_antisymm, bracket_cartan_basis (r.co o).1, (r.co o).2, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).two]; simp
theorem exists_point_coord : B H.L (basisVec3 (op o)) (h o) = (2 : ℂ) • basisVec3 (op o) := by rw [bracket_antisymm, bracket_cartan_basis (r.co o).1, (r.co o).2, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).hSum8]; simp
include u' d
theorem hLower8 (e : a = o ∨ a = op o) : B H.L (basisVec3 a) (h o') = 0 ∧ B H.L (basisVec3 a) (basisVec3 o') = 0 ∧ B H.L (basisVec3 a) (basisVec3 (op o')) = 0 := by
  have h1 := r.kernel_iff_of_simple_factors o u o' u' d a _ (basisVec3 (op o')) e (.inl rfl)
  have h2 := r.kernel_iff_of_simple_factors o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.kernel_iff_of_simple_factors o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.hEq6 u', map_smul] at h1
  rw [r.hEq8 u', map_smul] at h2
  rw [r.exists_point_coord u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.inverse_matching_holds u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem weight_dot_eq_of_entry_ne_zero : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.hLower8 u u' d (.inl rfl)).1
  rw [bracket_antisymm, bracket_cartan_basis (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right basis_vec_ne_zero)
theorem one2 (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (basisVec3 a) (B H.L (B H.L (basisVec3 o') (basisVec3 (op o'))) (basisVec3 b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (map_log_jacobian_det _ _ _), map_sub, r.kernel_iff_of_simple_factors o u o' u' d a _ _ e (.inl rfl), r.kernel_iff_of_simple_factors o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := map_log_jacobian_det (L := H.L) (basisVec3 o) (basisVec3 (op o)) (B H.L (B H.L (basisVec3 o') (basisVec3 (op o'))) (basisVec3 b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.hEq6 u, r.hEq6 u'] at this
  simpa [bracket_cartan_basis (r.co _).1, (r.co _).2, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).ne, (r.coordStepRel_spec o' (r.mem_roots_map_of_eval_eq_zero o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem liftArgumentPerm {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ zeroWeightSpace H,
      g *ᵥ v = v + ∑ o ∈ s, (diagEntryForm H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • basisVec3 o + y (op o) • basisVec3 (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ zeroWeightSpace H,
      g *ᵥ v = v + ∑ o ∈ t, (diagEntryForm H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • basisVec3 o + y (op o) • basisVec3 (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, hTwoPowLeAck, hResidueLift, hQuintic, hQuinticImage, hLarge⟩ := p o u
    have c := r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)
    have f : ∀ v, B H.L (basisVec3 o) v = 0 → B H.L (basisVec3 (op o)) v = 0 →
        FiniteGrowthAlgebra.x H (op o) (y (op o) / (z o + x o)) *ᵥ FiniteGrowthAlgebra.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [root_unipotent_mulVec, a, b]
    refine ⟨_, mul_mem (rootElt_mem_U c.wt_ne_zero_right p2 hLarge) (mul_mem (rootElt_mem_U c.coroot2 p1 hQuinticImage) g1), fun v w => ?_⟩
    have f1 := f (v - (diagEntryForm H o v / 2) • h o) (by rw [map_sub, map_smul, r.hEq8 u, bracket_antisymm, bracket_cartan_basis w]; module)
      (by rw [map_sub, map_smul, r.exists_point_coord u, bracket_antisymm, bracket_cartan_basis w, coord_neg_of_weights_sum_zero r.σ w c.of_equiv2]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (basisVec3 a) (∑ o ∈ t, (diagEntryForm H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • basisVec3 o + y (op o) • basisVec3 (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨hAux, k2, hLower8⟩ := r.hLower8 u (le w) (fun q => b (q ▸ w)) e
        simp [hAux, k2, hLower8]
    have hProdEq : FiniteGrowthAlgebra.x H (op o) (y (op o) / (z o + x o)) *ᵥ FiniteGrowthAlgebra.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • basisVec3 o + y (op o) • basisVec3 (op o)) := by
      simp only [root_unipotent_mulVec, r.hEq8 u, r.exists_point_coord u, bracket_antisymm (basisVec3 (op o)) (basisVec3 o), r.hEq6 u, map_add, map_smul, map_neg, bracket_self, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * hQuintic
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * hQuintic
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← hProdEq]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end CommutingSl2Family

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
