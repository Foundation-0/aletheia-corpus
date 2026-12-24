/- Reading edition
Combines Ackermann-style iteration bounds with minimal prime counting to show iterated
orbit closures stabilize at explicitly bounded steps, yielding containment in a
degree-bounded closure.
-/

import P.SpecialPoints.T.TranscendenceRankOrbitClosure
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.M.OrbitVanishing
open MvPolynomial Set Function PureShimuraBounds2.K
open scoped Classical
variable {k κ : Type} [Field k] [Algebra k ℂ] [Fintype κ] {C : (κ → ℂ) → (κ → ℂ) → Prop} {R d i : ℕ}

theorem exists_linear_equations (S : Set (κ → ℂ)) (d : ℕ) : ∃ a : (κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ, ∀ w,
    w ∈ boundedDegreeClosure k C S d ↔ C w w ∧ ∀ l, ∑ μ, a l μ * ∏ i, w i ^ (μ i : ℕ) = 0 := by
  let ν := fun (w : κ → ℂ) (μ : κ → Fin (d + 1)) => ∏ i, w i ^ (μ i : ℕ)
  obtain ⟨U, c⟩ := (Submodule.span ℂ (ν '' boundedDegreeClosure k C S d)).exists_isCompl
  have e : ∀ v, (∀ l, ∑ μ, LinearMap.toMatrix' (U.projection _ c.symm) l μ * v μ = 0) ↔ v ∈ Submodule.span ℂ (ν '' boundedDegreeClosure k C S d) := fun v => by
    rw [← Submodule.projection_apply_eq_zero_iff c.symm, ← LinearMap.toMatrix'_mulVec]
    exact funext_iff.symm
  refine ⟨_, fun w => ⟨fun h => ⟨h.1, (e _).2 (Submodule.subset_span ⟨w, h, rfl⟩)⟩, fun h => ⟨h.1, fun P l z => ?_⟩⟩⟩
  let f : ((κ → Fin (d + 1)) → ℂ) →ₗ[ℂ] ℂ := ∑ μ ∈ P.support, algebraMap k ℂ (P.coeff μ) • LinearMap.proj fun i => Fin.ofNat (d + 1) (μ i)
  have q : ∀ u, f (ν u) = aeval u P := fun u => by
    rw [aeval_def, eval₂_eq', LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ m => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg (u i ^ ·) (Nat.mod_eq_of_lt
      (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree P i).trans l)))))
  exact (q w).symm.trans ((Submodule.span_le (p := LinearMap.ker f)).2 (by rintro _ ⟨u, t, rfl⟩; exact (q u).trans (t.2 P l z)) ((e _).1 h.2))
theorem A_comp_A (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem le_iterate7 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
variable (defectIdeal : LatticeIndexBound) (adjugateTracePairing : complexEquivalenceExtension) (r : LocalPowers k C)
include defectIdeal adjugateTracePairing r
theorem minimalPrimes_bounded (b : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) (g : coeffBound2 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (hd : d ≤ R) (hi : i ≤ R) (S : Set (κ → ℂ)) :
    (vanishingIdeal ℂ ((forwardInterior C)^[i] (boundedDegreeClosure k C S d))).minimalPrimes.ncard ≤ A 34 R ∧
      ∀ q ∈ (vanishingIdeal ℂ ((forwardInterior C)^[i] (boundedDegreeClosure k C S d))).minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 34 R} := by
  obtain ⟨a, e⟩ := exists_linear_equations (k := k) (C := C) S d
  have := adjugateTracePairing.hcLe3 b
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨c⟩
  have : levelPowerOperator (hcLe3 b) d 0 := ⟨hd⟩
  have : levelPowerOperator (hcLe3 b) i 0 := ⟨hi⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) g).comp₂ (S := fun _ => C)
  have h := defectIdeal ((κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ) κ _ (fun p => C p.2 p.2 ∧ ∀ t : Fin (i + 1) → κ → ℂ, t 0 = p.2 →
    (∀ j : Fin i, C (t j.castSucc) (t j.succ)) → C (t (Fin.last i)) (t (Fin.last i)) ∧
      ∀ l, ∑ μ, p.1 l μ * ∏ x, t (Fin.last i) x ^ (μ x : ℕ) = 0) a ((hcLe3 b).exists_model_with_given_periods 30) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (predicate_bound_at_level (hcLe3 b) 30)
  rw [← A_comp_A 4 30, Set.ext fun w => (mem_iterate_iff degree_closure_closed.1 r i w).trans (show _ ↔ w ∈ {w | _} from and_congr_right' (forall₃_congr fun t _ _ => e _))]
  exact ⟨h.1, fun q u => (h.2 q (mem_insert_of_mem _ u)).1⟩
variable [Countable k] {B : ℕ → Set (κ → ℂ)} {O : Set (κ → ℂ)}
  (s : ∀ ρ, ∀ w ∈ B ρ, C w w ∧ (∃ b' : κ → k, w = algebraMap k ℂ ∘ b') ∧ ∀ y, C w y → y ∈ B (ρ + 1))
  (cn : ∀ Y : Set (κ → ℂ), (∀ y ∈ Y, ∀ y', C y y' → y' ∈ Y) → ∀ ρ, ∀ b ∈ B ρ, b ∈ Y → O ⊆ Y) (n : (B 0).Nonempty)
include s cn n
theorem subset_boundedDegreeClosure (m : ℕ) : ∀ R ρ, ScaleAtLeast65536 R → Fintype.card κ ≤ R → (coeffBound2 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) → m * (A 70)^[m] R ≤ ρ →
    (∀ w ∈ boundedDegreeClosure k C (B ρ) R, transcendenceRank k w < m) → O ⊆ boundedDegreeClosure k C (B ρ) R := by
  have hBMonotone : Monotone B := monotone_nat_of_le_succ fun ρ w h => (s ρ w h).2.2 w (s ρ w h).1
  have hBSubset : ∀ {ρ ρ' d}, ρ ≤ ρ' → B ρ ⊆ boundedDegreeClosure k C (B ρ') d := fun l w h => ⟨(s _ w h).1, fun _ _ z => z w (hBMonotone l h)⟩
  have ball : ∀ V i ρ, B (ρ + i) ⊆ V → B ρ ⊆ (forwardInterior C)^[i] V := fun V i => i.rec (fun _ => id) fun i h ρ u w t => by
    rw [iterate_succ_apply']
    exact ⟨(s ρ w t).1, fun y a => h (ρ + 1) (by rwa [add_right_comm]) ((s ρ w t).2.2 y a)⟩
  induction m with
  | zero => exact fun R ρ _ _ _ _ h => (not_lt_bot (h _ (hBSubset ρ.zero_le n.choose_spec))).elim
  | succ m ih =>
    intro R ρ b c g l h
    have l1 : A 70 R ≤ (A 70)^[m] (A 70 R) := id_le_iterate_of_id_le (le_iterate7 70) m _
    rw [iterate_succ_apply, add_one_mul] at l
    obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_of_le' (l1.trans ((Nat.le_add_left _ _).trans l))
    replace h : ∀ w ∈ boundedDegreeClosure k C (B (ρ + A 70 R)) R, transcendenceRank k w ≤ m := fun w u => Order.le_of_lt_add_one (h w u)
    obtain ⟨i, li, st⟩ := stop r degree_closure_closed h (minimalPrimes_bounded defectIdeal adjugateTracePairing r (i := 0) b c g le_rfl R.zero_le _).1
    have t := minimalPrimes_bounded defectIdeal adjugateTracePairing r (b.trans (le_iterate7 34 R)) (c.trans (le_iterate7 34 R)) (P.predicate_bound_mono g (le_iterate7 34 R)) (le_iterate7 34 R) li (B (ρ + A 70 R))
    rw [iterate_succ_apply'] at st
    rw [A_comp_A] at t
    obtain ⟨Y, hYProperty, y2, x, x1, hXSpec⟩ | o := drop r (iterate_closed r degree_closure_closed i) (fun w u => h w (iterate_subset i u)) st
      (ball _ i ρ (hBSubset (Nat.add_le_add_left (li.trans ((hcLe3 b).up (i := 34) (j := 70))) ρ))) (fun x u => (s ρ x u).2.1) t.1 t.2
      (le_affineLineGrading_of_le (hcLe3 b) ((hcLe3 b).affineLineGrading 68 * (hcLe3 b).affineLineGrading 68) 70)
    · exact (cn Y y2 ρ x x1 hXSpec).trans (hYProperty.trans (iterate_subset i))
    exact fun w u => (ih (A 70 R) ρ (b.trans (le_iterate7 70 R)) (c.trans (le_iterate7 70 R)) (P.predicate_bound_mono g (le_iterate7 70 R)) (by omega) o u).imp_right
      fun a P l z => a P (l.trans (le_iterate7 70 R)) fun x e => z x (hBMonotone (Nat.le_add_right _ _) e)
theorem growthBound_scale {ρ : ℕ} (b : ScaleAtLeast65536 R) (c : Fintype.card κ < R) (g : coeffBound2 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (l : R * (A 70)^[R] R ≤ ρ) :
    O ⊆ boundedDegreeClosure k C (B ρ) R := subset_boundedDegreeClosure defectIdeal adjugateTracePairing r s cn n R R ρ b c.le g l fun w _ => (transcendenceRank_le_card w).trans_lt (Nat.cast_lt.2 c)

end PureShimuraBounds2.M.OrbitVanishing
