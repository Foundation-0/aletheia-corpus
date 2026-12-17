/- Reading edition
Constructs a stable diagonal subgroup modulo n where two actions agree and uses block
matrix trace identities to establish the torsion condition.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.DiagonalTorsion
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem reduce_matrix_mul (n : ℕ+) (a b : Matrix ι ι ProfiniteIntegers) : reduceMod4 n (a * b) = reduceMod4 n a * reduceMod4 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype)

def diagonalEqualizer (L : LatticeRepresentationData Γ ι) (c : Γ →* Γ) (n : ℕ+) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {v | (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
    ∀ s, reduceMod4 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = reduceMod4 n (L.ρ s) *ᵥ (v ∘ Sum.inl)}
  zero_mem' := by
    refine ⟨fun _ => rfl, fun s => ?_⟩
    have e : ((0 : ι ⊕ ι → ZMod n) ∘ Sum.inl) = 0 := rfl
    rw [e, mulVec_zero, mulVec_zero]
  add_mem' {v w} hWitness hw := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [hWitness.1 i, hw.1 i]
    · have e : (v + w) ∘ Sum.inl = v ∘ Sum.inl + w ∘ Sum.inl := rfl
      rw [e, mulVec_add, mulVec_add, hWitness.2 s, hw.2 s]
  neg_mem' {v} hWitness := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [hWitness.1 i]
    · have e : (-v) ∘ Sum.inl = -(v ∘ Sum.inl) := rfl
      rw [e, mulVec_neg, mulVec_neg, hWitness.2 s]

theorem mem_diagonal_equalizer_iff (L : LatticeRepresentationData Γ ι) (c : Γ →* Γ) (n : ℕ+) (v : ι ⊕ ι → ZMod n) : v ∈ diagonalEqualizer L c n ↔
    (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
      ∀ s, reduceMod4 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = reduceMod4 n (L.ρ s) *ᵥ (v ∘ Sum.inl) := Iff.rfl

theorem diagonal_equalizer_stable (L : LatticeRepresentationData Γ ι) (c : Γ →* Γ) (n : ℕ+) : Stab (L.sum2 (L.negateAndPrecompose c)) n (diagonalEqualizer L c n) := by
  intro s v hWitness
  rw [mem_diagonal_equalizer_iff] at hWitness
  obtain ⟨h1, h2⟩ := hWitness
  have ev : v ∘ Sum.inr = v ∘ Sum.inl := funext fun i => (h1 i).symm
  have hr : reduceMod4 n ((L.sum2 (L.negateAndPrecompose c)).ρ s) = fromBlocks (reduceMod4 n (L.ρ s)) 0 0 (reduceMod4 n (L.ρ (c s))) := by
    ext (a | a) (b | b) <;> rfl
  rw [hr, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, ev, mem_diagonal_equalizer_iff]
  refine ⟨fun i => ?_, fun t => ?_⟩
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h2 s]
  · rw [Sum.elim_comp_inl]
    calc reduceMod4 n (L.ρ (c t)) *ᵥ (reduceMod4 n (L.ρ s) *ᵥ (v ∘ Sum.inl))
        = reduceMod4 n (L.ρ (c t)) *ᵥ (reduceMod4 n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl)) := by rw [h2 s]
      _ = reduceMod4 n (L.ρ (c (t * s))) *ᵥ (v ∘ Sum.inl) := by rw [mulVec_mulVec, ← reduce_matrix_mul, map_mul, map_mul]
      _ = reduceMod4 n (L.ρ (t * s)) *ᵥ (v ∘ Sum.inl) := h2 (t * s)
      _ = reduceMod4 n (L.ρ t) *ᵥ (reduceMod4 n (L.ρ s) *ᵥ (v ∘ Sum.inl)) := by rw [mulVec_mulVec, ← reduce_matrix_mul, map_mul]

theorem exists_difference_matrix_with_trace (q : ι → ℤ) (k : ι) : ∃ x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
    (∀ m, x *ᵥ m = (m (Sum.inl k) - m (Sum.inr k)) • Sum.elim q q) ∧
      ∑ i, x (Sum.inl i) (Sum.inl i) = q k := by
  refine ⟨of fun a b => Sum.elim q q a * Sum.elim (Pi.single k 1) (-Pi.single k 1) b, fun m => ?_, ?_⟩
  · funext a
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] <;> ring
  · simp [Pi.single_apply]

theorem trace_mul_left_projection (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) :
    (A * fromBlocks 1 0 0 0).trace = ∑ i, A (Sum.inl i) (Sum.inl i) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem left_projection_mem_hom (L : LatticeRepresentationData Γ ι) (c : Γ →* Γ) :
    (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) ∈ Hom (L.sum2 (L.negateAndPrecompose c)) (L.sum2 (L.negateAndPrecompose c)) ⊥ := by
  refine ⟨?_, fun s hs => ?_⟩
  · show intMatrixCast4 ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) * fromBlocks L.j 0 0 (-L.j) =
      fromBlocks L.j 0 0 (-L.j) * intMatrixCast4 ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0)
    simp [intMatrixCast4, fromBlocks_map, fromBlocks_multiply]
  · rw [Subgroup.mem_bot] at hs
    subst hs
    simp

theorem lower_left_trace_eq_zero (L : LatticeRepresentationData Γ ι) (c : Γ →* Γ) (hj : L.j * L.j = -1) (y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hy : y ∈ Hom (L.sum2 (L.negateAndPrecompose c)) (L.sum2 (L.negateAndPrecompose c)) ⊥) : ∑ i, y (Sum.inr i) (Sum.inl i) = 0 := by
  have hy1 : intMatrixCast4 ℝ y * fromBlocks L.j 0 0 (-L.j) = fromBlocks L.j 0 0 (-L.j) * intMatrixCast4 ℝ y := hy.1
  set C : Matrix ι ι ℝ := of fun i k => (y (Sum.inr i) (Sum.inl k) : ℝ) with hCEq
  have hC : C * L.j = -(L.j * C) := by
    ext i k
    have := congrFun (congrFun hy1 (Sum.inr i)) (Sum.inl k)
    simp [mul_apply, Fintype.sum_sum_type, intMatrixCast4] at this
    simp [C, mul_apply, this]
  have e1 : C.trace = (L.j * (C * L.j)).trace := by
    rw [hC, Matrix.mul_neg, ← Matrix.mul_assoc, hj, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have e2 : (L.j * (C * L.j)).trace = -C.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hj, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h0 : C.trace = 0 := by linarith
  have : ((∑ i, y (Sum.inr i) (Sum.inl i) : ℤ) : ℝ) = 0 := by
    rw [← h0]; simp [C, Matrix.trace]
  exact_mod_cast this

end TorsionPoints2.P.DiagonalTorsion

open TorsionPoints2 TorsionPoints2.P.DiagonalTorsion Matrix in
theorem TorsionPoints2.P.tor : TorsionPoints2.ConditionalRationalTorsionBound := by
  intro Γ ι _ _ _ L c X hj hA n
  obtain ⟨N, hNPos, hNX, hN⟩ := hA n (diagonalEqualizer L c n) (diagonal_equalizer_stable L c n)
  refine ⟨N, hNPos, hNX, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ι → ℤ, ∀ i, ((q i : ℤ) : ZMod n) = p i :=
    ⟨fun i => (ZMod.intCast_surjective (p i)).choose, fun i => (ZMod.intCast_surjective (p i)).choose_spec⟩
  funext k
  obtain ⟨x, hx, hxd⟩ := exists_difference_matrix_with_trace q k
  have hkx : PreservesScaledSubgroup n (diagonalEqualizer L c n) x := by
    intro m hm
    rw [mem_diagonal_equalizer_iff] at hm
    have hDiffZero : ((m (Sum.inl k) - m (Sum.inr k) : ℤ) : ZMod n) = 0 := by
      have h := hm.1 k
      push_cast
      rw [h, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hDiffZero
    refine ⟨t • Sum.elim q q, ?_, ?_⟩
    · rw [mem_diagonal_equalizer_iff]
      refine ⟨fun i => by simp, fun s => ?_⟩
      have e : (fun i => (((t • Sum.elim q q) i : ℤ) : ZMod n)) ∘ Sum.inl = (t : ZMod n) • p := by
        funext i; simp [hq]
      rw [e, mulVec_smul, mulVec_smul, hp s]
    · rw [hx, ht]
      funext a
      simp [mul_assoc]
  obtain ⟨y, hy, hCancels, hSumEq⟩ := hN x hkx
  have h3 : (N : ℤ) * q k = ∑ i, y (Sum.inl i) (Sum.inl i) := by
    have h := hSumEq _ (left_projection_mem_hom L c)
    rw [trace_mul_left_projection] at h
    have e : ∀ i, (N • x - y) (Sum.inl i) (Sum.inl i) =
        (N : ℤ) * x (Sum.inl i) (Sum.inl i) - y (Sum.inl i) (Sum.inl i) := fun i => by
      rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
    simp only [e, Finset.sum_sub_distrib] at h
    rw [← Finset.mul_sum, hxd] at h
    linarith
  have h1 : ∀ i, (y (Sum.inl i) (Sum.inl i) : ZMod n) = y (Sum.inr i) (Sum.inl i) := by
    intro i
    have e0 : (fun a => ((((n : ℕ) • Pi.single (Sum.inl i) (1 : ℤ) : ι ⊕ ι → ℤ) a : ℤ) : ZMod n)) = 0 := by
      funext a; simp
    obtain ⟨m', hm', hEq⟩ := hCancels _ (e0 ▸ (diagonalEqualizer L c n).zero_mem)
    have hcol : ∀ a, y a (Sum.inl i) = m' a := by
      intro a
      have h := congrFun hEq a
      rw [mulVec_smul, mulVec_single_one] at h
      simp only [Pi.smul_apply, Matrix.transpose_apply, nsmul_eq_mul] at h
      exact mul_left_cancel₀ (by positivity) h
    rw [mem_diagonal_equalizer_iff] at hm'
    have h := hm'.1 i
    rw [hcol, hcol]
    exact h
  show N • p k = 0
  rw [← hq k, nsmul_eq_mul]
  have h5 : (((N : ℤ) * q k : ℤ) : ZMod n) = 0 := by
    rw [h3, Int.cast_sum, Finset.sum_congr rfl (fun i _ => h1 i), ← Int.cast_sum, lower_left_trace_eq_zero L c hj y hy, Int.cast_zero]
  simpa using h5
