/- Reading edition
Develops integral symplectic duality and four-component matrix actions, then constructs a
self-dual lattice condition using an integer matrix whose squared scale is m² − 1.
-/

import P.AdditionalResults.S.SymplecticTorsionDoubleAnnihilator
import P.AdditionalResults.S.SymplecticFramesInSelfDualLattices
import P.AdditionalResults.B.BlockDecompositionOfPeriodSpaces

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev EightCopies (n : Type) : Type := Σ _ : Fin 8, n

def PairsIntegrally (L : AddSubgroup (RatCharSpace n)) (a : RatCharSpace n) : Prop := ∀ b ∈ L, ∃ z : ℤ, hyPolar a b = z

structure EightfoldSymplecticData (L : AddSubgroup (RatCharSpace n)) (T : RatCharSpace (EightCopies n) ≃ₗ[ℚ] RatCharSpace (EightCopies n)) (l : ℕ) : Prop where
  sp : ∀ a b, hyPolar (T a) (T b) = hyPolar a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, blockProj i (T a) ∈ L) → a ∈ intLattice _
  up : ∀ a ∈ intLattice _, ∀ i, l • blockProj i (T a) ∈ L
  keep : ∀ y : RatCharSpace n →ₗ[ℚ] RatCharSpace n, (∀ a ∈ L, y a ∈ L) → (∀ a, PairsIntegrally L a → PairsIntegrally L (y a)) →
    ∀ a ∈ intLattice _, T.symm (blockEndomorphism (fun _ : Fin 8 => y) (T a)) ∈ intLattice _

def integralRationals : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def dualLattice (L : AddSubgroup (RatCharSpace n)) : AddSubgroup (RatCharSpace n) where
  carrier := {a | ∀ b ∈ L, ratSympBilinear n a b ∈ integralRationals}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def fourMatrixAction (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → RatCharSpace n) →ₗ[ℚ] Fin 4 → RatCharSpace n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def fourPairing : (Fin 4 → RatCharSpace n) →ₗ[ℚ] (Fin 4 → RatCharSpace n) →ₗ[ℚ] ℚ :=
  ∑ i, (ratSympBilinear n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (RatCharSpace n)} {u v : Fin 4 → RatCharSpace n}

theorem four_matrix_action_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → RatCharSpace n) (i) :
    fourMatrixAction A u i = ∑ j, A i j • u j := by
  simp [fourMatrixAction]

theorem four_pairing_apply (u v : Fin 4 → RatCharSpace n) : fourPairing u v = ∑ i, ratSympBilinear n (u i) (v i) := by
  simp [fourPairing]

theorem four_pairing_skew (u v : Fin 4 → RatCharSpace n) : fourPairing u v = -fourPairing v u := by
  rw [four_pairing_apply, four_pairing_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ratSympForm_skew _ _

theorem four_pairing_matrix_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → RatCharSpace n) :
    fourPairing u (fourMatrixAction A v) = fourPairing (fourMatrixAction Aᵀ u) v := by
  simp only [four_pairing_apply, four_matrix_action_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem four_matrix_action_comp_scalar {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → RatCharSpace n) : fourMatrixAction A (fourMatrixAction A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [four_matrix_action_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem four_matrix_action_mem (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : fourMatrixAction A u i ∈ G :=
  four_matrix_action_apply A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem four_pairing_integral_dual_left (h : ∀ i, u i ∈ dualLattice G) (h' : ∀ i, v i ∈ G) : fourPairing u v ∈ integralRationals :=
  four_pairing_apply u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem four_pairing_integral_dual_right (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ dualLattice G) : fourPairing u v ∈ integralRationals :=
  four_pairing_skew u v ▸ neg_mem (four_pairing_integral_dual_left h' h)

theorem mem_dual_of_four_pairing_integral (h : ∀ v : Fin 4 → RatCharSpace n, (∀ i, v i ∈ G) → fourPairing u v ∈ integralRationals) (i) : u i ∈ dualLattice G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [four_pairing_apply, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem nsmul_dual_mem_lattice {m : ℕ} (k : ∀ a ∈ intLattice n, m • a ∈ G) {a : RatCharSpace n} (h : a ∈ dualLattice G) : m • a ∈ intLattice n :=
  mem_intLattice_of_integral_pairings fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [ratSymp_eq_bilinear, map_nsmul]
    exact this

theorem mem_of_mem_double_dual (h : G ≤ intLattice n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ intLattice n, m • a ∈ G) {x : RatCharSpace n}
    (q : x ∈ dualLattice (dualLattice G)) : x ∈ G := by
  have c : ∀ y : RatCharSpace n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := mem_of_torsion_double_annihilator m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact mem_intLattice_of_integral_pairings fun b p => q b fun a r => ratSymp_integral_of_mem_lattice p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [ratSymp_eq_bilinear, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [ratSymp_eq_bilinear, map_smul]
      exact this
  exact c x ▸ this

theorem eightfold_graph_self_dual (h : G ≤ intLattice n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ intLattice n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → RatCharSpace n) :
    ((∀ i, u i ∈ dualLattice G) ∧ ∀ i, (v - fourMatrixAction A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → RatCharSpace n,
      (∀ i, u' i ∈ dualLattice G) → (∀ i, (v' - fourMatrixAction A u') i ∈ G) → fourPairing u u' + fourPairing v v' ∈ integralRationals := by
  have le : G ≤ dualLattice G := fun a p b q => ratSymp_integral_of_mem_lattice (h p) (h q)
  have iso : ∀ u v : Fin 4 → RatCharSpace n, (∀ i, u i ∈ dualLattice G) → (∀ i, (v - fourMatrixAction A u) i ∈ G) →
      ∀ u' v' : Fin 4 → RatCharSpace n, (∀ i, u' i ∈ dualLattice G) → (∀ i, (v' - fourMatrixAction A u') i ∈ G) →
        fourPairing u u' + fourPairing v v' ∈ integralRationals := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = fourMatrixAction A u + w := ⟨v - fourMatrixAction A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = fourMatrixAction A u' + w' := ⟨v' - fourMatrixAction A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : fourPairing (m • u) (m • u') ∈ integralRationals :=
      four_pairing_apply (m • u) (m • u') ▸ sum_mem fun i _ => ratSymp_integral_of_mem_lattice (nsmul_dual_mem_lattice k (p i)) (nsmul_dual_mem_lattice k (p' i))
    have b₂ := four_pairing_integral_dual_left (four_matrix_action_mem A p) q'
    have b₃ := four_pairing_integral_dual_right q (four_matrix_action_mem A p')
    have b₄ := four_pairing_integral_dual_left (fun i => le (q i)) q'
    have hPairingScale : fourPairing (fourMatrixAction A u) (fourMatrixAction A u') = s * fourPairing u u' := by
      rw [four_pairing_matrix_transpose, four_matrix_action_comp_scalar a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hPairingScale]
    simp only [nsmul_eq_mul]
    linear_combination fourPairing u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := mem_dual_of_four_pairing_integral (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (four_matrix_action_mem A q i)
  have hGMem := mem_dual_of_four_pairing_integral (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have hSubMem : ∀ i, (v - fourMatrixAction A u) i ∈ dualLattice G := fun i => sub_mem (hGMem i) (four_matrix_action_mem A pu i)
  have pt := mem_dual_of_four_pairing_integral (u := fourMatrixAction Aᵀ (v - fourMatrixAction A u)) (G := dualLattice G) fun x q => by
    have z : ∀ y : Fin 4 → RatCharSpace n, ∀ i, (fourMatrixAction A y - fourMatrixAction A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, four_pairing_matrix_transpose] at this
  have := four_matrix_action_mem A (fun i => mem_of_mem_double_dual h m0 k (pt i)) i
  rw [four_matrix_action_comp_scalar a₁] at this
  have := sub_mem (k _ (nsmul_dual_mem_lattice k (hSubMem i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem exists_four_matrix_norm_sq_sub_one {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end diagonalEqualizer.stepFiber

end
