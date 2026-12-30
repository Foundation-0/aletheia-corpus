import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations NumberField

variable {A : Host} {ℓ : Nat.Primes}

private def powerLattice (A : Host) (ℓ : Nat.Primes) (a : A.O) (i : ℕ) : (A.pl ℓ).T.toPP.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.pl ℓ).T.o

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.O) {S S' : (A.pl ℓ).T.toPP.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem bar_le_o (S : A.M.Sub Unit) : A.B.bar ℓ S ≤ (A.pl ℓ).T.o := by
  rw [A.B.bar_unit, ← (A.pl ℓ).bar_top]
  exact (A.pl ℓ).bar.mono le_top

private theorem scalar_mul (b c : A.O) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem toField_scalar (c : A.O) :
    toField (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [toField]

private theorem op_bar_le (c : A.O) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.bar ℓ S) ≤ A.B.bar ℓ S := by
  refine (A.B.bar_op ℓ _ S).trans ((A.B.bar ℓ).mono ?_)
  rw [toField_scalar]
  exact (PP.Sub.map_smul_le _ _ S).trans_eq (PP.Sub.map_one S)

private theorem op_o_le (c : A.O) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.pl ℓ).T.o ≤ (A.pl ℓ).T.o := by
  have h := op_bar_le (ℓ := ℓ) c ⊤
  rwa [A.B.bar_unit, (A.pl ℓ).bar_top] at h

private theorem powerLattice_anti (a : A.O) {i j : ℕ} (h : i ≤ j) : powerLattice A ℓ a j ≤ powerLattice A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powerLattice, powerLattice, pow_add, ← scalar_mul, A.B.op_mul]
  exact op_mono _ (op_o_le _)

private theorem tower_le (a : A.O) {Z : ℕ → A.M.Sub Unit} (hZ : Monotone Z) {i r : ℕ} (hi : i < r) :
    towerLattice A ℓ a Z r ≤ A.B.bar ℓ (Z i) ⊔ powerLattice A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (powerLattice_anti a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((op_bar_le _ _).trans ((A.B.bar ℓ).mono (hZ hj)))
  · exact le_sup_of_le_right ((op_mono _ (bar_le_o _)).trans (powerLattice_anti a hj))

private theorem padicValInt_norm_pow (a : A.O) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem rel_layer (a : A.O) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.pl ℓ).T.rel (A.B.bar ℓ S ⊓ powerLattice A ℓ a i) (powerLattice A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteLengthSystem.lg S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FiniteLengthSystem.lg S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)) (FiniteLengthSystem.length_nonneg₃ S)
  have scalar : ∀ n : ℕ, (A.pl ℓ).T.rel (A.B.bar ℓ S) (powerLattice A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [powerLattice, A.B.rel_scalar ℓ (a ^ n) S (pow_ne_zero n ha), padicValInt_norm_pow a n]
    simp only [c, Host.dim]
    ring_nf
  have hle : powerLattice A ℓ a (i + 1) ≤ powerLattice A ℓ a i := powerLattice_anti a (Nat.le_succ i)
  have key := (A.pl ℓ).T.rel_add (A := A.B.bar ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.bar ℓ S ⊓ powerLattice A ℓ a i ⊓ powerLattice A ℓ a (i + 1) =
      A.B.bar ℓ S ⊓ powerLattice A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.pl ℓ).T.rel_inf, (A.pl ℓ).T.rel_inf, ← e, (A.pl ℓ).T.rel_inf, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem rel_level (a : A.O) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteLengthSystem.lg U - FiniteLengthSystem.lg (Z i)) 0) ≤
      (A.pl ℓ).T.rel (A.B.bar ℓ U ⊓ powerLattice A ℓ a i)
        (A.B.bar ℓ (Z i) ⊔ powerLattice A ℓ a (i + 1)) := by
  set P := A.B.bar ℓ U ⊓ powerLattice A ℓ a i
  set Y := A.B.bar ℓ (Z i)
  set C := powerLattice A ℓ a (i + 1)
  have hv : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ powerLattice A ℓ a i := powerLattice_anti a (Nat.le_succ i)
  have tri := (A.pl ℓ).T.rel_triangle P (Y ⊓ powerLattice A ℓ a i ⊔ C) C
  rw [(A.pl ℓ).T.rel_sup_left, rel_layer a ha U i, rel_layer a ha (Z i) i] at tri
  have hmod : Y ⊓ powerLattice A ℓ a i ⊔ C = (Y ⊔ C) ⊓ powerLattice A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.pl ℓ).T.rel P (Y ⊓ powerLattice A ℓ a i ⊔ C) = (A.pl ℓ).T.rel P (Y ⊔ C) := by
    refine (A.pl ℓ).T.rel_congr ?_
    rw [hmod, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ powerLattice A ℓ a i)]
  rw [hP] at tri
  refine le_trans ?_ (tsub_le_iff_right.2 tri)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hv (FiniteLengthSystem.length_nonneg₃ _))]
  rcases le_total (FiniteLengthSystem.lg U - FiniteLengthSystem.lg (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem towerIndex : TowerIndex := by
  intro A ℓ a Z r U ha hZ
  set X := towerLattice A ℓ a Z r
  set V := A.B.bar ℓ U
  set W : ℕ → (A.pl ℓ).T.toPP.Sub Unit := fun i => V ⊓ (X ⊔ powerLattice A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (powerLattice_anti a h) _)
  have chain : ∀ n, (A.pl ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.pl ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.pl ℓ).T.rel_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.pl ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FiniteLengthSystem.lg U - FiniteLengthSystem.lg (Z i)) 0) ≤
      (A.pl ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ powerLattice A ℓ a (i + 1) ≤ X ⊔ powerLattice A ℓ a i :=
      sup_le_sup_left (powerLattice_anti a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ powerLattice A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.pl ℓ).T.rel_inf]
    refine (rel_level a ha Z i U).trans ((A.pl ℓ).T.rel_mono (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (tower_le a hZ hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : powerLattice A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.pl ℓ).T.rel (W 0) (W r) = (A.pl ℓ).T.rel (W 0) X := by
    refine (A.pl ℓ).T.rel_congr ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have hv : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hv (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.pl ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.pl ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.pl ℓ).T.rel_mono_left inf_le_left X

end AbcNumberFields.DegreeFree.Layer.Bounded
