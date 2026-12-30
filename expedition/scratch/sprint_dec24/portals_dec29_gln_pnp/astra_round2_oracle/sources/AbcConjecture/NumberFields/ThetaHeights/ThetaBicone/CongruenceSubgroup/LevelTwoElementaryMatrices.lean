module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.LevelTwo

open Matrix

variable {g : ℕ}

lemma congruentOne_two_iff {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    CongruentOne 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [CongruentOne, Nat.cast_ofNat]

lemma congruentOne_two_mul {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : CongruentOne 2 M) (hN : CongruentOne 2 N) : CongruentOne 2 (M * N) := by
  rw [congruentOne_two_iff] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma congruentOne_two_of_mul_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : CongruentOne 2 M) : CongruentOne 2 N := by
  rw [congruentOne_two_iff] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma two_dvd_mulVec_sub {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : CongruentOne 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((congruentOne_two_iff.1 hM) x k).mul_right _

lemma LevelTwoGenerator.congruentOne {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : LevelTwoGenerator γ) : CongruentOne 2 γ := by
  rw [congruentOne_two_iff]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, hU2, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := congruentOne_two_iff.1 (congruentOne_two_of_mul_eq_one (nonsing_inv_mul U hU) hU2)
    have hU2' := congruentOne_two_iff.1 hU2
    rintro (i | i) (j | j)
    · simpa [one_apply] using hU2' i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def levelTwoGenerated (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | LevelTwoGenerator γ.1}

lemma levelTwoGenerated_congruentOne {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ levelTwoGenerated g) : CongruentOne 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact LevelTwoGenerator.congruentOne hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact congruentOne_two_mul hx hy
  | inv x _ hx =>
    refine congruentOne_two_of_mul_eq_one ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma LevelTwoGenerator.inv {γ : symplecticGroup (Fin g) ℤ} (h : LevelTwoGenerator γ.1) :
    LevelTwoGenerator (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, hU2, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      congruentOne_two_of_mul_eq_one (nonsing_inv_mul U hU) hU2, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma mem_closure_of_mem {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ levelTwoGenerated g) :
    γ.1 ∈ Submonoid.closure {δ | LevelTwoGenerator δ} := by
  rw [levelTwoGenerated, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := LevelTwoGenerator.inv (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def upperTranslation (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def lowerTranslation (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def blockDiagonal (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma upperTranslation_mem (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : upperTranslation S hS ∈ levelTwoGenerated g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma lowerTranslation_mem (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : lowerTranslation S hS ∈ levelTwoGenerated g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma blockDiagonal_mem (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : CongruentOne 2 U) : blockDiagonal U V h ∈ levelTwoGenerated g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [blockDiagonal, inv_eq_right_inv h]⟩))

lemma upperTranslation_mulVec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (upperTranslation S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [upperTranslation, fromBlocks_mulVec]

lemma lowerTranslation_mulVec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (lowerTranslation S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [lowerTranslation, fromBlocks_mulVec]

lemma blockDiagonal_mulVec (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (blockDiagonal U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [blockDiagonal, fromBlocks_mulVec]

def FixesOutside (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma FixesOutside.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : FixesOutside F γ) (hδ : FixesOutside F δ) : FixesOutside F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma fixesOutside_one (F : Finset (Fin g)) : FixesOutside F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma sumElim_single_zero (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma sumElim_zero_single (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma row_inr_of_fixes (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sumElim_single_zero, h] at h2
  rw [sumElim_single_zero, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma row_inl_of_fixes (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sumElim_zero_single, h] at h2
  rw [sumElim_zero_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma FixesOutside.mulVec_apply {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : FixesOutside F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, row_inl_of_fixes γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, row_inr_of_fixes γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def Primitive (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma Primitive.mulVec {v : Fin g ⊕ Fin g → ℤ} (hv : Primitive v)
    (γ : symplecticGroup (Fin g) ℤ) : Primitive (γ.1 *ᵥ v) := by
  intro d hd
  apply hv d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma mulVec_sumElim_single_zero (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sumElim_single_zero, mulVec_single_one]; rfl

lemma mulVec_sumElim_zero_single (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sumElim_zero_single, mulVec_single_one]; rfl

def shiftTop (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  upperTranslation (single i i (2 * k)) (by simp)

def shiftBottom (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  lowerTranslation (single i i (2 * k)) (by simp)

def crossTop (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  upperTranslation (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def crossBottom (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  lowerTranslation (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def shiftAcross (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  blockDiagonal (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def flipSign (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  blockDiagonal (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma shiftTop_mem (i : Fin g) (k : ℤ) : shiftTop i k ∈ levelTwoGenerated g :=
  upperTranslation_mem _ (single i i k) _ (by simp) (by simp [smul_single])

lemma shiftBottom_mem (i : Fin g) (k : ℤ) : shiftBottom i k ∈ levelTwoGenerated g :=
  lowerTranslation_mem _ (single i i k) _ (by simp) (by simp [smul_single])

lemma crossTop_mem (i j : Fin g) (k : ℤ) : crossTop i j k ∈ levelTwoGenerated g :=
  upperTranslation_mem _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma crossBottom_mem (i j : Fin g) (k : ℤ) : crossBottom i j k ∈ levelTwoGenerated g :=
  lowerTranslation_mem _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma shiftAcross_mem (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    shiftAcross i j k hij ∈ levelTwoGenerated g := by
  refine blockDiagonal_mem _ _ _ (congruentOne_two_iff.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma flipSign_mem (p : Fin g) : flipSign p ∈ levelTwoGenerated g := by
  refine blockDiagonal_mem _ _ _ (congruentOne_two_iff.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma shiftTop_mulVec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (shiftTop i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [shiftTop, upperTranslation_mulVec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma shiftBottom_mulVec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (shiftBottom i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [shiftBottom, lowerTranslation_mulVec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma crossTop_mulVec (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (crossTop i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [crossTop, upperTranslation_mulVec]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma crossBottom_mulVec (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (crossBottom i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [crossBottom, lowerTranslation_mulVec]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma shiftAcross_mulVec (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (shiftAcross i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [shiftAcross, blockDiagonal_mulVec]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma flipSign_mulVec (p : Fin g) (a c : Fin g → ℤ) :
    (flipSign p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [flipSign, blockDiagonal_mulVec]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma shiftTop_fixes {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    FixesOutside F (shiftTop i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shiftTop_mulVec] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma shiftBottom_fixes {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    FixesOutside F (shiftBottom i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shiftBottom_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma crossTop_fixes {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : FixesOutside F (crossTop i j k) := by
  intro l hl
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [crossTop_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hil, hjl]

lemma crossBottom_fixes {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : FixesOutside F (crossBottom i j k) := by
  intro l hl
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [crossBottom_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hil, hjl]

lemma shiftAcross_fixes {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : FixesOutside F (shiftAcross i j k hij) := by
  intro l hl
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [shiftAcross_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hil, hjl]

lemma flipSign_fixes {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    FixesOutside F (flipSign p) := by
  intro l hl
  have hpl : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [flipSign_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hpl]

end AbcNumberFields.ThetaHeights.LevelTwo
