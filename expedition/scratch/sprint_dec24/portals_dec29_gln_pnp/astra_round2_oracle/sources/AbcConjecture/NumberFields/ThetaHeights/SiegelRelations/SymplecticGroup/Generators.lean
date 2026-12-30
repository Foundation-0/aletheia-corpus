module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

variable {g : ℕ}

private def generated (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def upperTranslation (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def lowerTranslation (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def blockDiagonal (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma upperTranslation_mem (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    upperTranslation S hS ∈ generated g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma blockDiagonal_mem (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    blockDiagonal U V h ∈ generated g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [blockDiagonal, inv_eq_right_inv h]

private lemma lowerTranslation_mem (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    lowerTranslation S hS ∈ generated g := by
  have hJ : SymplecticGroup.symJ (Fin g) ℤ ∈ generated g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : lowerTranslation S hS = SymplecticGroup.symJ (Fin g) ℤ *
      upperTranslation (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [lowerTranslation, upperTranslation, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem hJ (upperTranslation_mem _ _)) (inv_mem hJ)

private lemma upperTranslation_mulVec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (upperTranslation S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [upperTranslation, fromBlocks_mulVec]

private lemma lowerTranslation_mulVec (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (lowerTranslation S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [lowerTranslation, fromBlocks_mulVec]

private lemma blockDiagonal_mulVec (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (blockDiagonal U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [blockDiagonal, fromBlocks_mulVec]

private def FixesOutside (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma FixesOutside.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : FixesOutside F γ) (hδ : FixesOutside F δ) : FixesOutside F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma sumElim_single_zero (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma sumElim_zero_single (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma row_inr_of_fixes (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sumElim_single_zero, h] at h2
  rw [sumElim_single_zero, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma row_inl_of_fixes (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sumElim_zero_single, h] at h2
  rw [sumElim_zero_single, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def Primitive (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma Primitive.mulVec {v : Fin g ⊕ Fin g → ℤ} (hv : Primitive v)
    (γ : symplecticGroup (Fin g) ℤ) : Primitive (γ.1 *ᵥ v) := by
  intro d hd
  apply hv d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def shiftTop (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  upperTranslation (single i i k) (by simp)

private def shiftBottom (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  lowerTranslation (single i i k) (by simp)

private def shiftAcross (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  blockDiagonal (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma shiftTop_mem (i : Fin g) (k : ℤ) : shiftTop i k ∈ generated g :=
  upperTranslation_mem _ _

private lemma shiftBottom_mem (i : Fin g) (k : ℤ) : shiftBottom i k ∈ generated g :=
  lowerTranslation_mem _ _

private lemma shiftAcross_mem (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    shiftAcross i j k hij ∈ generated g :=
  blockDiagonal_mem _ _ _

private lemma shiftTop_mulVec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (shiftTop i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [shiftTop, upperTranslation_mulVec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma shiftBottom_mulVec (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (shiftBottom i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [shiftBottom, lowerTranslation_mulVec]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma shiftAcross_mulVec (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (shiftAcross i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [shiftAcross, blockDiagonal_mulVec]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma shiftTop_fixes {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    FixesOutside F (shiftTop i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shiftTop_mulVec] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma shiftBottom_fixes {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    FixesOutside F (shiftBottom i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [shiftBottom_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma shiftAcross_fixes {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : FixesOutside F (shiftAcross i j k hij) := by
  intro l hl
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [shiftAcross_mulVec] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hil, hjl]

private def weight (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma weight_lt {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    weight a' c' < weight a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma exists_natAbs_add_mul_lt (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma fixesOutside_one (F : Finset (Fin g)) : FixesOutside F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma descent (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, weight a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      Primitive (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ generated g ∧
        FixesOutside F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ generated g →
      FixesOutside F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → weight a' c' < weight a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ generated g ∧
          FixesOutside F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm hmF hmv hw hs'
    obtain ⟨h, hh, hhF, hhv⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (hmv ▸ hprim.mulVec m)
    exact ⟨h * m, mul_mem hh hm, hhF.mul hmF, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, hmv, hhv]⟩
  have memF : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have supp' : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have hiF := memF i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := exists_natAbs_add_mul_lt (a i) (c i) hci hle
      exact step (shiftTop i k) _ _ (shiftTop_mem i k) (shiftTop_fixes hiF k)
        (shiftTop_mulVec i k a c) (weight_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a hiF (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := exists_natAbs_add_mul_lt (c i) (a i) hai hlt.le
      exact step (shiftBottom i k) _ _ (shiftBottom_mem i k) (shiftBottom_fixes hiF k)
        (shiftBottom_mulVec i k a c) (weight_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, supp' i _ c hiF (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have hiF := memF i (Or.inr hci)
    refine step (shiftBottom i (-1) * shiftTop i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (shiftBottom_mem i _) (shiftTop_mem i _))
      ((shiftBottom_fixes hiF _).mul (shiftTop_fixes hiF _)) ?_
      (weight_lt i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a hiF (fun j hj => (hs j hj).1) j hj,
        supp' i _ c hiF (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, shiftTop_mulVec, shiftBottom_mulVec]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ generated g ∧ FixesOutside F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := exists_natAbs_add_mul_lt (a i) (a j) haj hle
      have hiF := memF i (Or.inl hai)
      have hjF := memF j (Or.inl haj)
      refine step (shiftAcross i j k hij) (a + Pi.single i (k * a j)) 0
        (shiftAcross_mem i j k hij) (shiftAcross_fixes hiF hjF k hij) ?_
        (weight_lt i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a hiF (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [shiftAcross_mulVec]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have hqF := memF q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, fixesOutside_one F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨shiftAcross q p (-1) hqp * shiftAcross p q 1 (Ne.symm hqp),
        mul_mem (shiftAcross_mem _ _ _ _) (shiftAcross_mem _ _ _ _),
        (shiftAcross_fixes hqF hp _ _).mul (shiftAcross_fixes hp hqF _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, shiftAcross_mulVec, shiftAcross_mulVec]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨shiftBottom q 1 * shiftTop q (-2) * shiftBottom q 1,
        mul_mem (mul_mem (shiftBottom_mem _ _) (shiftTop_mem _ _)) (shiftBottom_mem _ _),
        ((shiftBottom_fixes hp _).mul (shiftTop_fixes hp _)).mul (shiftBottom_fixes hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        shiftBottom_mulVec, shiftTop_mulVec, shiftBottom_mulVec]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨shiftAcross q p 1 hqp * shiftAcross p q (-1) (Ne.symm hqp),
        mul_mem (shiftAcross_mem _ _ _ _) (shiftAcross_mem _ _ _ _),
        (shiftAcross_fixes hqF hp _ _).mul (shiftAcross_fixes hp hqF _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, shiftAcross_mulVec, shiftAcross_mulVec]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma exists_to_inr (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ generated g ∧ FixesOutside F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hSdef
  have hS : Sᵀ = S := by
    rw [hSdef, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with hddef
  have hd : d p = 0 := by simp [hddef, he, hcp]
  have hdd : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hdd]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hSdef, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨blockDiagonal _ _ hUV * upperTranslation S hS,
    mul_mem (blockDiagonal_mem _ _ _) (upperTranslation_mem _ _), ?_, ?_, ?_⟩
  · intro j hj
    have hjp : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [hddef, he, (hs j hj).2, Ne.symm hjp]
    have hScol : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [hSdef, he, hjp, Ne.symm hjp, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, blockDiagonal_mulVec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, hScol,
        blockDiagonal_mulVec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm hjp, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, blockDiagonal_mulVec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, hSc, blockDiagonal_mulVec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, hddef, hcp, Pi.single_apply]

private lemma mulVec_sumElim_single_zero (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sumElim_single_zero, mulVec_single_one]; rfl

private lemma mulVec_sumElim_zero_single (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sumElim_zero_single, mulVec_single_one]; rfl

private lemma exists_fix_coordinate (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : FixesOutside F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ generated g ∧ FixesOutside F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with hv
  have hsv : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hv, mulVec_sumElim_single_zero,
      row_inr_of_fixes γ j (hγ j hj).1, row_inl_of_fixes γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : Primitive (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, hv]
    refine Primitive.mulVec (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := descent F p hp _ _ _ rfl hsv hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hv, hv₁]
  have hδF : FixesOutside F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hsw : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single,
      row_inr_of_fixes δ j (hδF j hj).1, row_inl_of_fixes δ j (hδF j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single, row_inr_of_fixes δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := exists_to_inr F p hp _ _ hsw hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_generated_of_fixesOutside (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, FixesOutside F γ → γ ∈ generated g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have hγ1 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mulVec_sumElim_single_zero, sumElim_single_zero] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mulVec_sumElim_zero_single, sumElim_zero_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [hγ1]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, hhF, h₁, h₂⟩ :=
      exists_fix_coordinate _ p (Finset.mem_insert_self p F) γ hγ
    have hF : FixesOutside F (h * γ) := by
      intro j hj
      by_cases hjp : j = p
      · subst hjp; exact ⟨h₁, h₂⟩
      · exact (hhF.mul hγ) j (by simp [hjp, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem symplecticGenerators_holds : SymplecticGenerators := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact mem_generated_of_fixesOutside Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end AbcNumberFields.ThetaHeights
