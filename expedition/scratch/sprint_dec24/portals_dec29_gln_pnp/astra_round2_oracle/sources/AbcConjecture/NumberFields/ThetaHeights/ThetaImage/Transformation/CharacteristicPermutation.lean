module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

variable {g M : ℕ}

def characteristicMatrix (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def characteristicShift (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def characteristicVector (c : Characteristic g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def residueFin (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def vectorCharacteristic (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : Characteristic g M :=
  (fun j => residueFin hM (v (Sum.inl j)), fun j => residueFin hM (v (Sum.inr j)))

def characteristicAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : Characteristic g M) : Characteristic g M :=
  vectorCharacteristic hM
    (characteristicMatrix γ *ᵥ characteristicVector c + ((M / 2 : ℕ) : ℤ) • characteristicShift γ)

theorem residueFin_val (hM : 0 < M) (x : ℤ) : (((residueFin hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [residueFin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem characteristicVector_vectorCharacteristic (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    characteristicVector (vectorCharacteristic hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [characteristicVector, vectorCharacteristic, Sum.elim_inl, Sum.elim_inr,
      residueFin_val]

theorem characteristicVector_mem (c : Characteristic g M) (i : Fin g ⊕ Fin g) :
    0 ≤ characteristicVector c i ∧ characteristicVector c i < M := by
  rcases i with j | j <;> simp only [characteristicVector, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem characteristicVector_injective :
    Function.Injective (characteristicVector : Characteristic g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [characteristicVector, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [characteristicVector, Sum.elim_inr] at this
    exact_mod_cast this

theorem characteristicMatrix_eq (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    characteristicMatrix γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [characteristicMatrix, J, fromBlocks_multiply, fromBlocks_neg]

theorem characteristicMatrix_mul_transpose {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : characteristicMatrix γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc characteristicMatrix γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [characteristicMatrix_eq, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem transpose_mul_characteristicMatrix {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * characteristicMatrix γ = 1 :=
  mul_eq_one_comm.mp (characteristicMatrix_mul_transpose hγ)

private theorem mulVec_modEq {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem modEq_of_characteristicMatrix {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (characteristicMatrix γ *ᵥ v) i ≡ (characteristicMatrix γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := mulVec_modEq γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, transpose_mul_characteristicMatrix hγ, one_mulVec,
    one_mulVec] at this

theorem characteristicAction_injective {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (characteristicAction γ hM) := by
  intro c₁ c₂ h
  apply characteristicVector_injective
  have h' := congrArg characteristicVector h
  simp only [characteristicAction, characteristicVector_vectorCharacteristic] at h'
  funext i
  have hmod : characteristicVector c₁ i ≡ characteristicVector c₂ i [ZMOD M] :=
    modEq_of_characteristicMatrix hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := characteristicVector_mem c₁ i
  have h₂ := characteristicVector_mem c₂ i
  unfold Int.ModEq at hmod
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at hmod

def characteristicEquiv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : Characteristic g M ≃ Characteristic g M :=
  Equiv.ofBijective _ (characteristicAction_injective hγ hM).bijective_of_finite

theorem characteristicEquiv_apply {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : Characteristic g M) :
    characteristicEquiv hγ hM c = characteristicAction γ hM c := rfl


def vectorPair (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def pairVector (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def quarterClassAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  vectorPair fun i => (characteristicMatrix γ *ᵥ pairVector e) i % 2

private theorem pairVector_vectorPair {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    pairVector (vectorPair w) = w := by
  funext i
  rcases i with j | j <;> simp only [pairVector, vectorPair, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem vectorPair_pairVector (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    vectorPair (pairVector e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [vectorPair, pairVector]

private theorem pairVector_mem {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ pairVector e i ∧ pairVector e i < 2 := by
  rcases i with j | j
  · simp only [pairVector, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [pairVector, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem pairVector_eq_of_modEq {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (he' : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, pairVector e i ≡ pairVector e' i [ZMOD 2]) : e = e' := by
  rw [← vectorPair_pairVector e, ← vectorPair_pairVector e']
  congr 1
  funext i
  have h₁ := pairVector_mem he i
  have h₂ := pairVector_mem he' i
  have := h i
  unfold Int.ModEq at this
  omega

theorem quarterClassAction_bijOn {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (quarterClassAction γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      vectorPair (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [vectorPair]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' he' h => ?_, fun e he => ?_⟩
  · apply pairVector_eq_of_modEq he he'
    refine modEq_of_characteristicMatrix hγ fun i => ?_
    have := congrArg pairVector h
    simp only [quarterClassAction, pairVector_vectorPair (hnn _)] at this
    exact congrFun this i
  · refine ⟨vectorPair fun i => (γᵀ *ᵥ pairVector e) i % 2, hmaps _, ?_⟩
    apply pairVector_eq_of_modEq (hmaps _) he
    intro i
    simp only [pairVector_vectorPair (hnn _)]
    have h₁ : (characteristicMatrix γ *ᵥ fun i => (γᵀ *ᵥ pairVector e) i % 2) i ≡
        (characteristicMatrix γ *ᵥ (γᵀ *ᵥ pairVector e)) i [ZMOD 2] :=
      mulVec_modEq _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, characteristicMatrix_mul_transpose hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def quarterClassVector (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem quarterClass_eq (c : Characteristic g M) :
    quarterClass M c = vectorPair (quarterClassVector M (characteristicVector c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [quarterClass, vectorPair, quarterClassVector, characteristicVector, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem isQuarter_iff (c : Characteristic g M) :
    IsQuarter M c ↔ ∀ i, (M : ℤ) ∣ 4 * characteristicVector c i := by
  simp only [IsQuarter, Sum.forall, characteristicVector, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem quarter_characteristicAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : Characteristic g M} (hc : IsQuarter M c) :
    IsQuarter M (characteristicAction γ hM c) ∧
      quarterClass M (characteristicAction γ hM c) = quarterClassAction γ (quarterClass M c) := by
  rw [isQuarter_iff] at hc ⊢
  set v := characteristicVector c
  set L := characteristicMatrix γ
  set s := characteristicShift γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hMh : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have hLq : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, characteristicVector (characteristicAction γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [characteristicAction, characteristicVector_vectorCharacteristic, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have hkey : ∀ i, 4 * characteristicVector (characteristicAction γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination hLq i - 2 * s i * hMh
  refine ⟨fun i => ⟨_, hkey i⟩, ?_⟩
  rw [quarterClass_eq, quarterClass_eq, quarterClassAction,
    pairVector_vectorPair (fun i => by simp only [quarterClassVector]; omega)]
  congr 1
  funext i
  simp only [quarterClassVector]
  rw [hkey i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    mulVec_modEq _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem characteristicEquiv_isTransversal {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (Characteristic g M)) (hT : IsQuarterTransversal M T) :
    IsQuarterTransversal M (T.map (characteristicEquiv hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := quarterClassAction_bijOn hγ
  have hact := fun c (hc : c ∈ T) => quarter_characteristicAction (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, characteristicEquiv_apply, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, characteristicEquiv_apply, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', he', rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn he'
    refine ⟨characteristicEquiv hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [characteristicEquiv_apply, (hact c hc).2]

end AbcNumberFields.ThetaHeights
