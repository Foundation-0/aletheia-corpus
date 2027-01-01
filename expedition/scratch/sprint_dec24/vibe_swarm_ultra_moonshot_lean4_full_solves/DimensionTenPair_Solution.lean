import Mathlib

namespace OAI

noncomputable section
open scoped Matrix ComplexOrder
open Matrix Complex
namespace DimensionTen

def blocksZ : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ :=
  ![ ![ ![6,0,0,0], ![0,6,0,0], ![0,0,6,0], ![0,0,0,6], ![0,0,0,0], ![0,0,0,0] ],
     ![ ![-12,0,0,0], ![0,-6,0,0], ![0,0,6,0], ![0,0,0,12], ![-6,0,6,6], ![-6,-6,6,0] ],
     ![ ![0,6,-2,0], ![6,6,0,2], ![-2,0,10,0], ![0,2,0,24], ![0,0,0,6], ![0,-6,6,-6] ],
     ![ ![0,0,-4,-3], ![0,-2,-3,-4], ![-4,-3,11,6], ![-3,-4,6,25], ![6,6,0,0], ![0,-6,6,6] ] ]

def blocks (i : Fin 4) : Matrix (Fin 6) (Fin 4) ℂ :=
  (blocksZ i).map (Int.castRingHom ℂ)

def pencilMap (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, A i j • ((blocks i)ᵀ * blocks j)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsComplexLinear {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  (∀ A B, F (A + B) = F A + F B) ∧
  (∀ (c : ℂ) A, F (c • A) = c • F A)

def amplify {a b : ℕ} (F : Mat a → Mat b) (k : ℕ)
    (X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    Matrix (Fin k × Fin b) (Fin k × Fin b) ℂ :=
  fun u v => F (fun i j => X (u.1, i) (v.1, j)) u.2 v.2

def CompletelyPositive {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → (amplify F k X).PosSemidef

def PPT {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  IsComplexLinear F ∧ CompletelyPositive F ∧
    CompletelyPositive (fun X => (F X)ᵀ)

def separable {a b : ℕ} (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Mat a, ∃ B : Fin r → Mat b,
    (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧
    X = ∑ i, Matrix.kronecker (A i) (B i)

def EntanglementBreaking {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  CompletelyPositive F ∧
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → separable (amplify F k X)

def choi {a b : ℕ} (F : Mat a → Mat b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  fun u v => F (Matrix.single u.1 v.1 1) u.2 v.2

def tensorMap {a b c d : ℕ} (F : Mat a → Mat b) (G : Mat c → Mat d)
    (X : Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ) :
    Matrix (Fin b × Fin d) (Fin b × Fin d) ℂ :=
  ∑ i : Fin c, ∑ j : Fin c,
    Matrix.kronecker (F (fun a b => X (a, i) (b, j))) (G (Matrix.single i j 1))

def hsAdjoint {a b : ℕ} (F : Mat a → Mat b) (Y : Mat b) : Mat a :=
  fun i j => ∑ u : Fin b, ∑ v : Fin b, star (F (Matrix.single i j 1) u v) * Y u v

def symmetricPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)]

def exteriorPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def symmetricIsometry : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ :=
  fun ij a =>
    let p := (symmetricPairs a).1
    let q := (symmetricPairs a).2
    if p = q then (if ij = (p,p) then 1 else 0)
    else ((if ij = (p,q) then 1 else 0) + (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def exteriorIsometry : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ :=
  fun ij a =>
    let p := (exteriorPairs a).1
    let q := (exteriorPairs a).2
    ((if ij = (p,q) then 1 else 0) - (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def hodgeComplement : Mat 6 :=
  ![ ![0,0,0,0,0,1], ![0,0,0,0,-1,0], ![0,0,0,1,0,0],
     ![0,0,1,0,0,0], ![0,-1,0,0,0,0], ![1,0,0,0,0,0] ]

def firstSix : Matrix (Fin 10) (Fin 6) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

def exteriorMap (A : Mat 10) : Mat 6 :=
  exteriorIsometryᴴ *
    tensorMap pencilMap pencilMap (symmetricIsometry * A * symmetricIsometryᴴ) *
      exteriorIsometry

def complementaryMap (A : Mat 10) : Mat 6 :=
  hodgeComplement * (exteriorMap A)ᵀ * hodgeComplementᴴ

def phiOne (A : Mat 10) : Mat 10 :=
  firstSix * exteriorMap Aᵀ * firstSixᴴ

def phiTwo (B : Mat 10) : Mat 10 :=
  hsAdjoint complementaryMap (firstSixᴴ * B * firstSix)

def compositeChoi : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ :=
  choi (phiTwo ∘ phiOne)

def productVector {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun ij => u ij.1 * v ij.2

/- uncompiled_source. General reductions for the specified pair. -/
namespace PairLemmas

variable {a b : ℕ} {ι : Type} [Fintype ι]

def krausMap (K : ι → Matrix (Fin b) (Fin a) ℂ) (X : Mat a) : Mat b :=
  ∑ r, K r * X * (K r)ᴴ

theorem linear_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    IsComplexLinear (krausMap K) := by
  constructor
  · intro X Y
    simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  · intro c X
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem amplify_conjugation (L : Matrix (Fin b) (Fin a) ℂ) (k : ℕ)
    (X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    amplify (fun Y : Mat a => L * Y * Lᴴ) k X =
      Matrix.kronecker (1 : Mat k) L * X * (Matrix.kronecker (1 : Mat k) L)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, u⟩ ⟨j, v⟩
  simp only [amplify, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ h
      simp [Ne.symm h]
    · simp
  · intro t _ h
    simp [Ne.symm h]
  · simp

theorem cp_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    CompletelyPositive (krausMap K) := by
  intro k _ X hX
  have hs : amplify (krausMap K) k X =
      ∑ r, amplify (fun Y : Mat a => K r * Y * (K r)ᴴ) k X := by
    apply Matrix.ext
    intro i j
    simp only [amplify, krausMap, Matrix.sum_apply]
  rw [hs]
  apply Matrix.posSemidef_sum
  intro r _
  rw [amplify_conjugation]
  exact hX.mul_mul_conjTranspose_same _

theorem ppt_of_symmetric_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ)
    (hs : ∀ X, (krausMap K X)ᵀ = krausMap K X) :
    PPT (krausMap K) := by
  refine ⟨linear_kraus K, cp_kraus K, ?_⟩
  have h : (fun X => (krausMap K X)ᵀ) = krausMap K := funext hs
  rw [h]
  exact cp_kraus K

/-- The product test uses the bilinear dot product. -/
theorem exclude_products {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (Z : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ)
    (hs : ∀ u : Fin 10 → ℂ, u ≠ 0 → ∀ s : Finset (Fin m),
      (∀ r ∈ s, q r ⬝ᵥ u = 0) → s.card ≤ 9)
    (hann : ∀ r w, productVector (q r) (q r) ⬝ᵥ (Z *ᵥ w) = 0) :
    ∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
      Z *ᵥ w = productVector u v → u = 0 ∨ v = 0 := by
  classical
  intro u v w hw
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  by_contra hv
  have hp (r : Fin m) : q r ⬝ᵥ u = 0 ∨ q r ⬝ᵥ v = 0 := by
    have h := hann r w
    rw [hw] at h
    apply mul_eq_zero.mp
    rw [← h]
    simp only [dotProduct, productVector, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  let U := Finset.univ.filter (fun r => q r ⬝ᵥ u = 0)
  let V := Finset.univ.filter (fun r => q r ⬝ᵥ v = 0)
  have hU := hs u hu U (fun r hr => (Finset.mem_filter.mp hr).2)
  have hV := hs v hv V (fun r hr => (Finset.mem_filter.mp hr).2)
  have hcov : Finset.univ ⊆ U ∪ V := by
    intro r _
    simpa only [U, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] using hp r
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le U V)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem gram_range {α β : Type} [Fintype α] [Fintype β] (T : Matrix α β ℂ) :
    LinearMap.range (T * Tᴴ).mulVecLin = LinearMap.range T.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact Matrix.rank_self_mul_conjTranspose T

/-- A separable matrix has a Gram factor with product columns. -/
theorem not_separable_of_exclusion
    (Z : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (hne : Z ≠ 0)
    (hexcl : ∀ u : Fin a → ℂ, ∀ v : Fin b → ℂ, ∀ w : Fin a × Fin b → ℂ,
      Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) : ¬ separable Z := by
  classical
  rintro ⟨r, A, B, h, hZ⟩
  choose m x hx using fun i : Fin r => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (h i).1
  choose n y hy using fun i : Fin r => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (h i).2
  let T : Matrix (Fin a × Fin b) (Σ i : Fin r, Fin (m i) × Fin (n i)) ℂ :=
    fun p t => productVector (x t.1 t.2.1) (y t.1 t.2.2) p
  have hT : Z = T * Tᴴ := by
    rw [hZ]
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, hx, hy, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type, T, productVector, star_mul]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hr : LinearMap.range Z.mulVecLin = LinearMap.range T.mulVecLin := by
    rw [hT, gram_range]
  have hzero : T = 0 := by
    apply Matrix.ext
    intro p t
    have hmem : T.col t ∈ LinearMap.range Z.mulVecLin := by
      rw [hr, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    change Z *ᵥ w = productVector (x t.1 t.2.1) (y t.1 t.2.2) at hw
    change x t.1 t.2.1 p.1 * y t.1 t.2.2 p.2 = 0
    rcases hexcl _ _ w hw with hx0 | hy0
    · simp [hx0]
    · simp [hy0]
  apply hne
  rw [hT, hzero, Matrix.zero_mul]

theorem separable_choi_of_eb (F : Mat a → Mat b) (ha : 0 < a)
    (h : EntanglementBreaking F) : separable (choi F) := by
  let d : Fin a × Fin a → ℂ := fun ij => if ij.1 = ij.2 then 1 else 0
  have hblock (i j : Fin a) :
      ((fun p q => Matrix.vecMulVec d (star d) (i, p) (j, q)) : Mat a) =
        Matrix.single i j 1 := by
    apply Matrix.ext
    intro p q
    by_cases hi : i = p <;> by_cases hj : j = q <;>
      simp [Matrix.vecMulVec_apply, d, Matrix.single_apply, hi, hj]
  have heq : amplify F a (Matrix.vecMulVec d (star d)) = choi F := by
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    change F (fun p q => Matrix.vecMulVec d (star d) (i, p) (j, q)) u v =
      F (Matrix.single i j 1) u v
    rw [hblock]
  rw [← heq]
  exact h.2 a ha _ (Matrix.posSemidef_vecMulVec_self_star d)

theorem not_eb_of_exclusion (F : Mat a → Mat b) (ha : 0 < a) (hne : choi F ≠ 0)
    (hexcl : ∀ u : Fin a → ℂ, ∀ v : Fin b → ℂ, ∀ w : Fin a × Fin b → ℂ,
      choi F *ᵥ w = productVector u v → u = 0 ∨ v = 0) : ¬ EntanglementBreaking F :=
  fun h => not_separable_of_exclusion (choi F) hne hexcl (separable_choi_of_eb F ha h)

/-- Any ten vanishing tests would give a nonsingular matrix with a nonzero kernel. -/
theorem nine_zeros_of_det {m : ℕ} (q : Fin m → Fin 10 → ℂ)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0) :
    ∀ u : Fin 10 → ℂ, u ≠ 0 → ∀ s : Finset (Fin m),
      (∀ r ∈ s, q r ⬝ᵥ u = 0) → s.card ≤ 9 := by
  intro u hu s hs
  by_contra h
  have hc : Fintype.card (Fin 10) ≤ s.card := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hc
  apply hu
  apply Matrix.eq_zero_of_mulVec_eq_zero (hdet e e.injective)
  funext i
  change q (e i) ⬝ᵥ u = 0
  exact hs (e i) (he ⟨i, rfl⟩)

/-- Bilinear tests on the columns propagate to the entire Gram range. -/
theorem annihilate_gram {α : Type} [Fintype α] (T : Matrix α ι ℂ)
    (z : α → ℂ) (h : ∀ t, z ⬝ᵥ T.col t = 0) (w : α → ℂ) :
    z ⬝ᵥ ((T * Tᴴ) *ᵥ w) = 0 := by
  have hz : z ᵥ* T = 0 := by
    funext t
    rw [Matrix.vecMul_apply]
    exact h t
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hz, zero_dotProduct]

/-- The first coordinate of a Choi index is the input coordinate. -/
def choiFactor (K : ι → Matrix (Fin b) (Fin a) ℂ) : Matrix (Fin a × Fin b) ι ℂ :=
  Matrix.of fun (p : Fin a × Fin b) t => K t p.2 p.1

theorem choi_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    choi (krausMap K) = choiFactor K * (choiFactor K)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, u⟩ ⟨j, v⟩
  change (∑ t, K t * (Matrix.single i j 1 : Mat a) * (K t)ᴴ) u v =
    (choiFactor K * (choiFactor K)ᴴ) (i, u) (j, v)
  rw [Matrix.sum_apply, Matrix.mul_apply (M := choiFactor K)]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply,
      choiFactor, Matrix.of_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j u k hk (K t), zero_mul]
  · simp

theorem choi_kraus_ne_zero (K : ι → Matrix (Fin b) (Fin a) ℂ) (hK : K ≠ 0) :
    choi (krausMap K) ≠ 0 := by
  rw [choi_kraus, ne_eq, Matrix.self_mul_conjTranspose_eq_zero]
  intro h
  apply hK
  funext t
  apply Matrix.ext
  intro u i
  exact congrArg (fun T : Matrix (Fin a × Fin b) ι ℂ => T (i, u) t) h

theorem quadratic_column (K : ι → Mat a) (x : Fin a → ℂ) (t : ι) :
    productVector x x ⬝ᵥ (choiFactor K).col t = x ⬝ᵥ (K t *ᵥ x) := by
  simp only [dotProduct, Fintype.sum_prod_type, productVector, Matrix.col_apply,
    choiFactor, Matrix.of_apply, Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- The remaining inputs are a nonzero Kraus family, the minors and the quadratic tests. -/
theorem kraus_product_obstruction {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (K : ι → Mat 10) (hK : K ≠ 0)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0)
    (htest : ∀ r t, q r ⬝ᵥ (K t *ᵥ q r) = 0) :
    choi (krausMap K) ≠ 0 ∧
    (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
      choi (krausMap K) *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
    ¬ EntanglementBreaking (krausMap K) := by
  have hn := choi_kraus_ne_zero K hK
  have he := exclude_products hm q (choi (krausMap K)) (nine_zeros_of_det q hdet)
    (by
      intro r w
      rw [choi_kraus]
      exact annihilate_gram (choiFactor K) (productVector (q r) (q r))
        (fun t => (quadratic_column K (q r) t).trans (htest r t)) w)
  exact ⟨hn, he, not_eb_of_exclusion (krausMap K) (by norm_num) hn he⟩


variable {c : ℕ} {κ : Type} [Fintype κ]

theorem comp_kraus (L : κ → Matrix (Fin c) (Fin b) ℂ) (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    krausMap L ∘ krausMap K = krausMap (fun rs : κ × ι => L rs.1 * K rs.2) := by
  funext X
  simp only [Function.comp_apply, krausMap, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem choi_comp_kraus (L : κ → Matrix (Fin c) (Fin b) ℂ)
    (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    choi (krausMap L ∘ krausMap K) =
      choiFactor (fun rs : κ × ι => L rs.1 * K rs.2) *
        (choiFactor (fun rs : κ × ι => L rs.1 * K rs.2))ᴴ := by
  rw [comp_kraus, choi_kraus]

/-- A certificate interface for the prescribed maps. The matrix identities,
    the nonzero entry and the tests are required inputs. -/
theorem pair_from_certificates {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (K : ι → Mat 10) (L : κ → Mat 10)
    (hK : phiOne = krausMap K) (hL : phiTwo = krausMap L)
    (sK : ∀ X, (krausMap K X)ᵀ = krausMap K X)
    (sL : ∀ X, (krausMap L X)ᵀ = krausMap L X)
    (hn : ∃ r s i j, (L r * K s) i j ≠ 0)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0)
    (htest : ∀ t r s, q t ⬝ᵥ ((L r * K s) *ᵥ q t) = 0) :
    PPT phiOne ∧ PPT phiTwo ∧
      compositeChoi ≠ 0 ∧
      (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
        compositeChoi *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
      ¬ EntanglementBreaking (phiTwo ∘ phiOne) := by
  unfold compositeChoi
  rw [hK, hL, comp_kraus]
  refine ⟨ppt_of_symmetric_kraus K sK, ppt_of_symmetric_kraus L sL,
    kraus_product_obstruction hm q (fun rs : κ × ι => L rs.1 * K rs.2) ?_
      hdet (fun t rs => htest t rs.1 rs.2)⟩
  obtain ⟨r, s, i, j, h⟩ := hn
  intro he
  exact h (congrArg (fun F : κ × ι → Mat 10 => F (r, s) i j) he)

/- Keep both orders of the two pencil indices. This avoids any choice of
   representatives or square-root cancellation in the positivity proof. -/
set_option maxHeartbeats 1200000

def pencilK (r : Fin 6) : Mat 4 := Matrix.of fun u i => blocks i r u

theorem blocks_real (i : Fin 4) (r : Fin 6) (u : Fin 4) :
    star (blocks i r u) = blocks i r u := by
  change star ((blocksZ i r u : ℤ) : ℂ) = ((blocksZ i r u : ℤ) : ℂ)
  exact star_intCast _

theorem pencil_kraus : pencilMap = krausMap pencilK := by
  funext X
  apply Matrix.ext
  intro u v
  simp only [pencilMap, krausMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, pencilK,
    Matrix.of_apply, blocks_real, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Ordinary finite decision checks the 256 integer entries after expanding
    the six summands. All lifting to the complex numbers is separate. -/
theorem pencil_integer :
    ∀ i j u v : Fin 4,
      (∑ r : Fin 6, blocksZ i r v * blocksZ j r u) =
      (∑ r : Fin 6, blocksZ i r u * blocksZ j r v) := by
  simp only [Fin.sum_univ_six]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem blocks_symmetric (i j : Fin 4) :
    ((blocks i)ᵀ * blocks j)ᵀ = (blocks i)ᵀ * blocks j := by
  apply Matrix.ext
  intro u v
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  change (∑ r, (blocksZ i r v : ℂ) * (blocksZ j r u : ℂ)) =
    (∑ r, (blocksZ i r u : ℂ) * (blocksZ j r v : ℂ))
  simpa only [Int.cast_sum, Int.cast_mul] using
    congrArg (fun z : ℤ => (z : ℂ)) (pencil_integer i j u v)

theorem pencil_output (X : Mat 4) : (pencilMap X)ᵀ = pencilMap X := by
  simp only [pencilMap, Matrix.transpose_sum, Matrix.transpose_smul, blocks_symmetric]

theorem pencil_input (X : Mat 4) : pencilMap Xᵀ = pencilMap X := by
  calc
    _ = (pencilMap X)ᵀ := by
      simp only [pencilMap, Matrix.transpose_apply, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Finset.sum_comm]
    _ = _ := pencil_output X

abbrev FourSquare := Fin 4 × Fin 4
abbrev OrderedRows := Fin 6 × Fin 6

def tensorK (r : OrderedRows) : Matrix FourSquare FourSquare ℂ :=
  Matrix.kronecker (pencilK r.1) (pencilK r.2)

def slice (X : Matrix FourSquare FourSquare ℂ) (i j : Fin 4) : Mat 4 :=
  Matrix.of fun a b => X (a, i) (b, j)

theorem slice_sum (X : Matrix FourSquare FourSquare ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      Matrix.kronecker (slice X i j) (Matrix.single i j 1 : Mat 4)) = X := by
  apply Matrix.ext
  rintro ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [slice]
    · intro j _ hj
      rw [Matrix.single_apply_of_col_ne u u hj 1, mul_zero]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.single_apply_of_row_ne hi j v 1, mul_zero]
  · simp

theorem tensor_piece (A B : Mat 4) :
    Matrix.kronecker (pencilMap A) (pencilMap B) =
      ∑ r : OrderedRows, tensorK r * Matrix.kronecker A B * (tensorK r)ᴴ := by
  rw [pencil_kraus]
  apply Matrix.ext
  rintro ⟨a, u⟩ ⟨b, v⟩
  simp only [krausMap, tensorK, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.sum_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem tensor_kraus (X : Matrix FourSquare FourSquare ℂ) :
    tensorMap pencilMap pencilMap X = ∑ r : OrderedRows, tensorK r * X * (tensorK r)ᴴ := by
  change (∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice X i j))
    (pencilMap (Matrix.single i j 1))) = _
  simp only [tensor_piece]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp only [← Matrix.sum_mul, ← Matrix.mul_sum, slice_sum]

theorem tensor_output (X : Matrix FourSquare FourSquare ℂ) :
    (tensorMap pencilMap pencilMap X)ᵀ = tensorMap pencilMap pencilMap X := by
  have h (A B : Mat 4) :
      (Matrix.kronecker (pencilMap A) (pencilMap B))ᵀ =
        Matrix.kronecker (pencilMap A) (pencilMap B) := by
    change Matrix.kronecker (pencilMap A)ᵀ (pencilMap B)ᵀ = _
    rw [pencil_output, pencil_output]
  simp only [tensorMap, Matrix.transpose_sum, h]

theorem tensor_input (X : Matrix FourSquare FourSquare ℂ) :
    tensorMap pencilMap pencilMap Xᵀ = tensorMap pencilMap pencilMap X := by
  have h (i j : Fin 4) : slice Xᵀ i j = (slice X j i)ᵀ := rfl
  have h' (i j : Fin 4) : pencilMap (Matrix.single i j 1) =
      pencilMap (Matrix.single j i 1) := by
    simpa only [Matrix.transpose_single] using pencil_input (Matrix.single j i 1)
  change (∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice Xᵀ i j))
    (pencilMap (Matrix.single i j 1))) =
      ∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice X i j))
        (pencilMap (Matrix.single i j 1))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [h, pencil_input, h' i j]

theorem symmetric_real : symmetricIsometryᴴ = symmetricIsometryᵀ := by
  apply Matrix.ext
  intro a ij
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, symmetricIsometry]
  split_ifs <;> simp [Complex.star_def]

theorem exterior_real : exteriorIsometryᴴ = exteriorIsometryᵀ := by
  apply Matrix.ext
  intro a ij
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, exteriorIsometry]
  split_ifs <;> simp [Complex.star_def]

theorem first_real : firstSixᴴ = firstSixᵀ := by
  apply Matrix.ext
  intro a i
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, firstSix]
  split_ifs <;> simp

theorem exterior_output (X : Mat 10) : (exteriorMap X)ᵀ = exteriorMap X := by
  simp only [exteriorMap, exterior_real, Matrix.transpose_mul, Matrix.transpose_transpose,
    tensor_output, Matrix.mul_assoc]

theorem exterior_input (X : Mat 10) : exteriorMap Xᵀ = exteriorMap X := by
  have h : symmetricIsometry * Xᵀ * symmetricIsometryᴴ =
      (symmetricIsometry * X * symmetricIsometryᴴ)ᵀ := by
    simp only [symmetric_real, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  unfold exteriorMap
  rw [h, tensor_input]

def exteriorK (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  exteriorIsometryᴴ * tensorK r * symmetricIsometry

theorem exterior_kraus : exteriorMap = krausMap exteriorK := by
  funext X
  simp only [exteriorMap, tensor_kraus, krausMap, exteriorK, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def complementK (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  hodgeComplement * exteriorK r

theorem complement_kraus : complementaryMap = krausMap complementK := by
  funext X
  unfold complementaryMap
  rw [exterior_output, exterior_kraus]
  simp only [krausMap, complementK, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem adjoint_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) (Y : Mat b) :
    hsAdjoint (krausMap K) Y = krausMap (fun t => (K t)ᴴ) Y := by
  have h (i j : Fin a) (u v : Fin b) :
      krausMap K (Matrix.single i j 1) u v = ∑ t, K t u i * star (K t v j) := by
    change choi (krausMap K) (i, u) (j, v) = _
    rw [choi_kraus, Matrix.mul_apply] <;> rfl
  apply Matrix.ext
  intro i j
  change (∑ u, ∑ v, star (krausMap K (Matrix.single i j 1) u v) * Y u v) =
    (∑ t, (K t)ᴴ * Y * ((K t)ᴴ)ᴴ) i j
  simp only [h, star_sum, star_mul, star_star, Finset.sum_mul, Matrix.sum_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  refine Finset.sum_congr rfl ?_
  intro u _
  ring

def firstK (r : OrderedRows) : Mat 10 := firstSix * exteriorK r

def secondK (r : OrderedRows) : Mat 10 := (complementK r)ᴴ * firstSixᴴ

theorem first_kraus : phiOne = krausMap firstK := by
  funext X
  simp only [phiOne, exterior_input, exterior_output]
  rw [exterior_kraus]
  simp only [krausMap, firstK, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem second_kraus : phiTwo = krausMap secondK := by
  funext X
  unfold phiTwo
  rw [complement_kraus, adjoint_kraus]
  simp only [krausMap, secondK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem first_output (X : Mat 10) : (phiOne X)ᵀ = phiOne X := by
  simp only [phiOne, first_real, Matrix.transpose_mul, Matrix.transpose_transpose,
    exterior_output, Matrix.mul_assoc]

theorem second_output (X : Mat 10) : (phiTwo X)ᵀ = phiTwo X := by
  have h (i j : Fin 10) : complementaryMap (Matrix.single j i 1) =
      complementaryMap (Matrix.single i j 1) := by
    have he := exterior_input (Matrix.single i j 1)
    rw [Matrix.transpose_single] at he
    unfold complementaryMap
    rw [he]
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, phiTwo, hsAdjoint, h i j]

theorem fixed_ppt : PPT phiOne ∧ PPT phiTwo := by
  constructor
  · rw [first_kraus]
    exact ppt_of_symmetric_kraus firstK (fun X => by rw [← first_kraus, first_output])
  · rw [second_kraus]
    exact ppt_of_symmetric_kraus secondK (fun X => by rw [← second_kraus, second_output])

/- Integer coordinates for the two projections. The common factor in
   weight keeps both orders of a pair in the same family. -/
def alternatingZ (r : OrderedRows) (ij uv : FourSquare) : ℤ :=
  blocksZ ij.1 r.1 uv.1 * blocksZ ij.2 r.2 uv.2 -
    blocksZ ij.1 r.1 uv.2 * blocksZ ij.2 r.2 uv.1

def wedgeZ (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℤ :=
  Matrix.of fun k i =>
    let p := symmetricPairs i
    let u := exteriorPairs k
    if p.1 = p.2 then alternatingZ r p u
    else alternatingZ r p u + alternatingZ r (p.2, p.1) u

def wedgeC (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  Matrix.of fun k i => (wedgeZ r k i : ℂ)

def weight (i : Fin 10) : ℂ :=
  (Real.sqrt 2 : ℂ) * (if (symmetricPairs i).1 = (symmetricPairs i).2 then 1
    else (Real.sqrt 2 : ℂ))

def unscale : Mat 10 := Matrix.diagonal fun i => (weight i)⁻¹

theorem weight_ne (i : Fin 10) : weight i ≠ 0 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  unfold weight
  split_ifs <;> simp [h]

theorem unscale_real : unscaleᴴ = unscale := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp only [unscale, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, weight]
    split_ifs <;> simp [Complex.star_def]
  · simp [unscale, Matrix.diagonal_apply, h, Ne.symm h]

theorem exterior_row (r : OrderedRows) (k : Fin 6) (ij : FourSquare) :
    (exteriorIsometryᴴ * tensorK r) k ij =
      (alternatingZ r ij (exteriorPairs k) : ℂ) / (Real.sqrt 2 : ℂ) := by
  rw [exterior_real, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, exteriorIsometry, div_mul_eq_mul_div, ← Finset.sum_div,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [alternatingZ, Int.cast_sub, Int.cast_mul]
  <;> rfl

theorem exterior_integer (r : OrderedRows) : exteriorK r = wedgeC r * unscale := by
  apply Matrix.ext
  intro k i
  unfold exteriorK unscale
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  obtain ⟨a, b, hab⟩ : ∃ a b, symmetricPairs i = (a, b) :=
    ⟨(symmetricPairs i).1, (symmetricPairs i).2, rfl⟩
  by_cases h : a = b
  · subst b
    simp only [symmetricIsometry, hab, if_pos rfl, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, exterior_row, wedgeC, Matrix.of_apply,
      wedgeZ, weight, div_eq_mul_inv]
  · simp only [symmetricIsometry, hab, if_neg h, ← mul_div_assoc, ← Finset.sum_div, mul_add,
      mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, exterior_row, wedgeC, Matrix.of_apply, wedgeZ, weight,
      Int.cast_add]
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem firstSix_isometry : firstSixᴴ * firstSix = 1 := by
  apply Matrix.ext
  intro i j
  let t : Fin 10 := ⟨i.val, by omega⟩
  rw [first_real, Matrix.mul_apply, Finset.sum_eq_single t]
  · simp [Matrix.one_apply, firstSix, t, Fin.ext_iff]
  · intro k _ hk
    have h : k.val ≠ i.val := fun e => hk (Fin.ext e)
    simp [firstSix, h]
  · simp

def testForm (r s : OrderedRows) : Mat 10 :=
  (wedgeC r)ᴴ * hodgeComplementᴴ * wedgeC s

theorem product_formula (r s : OrderedRows) :
    secondK r * firstK s = unscale * testForm r s * unscale := by
  unfold firstK secondK
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc firstSixᴴ firstSix, firstSix_isometry,
    Matrix.one_mul]
  simp only [complementK, exterior_integer, Matrix.conjTranspose_mul, unscale_real,
    testForm, Matrix.mul_assoc]

/-- The two column checks inspect only six integer coordinates each. -/
theorem test_entry : testForm (0, 1) (2, 3) 0 0 = 1296 := by
  have hx : ∀ k : Fin 6, wedgeZ (0, 1) k 0 = if k = 0 then 36 else 0 := by decide
  have hy : ∀ k : Fin 6, wedgeZ (2, 3) k 0 = if k = 5 then 36 else 0 := by decide
  unfold testForm
  rw [Matrix.mul_apply, Finset.sum_eq_single (5 : Fin 6)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have he : hodgeComplement 5 0 = 1 := rfl
      norm_num [Matrix.conjTranspose_apply, he, wedgeC, hx, hy, Complex.star_def]
    · intro k _ hk
      simp [wedgeC, hx, hk]
    · simp
  · intro k _ hk
    simp [wedgeC, hy, hk]
  · simp

theorem product_entry : (secondK (0, 1) * firstK (2, 3)) 0 0 ≠ 0 := by
  rw [product_formula, unscale, Matrix.mul_diagonal, Matrix.diagonal_mul, test_entry]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (weight_ne _)) (by norm_num))
    (inv_ne_zero (weight_ne _))

theorem fixed_nonzero : compositeChoi ≠ 0 := by
  unfold compositeChoi
  rw [first_kraus, second_kraus, comp_kraus]
  apply choi_kraus_ne_zero
  intro h
  exact product_entry (congrArg (fun F : OrderedRows × OrderedRows → Mat 10 =>
    F ((0, 1), (2, 3)) 0 0) h)

def scaledTest (v : Fin 10 → ℂ) : Fin 10 → ℂ := fun i => weight i * v i

theorem scaled_quadratic (v : Fin 10 → ℂ) (r s : OrderedRows) :
    scaledTest v ⬝ᵥ ((secondK r * firstK s) *ᵥ scaledTest v) =
      v ⬝ᵥ (testForm r s *ᵥ v) := by
  have hl : scaledTest v ᵥ* unscale = v := by
    funext i
    rw [unscale, Matrix.vecMul_diagonal]
    change weight i * v i * (weight i)⁻¹ = v i
    rw [mul_comm (weight i), mul_assoc, mul_inv_cancel₀ (weight_ne i), mul_one]
  have hr : unscale *ᵥ scaledTest v = v := by
    funext i
    rw [unscale, Matrix.mulVec_diagonal]
    exact inv_mul_cancel_left₀ (weight_ne i) _
  rw [product_formula, ← Matrix.mulVec_mulVec, hr, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hl]

theorem scaled_det (v : Fin 10 → Fin 10 → ℂ) (h : (Matrix.of v).det ≠ 0) :
    (Matrix.of (fun i => scaledTest (v i))).det ≠ 0 := by
  have hp : (∏ i : Fin 10, weight i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => weight_ne i
  change (Matrix.of (fun i j => weight j * (Matrix.of v) i j)).det ≠ 0
  rw [Matrix.det_mul_row]
  exact mul_ne_zero hp h

/-- It suffices to give the tests in the unnormalized coordinates. -/
theorem pair_from_tests {m : ℕ} (hm : 19 ≤ m) (v : Fin m → Fin 10 → ℂ)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => v (e i))).det ≠ 0)
    (hzero : ∀ t r s, v t ⬝ᵥ (testForm r s *ᵥ v t) = 0) :
    PPT phiOne ∧ PPT phiTwo ∧ compositeChoi ≠ 0 ∧
      (∀ u w : Fin 10 → ℂ, ∀ z : Fin 10 × Fin 10 → ℂ,
        compositeChoi *ᵥ z = productVector u w → u = 0 ∨ w = 0) ∧
      ¬ EntanglementBreaking (phiTwo ∘ phiOne) := by
  refine pair_from_certificates hm (fun t => scaledTest (v t)) firstK secondK
    first_kraus second_kraus (fun X => by rw [← first_kraus, first_output])
    (fun X => by rw [← second_kraus, second_output])
    ⟨(0, 1), (2, 3), 0, 0, product_entry⟩ ?_ ?_
  · exact fun e he => scaled_det (fun i => v (e i)) (hdet e he)
  · exact fun t r s => (scaled_quadratic (v t) r s).trans (hzero t r s)

variable {E : Type} [Field E]

/-- A full column rank matrix has an invertible ten-row restriction. -/
theorem one_minor (M : Matrix (Fin 20) (Fin 10) E)
    (h : Function.Injective M.mulVecLin) :
    ∃ d : Fin 10 → Fin 20, Function.Injective d ∧
      (Matrix.of (fun i => M (d i))).det ≠ 0 := by
  classical
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' E M.row
  letI : Fintype J := Fintype.ofInjective a ha
  have hc : Fintype.card J = 10 := by
    rw [← finrank_span_eq_card hi, hs, ← M.rank_eq_finrank_span_row,
      Matrix.rank, LinearMap.finrank_range_of_inj h, Module.finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let B := Matrix.of (fun i : Fin 10 => M (a (e i)))
  have hb : LinearIndependent E B.row := hi.comp e e.injective
  have hu : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.mp hb
  exact ⟨a ∘ e, ha.comp e.injective, ((Matrix.isUnit_iff_isUnit_det B).mp hu).ne_zero⟩

def coeffBlock (P : Fin 10 → Polynomial E) : Matrix (Fin 10) (Fin 10) E :=
  Matrix.of fun j i => (P i).coeff j.val

def evaluations (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E) :
    Matrix (Fin 20) (Fin 10) E := Matrix.of fun t i => (P i).eval (ρ t)

theorem evaluations_injective (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ) (hd : ∀ i, (P i).natDegree ≤ 19)
    (hc : (coeffBlock P).det ≠ 0) :
    Function.Injective (evaluations P ρ).mulVecLin := by
  have hker (u : Fin 10 → E) (hu : (evaluations P ρ).mulVecLin u = 0) : u = 0 := by
    let p : Polynomial E := ∑ i, P i * Polynomial.C (u i)
    have hp : p.natDegree ≤ 19 :=
      Polynomial.natDegree_sum_le_of_forall_le Finset.univ
        (fun i => P i * Polynomial.C (u i))
        (fun i _ => (Polynomial.natDegree_mul_C_le _ _).trans (hd i))
    have he (t : Fin 20) : p.eval (ρ t) = 0 := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact congrFun hu t
    have hz : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hρ he
      (by rw [Fintype.card_fin]; omega)
    apply Matrix.eq_zero_of_mulVec_eq_zero hc
    funext j
    have h := congrArg (fun q : Polynomial E => q.coeff j.val) hz
    simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_zero,
      Matrix.mulVec_apply_eq_sum, coeffBlock, Matrix.of_apply, Pi.zero_apply] using h
  intro u v huv
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, huv, sub_self]

/-- Transport an evaluation determinant before extending scalars to the complex numbers. -/
theorem all_minors (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E) (ιE : E →+* ℂ)
    (hρ : Function.Injective ρ) (hd : ∀ i, (P i).natDegree ≤ 19)
    (hc : (coeffBlock P).det ≠ 0)
    (horb : ∀ d e : Fin 10 → Fin 20, Function.Injective d → Function.Injective e →
      ∃ σ : E ≃+* E, ∀ i j, σ ((P j).eval (ρ (d i))) = (P j).eval (ρ (e i))) :
    ∀ e : Fin 10 → Fin 20, Function.Injective e →
      (Matrix.of (fun i j => ιE ((P j).eval (ρ (e i))))).det ≠ 0 := by
  obtain ⟨d, hdi, hdm⟩ := one_minor _ (evaluations_injective P ρ hρ hd hc)
  intro e he
  obtain ⟨σ, hσ⟩ := horb d e hdi he
  let B := Matrix.of (fun i j => (P j).eval (ρ (d i)))
  let C := Matrix.of (fun i j => (P j).eval (ρ (e i)))
  have hm : σ.mapMatrix B = C := Matrix.ext fun i j => hσ i j
  have hn : σ B.det ≠ 0 := (map_ne_zero σ).mpr hdm
  rw [σ.map_det, hm] at hn
  have hn' := (map_ne_zero ιE).mpr hn
  rw [ιE.map_det] at hn'
  exact hn'

def hodgeZ : Matrix (Fin 6) (Fin 6) ℤ :=
  ![ ![0,0,0,0,0,1], ![0,0,0,0,-1,0], ![0,0,0,1,0,0],
     ![0,0,1,0,0,0], ![0,-1,0,0,0,0], ![1,0,0,0,0,0] ]

theorem hodge_cast (i j : Fin 6) : hodgeComplement i j = (hodgeZ i j : ℂ) := by
  have hz : (0 : ℂ) = ((0 : ℤ) : ℂ) := by norm_num
  have hp : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
  have hn : (-1 : ℂ) = ((-1 : ℤ) : ℂ) := by norm_num
  fin_cases i <;> fin_cases j <;> first | exact hz | exact hp | exact hn

def testZ (r s : OrderedRows) : Matrix (Fin 10) (Fin 10) ℤ :=
  (wedgeZ r)ᵀ * hodgeZᵀ * wedgeZ s

theorem testForm_integer (r s : OrderedRows) (i j : Fin 10) :
    testForm r s i j = (testZ r s i j : ℂ) := by
  simp only [testForm, testZ, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, wedgeC, Matrix.of_apply, hodge_cast, star_intCast,
    Int.cast_sum, Int.cast_mul]

def formPoly (R : Fin 10 → Polynomial ℤ) (r s : OrderedRows) : Polynomial ℤ :=
  ∑ i, R i * ∑ j, Polynomial.C (testZ r s i j) * R j

theorem form_vanish (R : Fin 10 → Polynomial ℤ) (f : Polynomial ℤ) (x : ℂ)
    (hx : f.eval₂ (Int.castRingHom ℂ) x = 0) (r s : OrderedRows)
    (hd : f ∣ formPoly R r s) :
    let v := fun j => (R j).eval₂ (Int.castRingHom ℂ) x
    v ⬝ᵥ (testForm r s *ᵥ v) = 0 := by
  have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom ℂ) x hd hx
  simp only [formPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  dsimp only
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, testForm_integer]
  exact h

theorem transport_eval {L : Type} [Field L] (σ : E →+* L) (p : Polynomial ℤ) (x : E) :
    σ ((p.map (Int.castRingHom E)).eval x) = p.eval₂ (Int.castRingHom L) (σ x) := by
  rw [← Polynomial.eval₂_at_apply σ x, Polynomial.eval₂_eq_eval_map,
    Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom E)) (Int.castRingHom L),
    Polynomial.eval_map]

def minorZ (R : Fin 10 → Polynomial ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j i => (R i).coeff j.val

theorem minor_cast [CharZero E] (R : Fin 10 → Polynomial ℤ) (hc : (minorZ R).det ≠ 0) :
    (coeffBlock (fun j => (R j).map (Int.castRingHom E))).det ≠ 0 := by
  have h : (Int.castRingHom E) (minorZ R).det ≠ 0 := by
    change ((minorZ R).det : E) ≠ 0
    exact_mod_cast hc
  have he : (Int.castRingHom E).mapMatrix (minorZ R) =
      coeffBlock (fun j => (R j).map (Int.castRingHom E)) := by
    apply Matrix.ext
    intro j i
    change (Int.castRingHom E) ((R i).coeff j.val) =
      ((R i).map (Int.castRingHom E)).coeff j.val
    rw [Polynomial.coeff_map]
  rw [RingHom.map_det, he] at h
  exact h

/-- Arithmetic and root-action interface. The polynomials here are the
    degree-at-most-19 pseudo-remainders, with a common nonzero scaling. -/
theorem pair_from_polynomials [CharZero E] (ιE : E →+* ℂ)
    (R : Fin 10 → Polynomial ℤ) (f : Polynomial ℤ) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ) (hf : ∀ t, (f.map (Int.castRingHom E)).eval (ρ t) = 0)
    (hd : ∀ j, (R j).natDegree ≤ 19) (hc : (minorZ R).det ≠ 0)
    (hdiv : ∀ r s, f ∣ formPoly R r s)
    (horb : ∀ d e : Fin 10 → Fin 20, Function.Injective d → Function.Injective e →
      ∃ σ : E ≃+* E, ∀ i, σ (ρ (d i)) = ρ (e i)) :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  let P := fun j => (R j).map (Int.castRingHom E)
  let v := fun t j => ιE ((P j).eval (ρ t))
  refine ⟨phiOne, phiTwo, rfl, rfl, pair_from_tests (by norm_num : 19 ≤ 20) v ?_ ?_⟩
  · refine all_minors P ρ ιE hρ ?_ (minor_cast R hc) ?_
    · intro j
      exact le_trans Polynomial.natDegree_map_le (hd j)
    · intro d e hdi hei
      obtain ⟨σ, hσ⟩ := horb d e hdi hei
      refine ⟨σ, fun i j => ?_⟩
      change σ.toRingHom (((R j).map (Int.castRingHom E)).eval (ρ (d i))) =
        ((R j).map (Int.castRingHom E)).eval (ρ (e i))
      rw [transport_eval, Polynomial.eval_map]
      exact congrArg (fun z => (R j).eval₂ (Int.castRingHom E) z) (hσ i)
  · intro t r s
    have hx : f.eval₂ (Int.castRingHom ℂ) (ιE (ρ t)) = 0 := by
      rw [← transport_eval, hf, map_zero]
    have hv : v t = fun j => (R j).eval₂ (Int.castRingHom ℂ) (ιE (ρ t)) :=
      funext fun j => transport_eval ιE (R j) (ρ t)
    rw [hv]
    exact form_vanish R f _ hx r s (hdiv r s)

/-- Permutations of the labels induced by field automorphisms. -/
def rootGroup (ρ : Fin 20 → E) : Subgroup (Equiv.Perm (Fin 20)) where
  carrier := {p | ∃ σ : E ≃+* E, ∀ i, σ (ρ i) = ρ (p i)}
  one_mem' := ⟨RingEquiv.refl E, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨τ.trans σ, fun i => ?_⟩
    change σ (τ (ρ i)) = ρ (a (b i))
    rw [hτ, hσ]
  inv_mem' := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ.symm, fun i => ?_⟩
    apply σ.injective
    rw [σ.apply_symm_apply, hσ]
    exact congrArg ρ (a.apply_symm_apply i).symm

/-- A cycle on the complement of a point, an element moving that point,
    and a transposition suffice to generate the full symmetric action. -/
theorem all_perms (G : Subgroup (Equiv.Perm (Fin 20))) (p q : Equiv.Perm (Fin 20))
    (hp : p ∈ G) (hq : q ∈ G)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2) (π : Equiv.Perm (Fin 20)) : π ∈ G := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hfix
  have fixed (i : Fin 20) : p i = i ↔ i = a := by
    have hi := Finset.ext_iff.mp ha i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hi
  have hf := (fixed a).mpr rfl
  have hn : p ≠ 1 := by
    intro he
    have h : q a = a := (fixed (q a)).mp (by simp only [he, Equiv.Perm.one_apply])
    exact hmove a h
  have hprime : Nat.Prime 19 := by norm_num
  letI : Fact (Nat.Prime 19) := ⟨hprime⟩
  have ho : orderOf p = 19 := orderOf_eq_prime hpow hn
  have hc : p.IsCycle := Equiv.Perm.isCycle_of_prime_order' (σ := p)
    (by rw [ho]; exact hprime) (by rw [ho, Fintype.card_fin]; norm_num)
  have orbit (i j : Fin 20) (hi : i ≠ a) (hj : j ≠ a) :
      ∃ g ∈ G, g a = a ∧ g i = j := by
    obtain ⟨n, hn'⟩ := hc.sameCycle (mt (fixed i).mp hi) (mt (fixed j).mp hj)
    exact ⟨p ^ n, G.zpow_mem hp n, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hf n, hn'⟩
  have move (i : Fin 20) : ∃ g ∈ G, g a = i := by
    by_cases hi : i = a
    · exact ⟨1, G.one_mem, hi.symm⟩
    obtain ⟨g, hg, _, hgi⟩ := orbit (q a) i (hmove a) hi
    exact ⟨g * q, G.mul_mem hg hq, hgi⟩
  have pair (i j : Fin 20) (hij : i ≠ j) :
      ∃ g ∈ G, g a = i ∧ g (q a) = j := by
    obtain ⟨g, hg, hgi⟩ := move i
    have hj : g.symm j ≠ a := by
      intro h
      exact hij (hgi.symm.trans ((congrArg g h.symm).trans (g.apply_symm_apply j)))
    obtain ⟨k, hk, hka, hkj⟩ := orbit (q a) (g.symm j) (hmove a) hj
    refine ⟨g * k, G.mul_mem hg hk, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hka, hgi]
    · rw [Equiv.Perm.mul_apply, hkj, g.apply_symm_apply]
  have conjugate (g : Equiv.Perm (Fin 20)) (hg : g ∈ G) (i j : Fin 20)
      (hs : Equiv.swap i j ∈ G) : Equiv.swap (g i) (g j) ∈ G := by
    rw [Equiv.swap_apply_apply]
    exact G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg)
  obtain ⟨x, y, hxy, hswap⟩ := Equiv.Perm.card_support_eq_two.mp htwo
  obtain ⟨u, hu, hux, huy⟩ := pair x y hxy
  have hs : Equiv.swap x y ∈ G := hswap ▸ G.pow_mem hq 15
  have base : Equiv.swap a (q a) ∈ G := by
    have hm := conjugate u⁻¹ (G.inv_mem hu) x y hs
    rw [← hux, ← huy, Equiv.Perm.inv_def, u.symm_apply_apply, u.symm_apply_apply] at hm
    exact hm
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact G.one_mem
  | swap_mul f i j hij ih =>
    obtain ⟨v, hv, hvi, hvj⟩ := pair i j hij
    have hm := conjugate v hv a (q a) base
    rw [hvi, hvj] at hm
    exact G.mul_mem hm ih

theorem root_transport (ρ : Fin 20 → E) (p q : Equiv.Perm (Fin 20))
    (hp : p ∈ rootGroup ρ) (hq : q ∈ rootGroup ρ)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2)
    (d e : Fin 10 → Fin 20) (hd : Function.Injective d) (he : Function.Injective e) :
    ∃ σ : E ≃+* E, ∀ i, σ (ρ (d i)) = ρ (e i) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair d e hd he
  have hm : ∃ σ : E ≃+* E, ∀ i, σ (ρ i) = ρ (π i) :=
    all_perms (rootGroup ρ) p q hp hq hfix hpow hmove htwo π
  obtain ⟨σ, hσ⟩ := hm
  exact ⟨σ, fun i => (hσ (d i)).trans (congrArg ρ (hπ i))⟩

/-- The eliminant and the ten coordinates use ascending powers. -/
def elimCoeffs : Fin 21 → ℤ :=
  ![-10009077389414273200419072, 29155038524576397316257408, 10880715441768968305599818112, -179380465448412031755021660672, 148426501123749568642853241312, 17745024052430431583669590647456, -181347364929786481498569603686388, 867843657964040812853660939116134, -2275088909974508143980962170640325, 2841660952432805516533182830952822, 923739007376715287512325196179717, -9434785263622344073138797653307862, 15868151149459249589248086551477034, -13485211839580125323880549850412472, 5448599140670879725160262828008967, 136874205983726762860476077737170, -1062939102499822903314048623709277, 358824439625910496986589847853842, -14322839847174468733336462117779, -11090948930521594093553904614516, 1368744124433736235929751611421]

def rowCoeffs : Fin 10 → Fin 20 → ℤ :=
  ![![170787727203992002436505984, 1706665834525129227751125600, -165977467413904809760829845824, 1209669089790789390657490321968, 8279042517479287886206192333848, -150698684515322615615536099795830, 852312192768744157003600677405150, -2437374428994179931833812279055931, 3329412388768618447323839158839342, 287985386210672700962904507847973, -9029508031284088826881091936289064, 15785530183787706267336156218282520, -13520300939533526593007770756798308, 5464653055099298164520292560422611, 137314791805586140230034323685368, -1063429936841949174140013227968045, 358824439625910496986589847853842, -14322839847174468733336462117779, -11090948930521594093553904614516, 1368744124433736235929751611421],
    ![10009077389414273200419072, 141632688679415605120248576, -9174049607243839077848692512, 13402998034507221994191814848, 1061242588667039822014637080656, -9465981534951143697463398313608, 30648680414463865883033503890558, -15531465195296655850060261710984, -162285519019671787852850108415606, 487751436335812930790656327886520, -635753621166042586549420688331744, 405277232338255246257705717018798, -82620965671543321911930333194514, -35089099953401269127220906385836, 16053914428418439360029732413644, 440585821859377369558245948198, -490834342126270825964604258768, 0, 0, 0],
    ![-29799582481880529006797568, -312989395615892862903568512, 14324803462887071364763339968, 36075919158738306189237680064, -2143943506426994115584500456488, 17639736194430596392764013085508, -71143597305009145253252923922106, 160193878397658726064710050059236, -193978770405715066474327710939876, 83926341796103374371183392467698, 72844757616074404013265124612170, -107282211111181703132341372967328, 41515480369412484170934980901114, 1616210818510138412523612927084, -3131557511406872389948436645970, -241592718277609746913147832982, 135221151061914235643916124146, 0, 0, 0],
    ![-21154796956307339442347904, -229002398223149597389305408, 25164302816896379426446006752, -294356771202248140501596933360, 1155115898154169243982206013736, -735307166179016609872231314756, -2637157113087565723835202677376, -19904810000078525562803057207112, 135747951280942698402068266039440, -318676514418013731798054778148700, 372558411754668040489608374409564, -207030974048428416633668940956568, 16388424905944543628964702911244, 35837730971670189452762889102348, -12501399198789597489986399233752, -287064923265115148770856456364, 355033063485823003499921073588, 0, 0, 0],
    ![0, 10009077389414273200419072, 141632688679415605120248576, -9174049607243839077848692512, 13402998034507221994191814848, 1061242588667039822014637080656, -9465981534951143697463398313608, 30648680414463865883033503890558, -15531465195296655850060261710984, -162285519019671787852850108415606, 487751436335812930790656327886520, -635753621166042586549420688331744, 405277232338255246257705717018798, -82620965671543321911930333194514, -35089099953401269127220906385836, 16053914428418439360029732413644, 440585821859377369558245948198, -490834342126270825964604258768, 0, 0],
    ![0, -29799582481880529006797568, -312989395615892862903568512, 14324803462887071364763339968, 36075919158738306189237680064, -2143943506426994115584500456488, 17639736194430596392764013085508, -71143597305009145253252923922106, 160193878397658726064710050059236, -193978770405715066474327710939876, 83926341796103374371183392467698, 72844757616074404013265124612170, -107282211111181703132341372967328, 41515480369412484170934980901114, 1616210818510138412523612927084, -3131557511406872389948436645970, -241592718277609746913147832982, 135221151061914235643916124146, 0, 0],
    ![0, -21154796956307339442347904, -229002398223149597389305408, 25164302816896379426446006752, -294356771202248140501596933360, 1155115898154169243982206013736, -735307166179016609872231314756, -2637157113087565723835202677376, -19904810000078525562803057207112, 135747951280942698402068266039440, -318676514418013731798054778148700, 372558411754668040489608374409564, -207030974048428416633668940956568, 16388424905944543628964702911244, 35837730971670189452762889102348, -12501399198789597489986399233752, -287064923265115148770856456364, 355033063485823003499921073588, 0, 0],
    ![-476865225989814213681408, 649312999139887527885369984, -9238446236210538410163398592, -7911665673122381112930435840, 632608903611174259568613949056, -4439352328061765699431991870568, 17858620505405251880802429711840, -52251705044684767420286289849108, 118260658135913071731253744065210, -200188991880300138725678351246046, 232929258463541565090982338932016, -161128313169369014933864795205576, 39065370032766145995925831135188, 25040896635211443132806969886888, -17977984018976704653344274173658, 728100412439130522619243491096, 1777636857611341922575141943964, -290310331280387895675673755084, 0, 0],
    ![5890536054972424260999936, -176840267098347227188786176, 3995547545486235906292761792, -83899810819755096713455396320, 831221810111417198224433622480, -3445787014554631037235348008664, 1822667895743673299833918228428, 35098002025629731298426052594944, -137979872266508432498930688049824, 242079875450248459590464733844344, -210191173059396920124540981379212, 51049886199191677516483596009672, 59669241017597304604011619474032, -49611096701830975021511036010192, 8109342051320371175519537154168, 4117887259213272441084752762772, -1615577791710936679417634428728, 145458037588183816241005291656, 0, 0],
    ![8104415652418791148676352, 73233692321393318877674496, -13745243755597188734937466560, 274643841700691481618611121312, -2464986532208414485895606785968, 11948650504155679490376945599664, -31279668060134180518057357880832, 29740558851989297675907876796032, 69528736455331140813690631486440, -285102268073813436590836709253000, 449458823163241138904940108558672, -366549711127191049073646906832968, 118771269326835412759703512183008, 38324732737761650162124120902328, -40875668467450446106767302897328, 6562260344802453210255925207944, 2184634027852761970560524687352, -508341812032558454293144893672, 0, 0]]

def inverse13 : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![0, 1, 10, 9, 5, 1, 12, 4, 4, 0],
    ![5, 10, 11, 4, 9, 3, 8, 10, 5, 6],
    ![11, 4, 2, 3, 4, 11, 0, 11, 5, 7],
    ![8, 3, 12, 7, 9, 3, 10, 5, 2, 0],
    ![9, 5, 10, 9, 5, 6, 5, 2, 9, 2],
    ![7, 5, 6, 1, 0, 3, 0, 5, 11, 8],
    ![8, 11, 10, 11, 4, 7, 4, 12, 0, 4],
    ![7, 8, 3, 0, 9, 8, 4, 11, 8, 8],
    ![7, 3, 10, 3, 3, 4, 7, 7, 6, 8],
    ![7, 2, 4, 8, 6, 0, 4, 11, 12, 8]]

def fromCoeffs {n : ℕ} (v : Fin n → ℤ) : Polynomial ℤ :=
  ∑ k, Polynomial.C (v k) * Polynomial.X ^ k.val

def eliminant : Polynomial ℤ := fromCoeffs elimCoeffs

def coordinates (i : Fin 10) : Polynomial ℤ := fromCoeffs (rowCoeffs i)

theorem coordinate_degree (i : Fin 10) : (coordinates i).natDegree ≤ 19 := by
  apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun k : Fin 20 => Polynomial.C (rowCoeffs i k) * Polynomial.X ^ k.val)
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem fromCoeffs_coeff {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (fromCoeffs v).coeff j.val = v j := by
  simp only [fromCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Fin.val_eq_val, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def integerBlock : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j i => rowCoeffs i (Fin.castLE (by norm_num : 10 ≤ 20) j)

theorem minor_block : minorZ coordinates = integerBlock := by
  apply Matrix.ext
  intro j i
  exact fromCoeffs_coeff (rowCoeffs i) (Fin.castLE (by norm_num : 10 ≤ 20) j)

/-- One hundred closed dot products with integer remainder modulo thirteen. -/
theorem block_inverse (i j : Fin 10) :
    (integerBlock * inverse13) i j % 13 = (1 : Matrix (Fin 10) (Fin 10) ℤ) i j % 13 := by
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_def]
  fin_cases i <;> fin_cases j <;> decide

theorem coordinate_minor : (minorZ coordinates).det ≠ 0 := by
  let φ := Int.castRingHom (ZMod 13)
  have h : φ.mapMatrix (integerBlock * inverse13) =
      φ.mapMatrix (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    apply Matrix.ext
    intro i j
    exact (ZMod.intCast_eq_intCast_iff' _ _ 13).mpr (block_inverse i j)
  rw [map_mul, map_one] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det] at hd
  rw [minor_block]
  intro hc
  rw [hc, map_zero, zero_mul] at hd
  exact zero_ne_one hd

/-- An integer polynomial with small coefficients is determined to be zero
    by one evaluation. Strip one digit at a time, starting at degree zero. -/
theorem zero_from_eval (b : ℤ) (hb : 0 < b) (p : Polynomial ℤ)
    (hs : ∀ i, |p.coeff i| < b) (he : p.eval b = 0) : p = 0 := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  induction i generalizing p with
  | zero =>
    have hd : b ∣ p.coeff 0 := Polynomial.IsRoot.dvd_coeff_zero (p := p) (x := b) he
    exact abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hs 0)
      ((dvd_abs _ _).mpr hd))
  | succ i ih =>
    have hd : b ∣ p.coeff 0 := Polynomial.IsRoot.dvd_coeff_zero (p := p) (x := b) he
    have hz := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hs 0)
      ((dvd_abs _ _).mpr hd))
    have ht : p.divX.eval b * b = 0 := by
      have h := congrArg (fun u : Polynomial ℤ => u.eval b) (Polynomial.divX_mul_X_add p)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hz, add_zero, he] using h
    rw [← Polynomial.coeff_divX]
    refine ih p.divX ?_ ((mul_eq_zero.mp ht).resolve_right hb.ne')
    intro j
    rw [Polynomial.coeff_divX]
    exact hs _

theorem sum_bound {n : ℕ} (w : Fin n → ℤ) (c : ℤ) (h : ∀ i, |w i| ≤ c) :
    |∑ i, w i| ≤ (n : ℤ) * c := by
  refine (Finset.abs_sum_le_sum_abs w Finset.univ).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

theorem prod_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem wedge_bound (r : OrderedRows) (k : Fin 6) (i : Fin 10) :
    |wedgeZ r k i| ≤ 2500 := by
  have hb : ∀ i a u, |blocksZ i a u| ≤ 25 := by decide
  have ha (x y : FourSquare) : |alternatingZ r x y| ≤ 1250 := by
    unfold alternatingZ
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (prod_bound (hb _ _ _) (hb _ _ _)) (prod_bound (hb _ _ _) (hb _ _ _))
  simp only [wedgeZ, Matrix.of_apply]
  split
  · exact le_trans (ha _ _) (by norm_num)
  · exact (abs_add_le _ _).trans (add_le_add (ha _ _) (ha _ _))

theorem matrix_bound {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ)
    (N : Matrix (Fin b) (Fin c) ℤ) {u v : ℤ}
    (hM : ∀ i j, |M i j| ≤ u) (hN : ∀ i j, |N i j| ≤ v) (i : Fin a) (j : Fin c) :
    |(M * N) i j| ≤ (b : ℤ) * (u * v) := by
  rw [Matrix.mul_apply]
  exact sum_bound _ _ fun k => prod_bound (hM i k) (hN k j)

theorem test_bound (r s : OrderedRows) (i j : Fin 10) :
    |testZ r s i j| ≤ 225000000 := by
  have hh : ∀ u v, |hodgeZ u v| ≤ 1 := by decide
  exact matrix_bound ((wedgeZ r)ᵀ * hodgeZᵀ) (wedgeZ s)
    (matrix_bound (wedgeZ r)ᵀ hodgeZᵀ (fun k l => wedge_bound r l k) (fun k l => hh l k))
    (wedge_bound s) i j

theorem coeff_bound {n : ℕ} (v : Fin n → ℤ) {c : ℤ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) (k : ℕ) : |(fromCoeffs v).coeff k| ≤ c := by
  by_cases hk : k < n
  · change |(fromCoeffs v).coeff (⟨k, hk⟩ : Fin n).val| ≤ c
    rw [fromCoeffs_coeff]
    exact hv _
  · have he (i : Fin n) : k ≠ i.val := fun h => hk (h.symm ▸ i.isLt)
    have hz : (fromCoeffs v).coeff k = 0 := by
      rw [fromCoeffs, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (he i)]
    rwa [hz, abs_zero]

theorem coeff_product_bound {n : ℕ} (v : Fin n → ℤ) (p : Polynomial ℤ)
    {a b : ℤ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ a) (hp : ∀ k, |p.coeff k| ≤ b) (k : ℕ) :
    |(fromCoeffs v * p).coeff k| ≤ (n : ℤ) * (a * b) := by
  rw [fromCoeffs, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply sum_bound
  intro i
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  apply prod_bound (hv i)
  split
  · exact hp _
  · rwa [abs_zero]

theorem row_bound (i : Fin 10) (j : Fin 20) : |rowCoeffs i j| ≤ 10 ^ 35 := by
  fin_cases i <;> fin_cases j <;> decide

theorem form_bound (r s : OrderedRows) (k : ℕ) :
    |(formPoly coordinates r s).coeff k| ≤ 10 ^ 83 := by
  have hc (j : Fin 10) (l : ℕ) : |(coordinates j).coeff l| ≤ 10 ^ 35 :=
    coeff_bound (rowCoeffs j) (by norm_num) (row_bound j) l
  have hinner (i : Fin 10) (l : ℕ) :
      |(∑ j, Polynomial.C (testZ r s i j) * coordinates j).coeff l| ≤ 10 ^ 45 := by
    rw [Polynomial.finsetSum_coeff]
    refine (sum_bound _ (225000000 * 10 ^ 35) ?_).trans (by norm_num)
    intro j
    rw [Polynomial.coeff_C_mul]
    exact prod_bound (test_bound r s i j) (hc j l)
  rw [formPoly, Polynomial.finsetSum_coeff]
  refine (sum_bound _ (20 * (10 ^ 35 * 10 ^ 45)) ?_).trans (by norm_num)
  intro i
  exact coeff_product_bound (rowCoeffs i) _ (by norm_num : (0 : ℤ) ≤ 10 ^ 35)
    (by norm_num : (0 : ℤ) ≤ 10 ^ 45) (row_bound i) (hinner i) k

def radixZ : ℤ := 10 ^ 100

def windowZ : ℤ := 10 ^ 55

/-- The rounding operation is used only to propose a quotient.
    Its correctness on these inputs follows from the exact product checks. -/
def digit (z : ℤ) (i : Fin 19) : ℤ :=
  let t := radixZ ^ i.val
  ((z + t / 2) / t + windowZ) % (2 * windowZ) - windowZ

theorem digit_bound (z : ℤ) (i : Fin 19) : |digit z i| ≤ windowZ := by
  have h (a : ℤ) : |a % (2 * windowZ) - windowZ| ≤ windowZ := by
    have hp : 0 < 2 * windowZ := by norm_num [windowZ]
    have h1 := Int.emod_nonneg a hp.ne'
    have h2 := Int.emod_lt_of_pos a hp
    rw [abs_le]
    omega
  exact h _

theorem quotient_bound (z : ℤ) (k : ℕ) :
    |(eliminant * fromCoeffs (digit z)).coeff k| ≤ 10 ^ 92 := by
  have hf : ∀ i, |elimCoeffs i| ≤ 10 ^ 35 := by decide
  have hw : 0 ≤ windowZ := by norm_num [windowZ]
  refine (coeff_product_bound elimCoeffs _ (by norm_num : (0 : ℤ) ≤ 10 ^ 35) hw hf
    (coeff_bound (digit z) hw (digit_bound z)) k).trans ?_
  norm_num [windowZ]

def integerSum {n : ℕ} (v : Fin n → ℤ) : ℤ := ((List.finRange n).map v).sum

theorem integerSum_eq {n : ℕ} (v : Fin n → ℤ) : integerSum v = ∑ i, v i :=
  (Fin.sum_univ_def v).symm

def packZ {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  integerSum fun i => v i * radixZ ^ i.val

theorem packZ_eq {n : ℕ} (v : Fin n → ℤ) : (fromCoeffs v).eval radixZ = packZ v := by
  simp only [fromCoeffs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, packZ, integerSum_eq]

def packedWedge (r : OrderedRows) (k : Fin 6) : ℤ :=
  integerSum fun i => wedgeZ r k i * packZ (rowCoeffs i)

def packedForm (r s : OrderedRows) : ℤ :=
  integerSum fun k => packedWedge r k * integerSum fun l => hodgeZ l k * packedWedge s l

theorem packedForm_eq (r s : OrderedRows) :
    (formPoly coordinates r s).eval radixZ = packedForm r s := by
  let v := fun i => packZ (rowCoeffs i)
  simp only [formPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    coordinates, packZ_eq]
  change v ⬝ᵥ (testZ r s *ᵥ v) = packedForm r s
  rw [testZ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, v, packedForm,
    packedWedge, integerSum_eq]

def quotientCode (r s : OrderedRows) : ℤ := packedForm r s / packZ elimCoeffs

def packedCheck (r s : OrderedRows) : Prop :=
  packedForm r s = packZ elimCoeffs * packZ (digit (quotientCode r s))

/- Keep each finite reduction separate. Each checks all 36 right factors
   for one left factor and involves only closed integer operations. -/
private theorem check00 : ∀ a b : Fin 6, packedCheck (0, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check01 : ∀ a b : Fin 6, packedCheck (0, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check02 : ∀ a b : Fin 6, packedCheck (0, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check03 : ∀ a b : Fin 6, packedCheck (0, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check04 : ∀ a b : Fin 6, packedCheck (0, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check05 : ∀ a b : Fin 6, packedCheck (0, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check10 : ∀ a b : Fin 6, packedCheck (1, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check11 : ∀ a b : Fin 6, packedCheck (1, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check12 : ∀ a b : Fin 6, packedCheck (1, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check13 : ∀ a b : Fin 6, packedCheck (1, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check14 : ∀ a b : Fin 6, packedCheck (1, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check15 : ∀ a b : Fin 6, packedCheck (1, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check20 : ∀ a b : Fin 6, packedCheck (2, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check21 : ∀ a b : Fin 6, packedCheck (2, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check22 : ∀ a b : Fin 6, packedCheck (2, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check23 : ∀ a b : Fin 6, packedCheck (2, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check24 : ∀ a b : Fin 6, packedCheck (2, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check25 : ∀ a b : Fin 6, packedCheck (2, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check30 : ∀ a b : Fin 6, packedCheck (3, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check31 : ∀ a b : Fin 6, packedCheck (3, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check32 : ∀ a b : Fin 6, packedCheck (3, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check33 : ∀ a b : Fin 6, packedCheck (3, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check34 : ∀ a b : Fin 6, packedCheck (3, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check35 : ∀ a b : Fin 6, packedCheck (3, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check40 : ∀ a b : Fin 6, packedCheck (4, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check41 : ∀ a b : Fin 6, packedCheck (4, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check42 : ∀ a b : Fin 6, packedCheck (4, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check43 : ∀ a b : Fin 6, packedCheck (4, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check44 : ∀ a b : Fin 6, packedCheck (4, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check45 : ∀ a b : Fin 6, packedCheck (4, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check50 : ∀ a b : Fin 6, packedCheck (5, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check51 : ∀ a b : Fin 6, packedCheck (5, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check52 : ∀ a b : Fin 6, packedCheck (5, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check53 : ∀ a b : Fin 6, packedCheck (5, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check54 : ∀ a b : Fin 6, packedCheck (5, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check55 : ∀ a b : Fin 6, packedCheck (5, 5) (a, b) := by
  unfold packedCheck
  decide

theorem packed_checks (r s : OrderedRows) : packedCheck r s := by
  obtain ⟨i, j⟩ := r
  obtain ⟨a, b⟩ := s
  fin_cases i
  · fin_cases j
    · exact check00 a b
    · exact check01 a b
    · exact check02 a b
    · exact check03 a b
    · exact check04 a b
    · exact check05 a b
  · fin_cases j
    · exact check10 a b
    · exact check11 a b
    · exact check12 a b
    · exact check13 a b
    · exact check14 a b
    · exact check15 a b
  · fin_cases j
    · exact check20 a b
    · exact check21 a b
    · exact check22 a b
    · exact check23 a b
    · exact check24 a b
    · exact check25 a b
  · fin_cases j
    · exact check30 a b
    · exact check31 a b
    · exact check32 a b
    · exact check33 a b
    · exact check34 a b
    · exact check35 a b
  · fin_cases j
    · exact check40 a b
    · exact check41 a b
    · exact check42 a b
    · exact check43 a b
    · exact check44 a b
    · exact check45 a b
  · fin_cases j
    · exact check50 a b
    · exact check51 a b
    · exact check52 a b
    · exact check53 a b
    · exact check54 a b
    · exact check55 a b

theorem form_divisible (r s : OrderedRows) : eliminant ∣ formPoly coordinates r s := by
  let z := quotientCode r s
  refine ⟨fromCoeffs (digit z), sub_eq_zero.mp ?_⟩
  apply zero_from_eval radixZ (by norm_num [radixZ])
  · intro i
    rw [Polynomial.coeff_sub, sub_eq_add_neg]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]
    exact (add_le_add (form_bound r s i) (quotient_bound z i)).trans_lt
      (by norm_num [radixZ])
  · rw [Polynomial.eval_sub, Polynomial.eval_mul, packedForm_eq, eliminant, packZ_eq, packZ_eq]
    exact sub_eq_zero.mpr (packed_checks r s)

/-- Specialize the construction to two permutations arising from Frobenius lifts. -/
theorem pair_from_two_primes [CharZero E] (ιE : E →+* ℂ) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ)
    (hf : ∀ t, (eliminant.map (Int.castRingHom E)).eval (ρ t) = 0)
    (p q : Equiv.Perm (Fin 20)) (hp : p ∈ rootGroup ρ) (hq : q ∈ rootGroup ρ)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2) :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  exact pair_from_polynomials ιE coordinates eliminant ρ hρ hf coordinate_degree
    coordinate_minor form_divisible (root_transport ρ p q hp hq hfix hpow hmove htwo)

namespace ResidueCert

open Polynomial

/-- Lists run from the constant coefficient to the leading one. -/
def poly (p : ℕ) (l : List ℕ) : Polynomial (ZMod p) :=
  (fromCoeffs (fun i : Fin l.length => (l.getD i.val 0 : ℤ))).map
    (Int.castRingHom (ZMod p))

private theorem outside {n : ℕ} (v : Fin n → ℤ) (i : ℕ) (h : n ≤ i) :
    (fromCoeffs v).coeff i = 0 := by
  rw [fromCoeffs, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (Nat.ne_of_gt (j.isLt.trans_le h))]

theorem coeff_poly (p : ℕ) (l : List ℕ) (i : ℕ) :
    (poly p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p) := by
  rw [poly, Polynomial.coeff_map]
  by_cases h : i < l.length
  · rw [fromCoeffs_coeff _ (⟨i, h⟩ : Fin l.length)]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
  · rw [outside _ _ (le_of_not_gt h), List.getD_eq_default l 0 (le_of_not_gt h),
      map_zero, Nat.cast_zero]

def g13 := poly 13 [8, 8, 6, 9, 12, 11, 3, 4, 7, 11, 6, 3, 3, 10, 4, 6, 11, 7, 1, 9, 1]

def g19 := poly 19 [11, 7, 0, 2, 7, 3, 4, 2, 13, 2, 18, 17, 1, 17, 11, 1, 17, 1, 15, 9, 1]

def q19 := poly 19 [18, 16, 1]

theorem q19_degree : q19.natDegree = 2 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro k hk
    rw [q19, coeff_poly, List.getD_eq_default [18, 16, 1] 0 hk,
      Nat.cast_zero]
  · rw [q19, coeff_poly]
    decide

private theorem eval_poly (p : ℕ) (l : List ℕ) (x : ZMod p) :
    (poly p l).eval x =
      ((List.finRange l.length).map (fun i => (l.getD i.val 0 : ZMod p) * x ^ i.val)).sum := by
  simp only [poly, Polynomial.eval_map, fromCoeffs, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Int.coe_castRingHom, Int.cast_natCast, Fin.sum_univ_def]

theorem root13 (x : ZMod 13) : g13.eval x = 0 ↔ x = 3 := by
  rw [g13, eval_poly]
  revert x
  decide

theorem root19 (x : ZMod 19) : g19.eval x ≠ 0 := by
  rw [g19, eval_poly]
  revert x
  decide

/- Each residue is represented by 21 base-32 digits. The next check uses the
   same large integer evaluation and coefficient bounds as the form checks.
   A multiplication certificate supplies a remainder and quotient modulo p.
   The remaining integer difference must be p times a polynomial, whose
   coefficients we recover and verify by evaluation. -/
private def digits (a : ℕ) (i : Fin 21) : ℤ := ((a / 32 ^ i.val % 32 : ℕ) : ℤ)

private def rep (p a : ℕ) :=
  (fromCoeffs (digits a)).map (Int.castRingHom (ZMod p))

private theorem rep_poly (p a : ℕ) (l : List ℕ) (hl : l.length ≤ 21)
    (h : ∀ i : Fin 21, a / 32 ^ i.val % 32 = l.getD i.val 0) :
    rep p a = poly p l := by
  apply Polynomial.ext
  intro i
  rw [coeff_poly, rep, Polynomial.coeff_map]
  by_cases hi : i < 21
  · rw [fromCoeffs_coeff _ (⟨i, hi⟩ : Fin 21)]
    simp only [digits, Int.coe_castRingHom, Int.cast_natCast]
    exact congrArg (fun n : ℕ => (n : ZMod p)) (h ⟨i, hi⟩)
  · rw [outside _ _ (le_of_not_gt hi), List.getD_eq_default l 0 (hl.trans (le_of_not_gt hi)),
      map_zero, Nat.cast_zero]

private theorem rep_zero (p : ℕ) : rep p 0 = 0 := by
  rw [rep_poly p 0 [] (by decide) (by decide)]
  apply Polynomial.ext
  intro i
  rw [coeff_poly, List.getD_eq_default ([] : List ℕ) 0 (Nat.zero_le i), Nat.cast_zero,
    Polynomial.coeff_zero]

private theorem rep_X (p : ℕ) : rep p 32 = X := by
  rw [rep_poly p 32 [0, 1] (by decide) (by decide)]
  apply Polynomial.ext
  intro i
  rw [coeff_poly, Polynomial.coeff_X]
  match i with
  | 0 => exact Nat.cast_zero
  | 1 => exact Nat.cast_one
  | k + 2 =>
    rw [List.getD_eq_default [0, 1] 0 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))),
      Nat.cast_zero, if_neg (by omega)]

private def correction (z : ℤ) (i : Fin 41) : ℤ :=
  let t := radixZ ^ i.val
  ((z + t / 2) / t + windowZ) % (2 * windowZ) - windowZ

private def delta (g a b c q : ℕ) : ℤ :=
  packZ (digits a) * packZ (digits b) - packZ (digits c) -
    packZ (digits g) * packZ (digits q)

private def packedProduct (p g a b c q : ℕ) : Prop :=
  delta g a b c q = (p : ℤ) * packZ (correction (delta g a b c q / (p : ℤ)))

private theorem digits_bound (a : ℕ) (i : Fin 21) : |digits a i| ≤ 32 := by
  have h := Nat.mod_lt (a / 32 ^ i.val) (by decide : 0 < 32)
  rw [digits, abs_le]
  omega

private theorem correction_bound (z : ℤ) (i : Fin 41) : |correction z i| ≤ windowZ := by
  have h (a : ℤ) : |a % (2 * windowZ) - windowZ| ≤ windowZ := by
    have hp : 0 < 2 * windowZ := by norm_num [windowZ]
    have h1 := Int.emod_nonneg a hp.ne'
    have h2 := Int.emod_lt_of_pos a hp
    rw [abs_le]
    omega
  exact h _

private theorem mul_bound (a b i : ℕ) :
    |(fromCoeffs (digits a) * fromCoeffs (digits b)).coeff i| ≤ 21504 := by
  exact (coeff_product_bound (digits a) _ (by norm_num : (0 : ℤ) ≤ 32)
    (by norm_num : (0 : ℤ) ≤ 32) (digits_bound a)
    (coeff_bound (digits b) (by norm_num : (0 : ℤ) ≤ 32) (digits_bound b)) i).trans (by norm_num)

private theorem sub_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add hx ((abs_neg _).le.trans hy))

private theorem raw_check {p g a b c q : ℕ} (hp : p ≤ 19) (h : packedProduct p g a b c q) :
    fromCoeffs (digits a) * fromCoeffs (digits b) - fromCoeffs (digits c) -
        fromCoeffs (digits g) * fromCoeffs (digits q) -
        Polynomial.C (p : ℤ) * fromCoeffs (correction (delta g a b c q / (p : ℤ))) = 0 := by
  apply zero_from_eval radixZ (by norm_num [radixZ])
  · intro i
    have hc := coeff_bound (digits c) (by norm_num : (0 : ℤ) ≤ 32) (digits_bound c) i
    have ht := prod_bound (show |(p : ℤ)| ≤ 19 by rw [abs_le]; omega)
      (coeff_bound (correction (delta g a b c q / (p : ℤ))) (by norm_num [windowZ] : 0 ≤ windowZ)
        (correction_bound _) i)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (sub_bound (sub_bound (sub_bound (mul_bound a b i) hc)
      (mul_bound g q i)) ht).trans_lt (by norm_num [windowZ, radixZ])
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, packZ_eq]
    exact sub_eq_zero.mpr h

private theorem residue_check {p g a b c q : ℕ} (hp : p ≤ 19) (h : packedProduct p g a b c q) :
    rep p a * rep p b - rep p c - rep p g * rep p q = 0 := by
  have ht := congrArg (fun t : Polynomial ℤ => t.map (Int.castRingHom (ZMod p)))
    (raw_check hp h)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self, map_zero,
    zero_mul, sub_zero, Polynomial.map_zero] at ht
  exact ht

private def rv (p g a : ℕ) := AdjoinRoot.mk (rep p g) (rep p a)

private theorem mul_check {p g a b c q : ℕ} (hp : p ≤ 19) (h : packedProduct p g a b c q) :
    rv p g a * rv p g b = rv p g c := by
  have ht := congrArg (AdjoinRoot.mk (rep p g)) (residue_check hp h)
  simp only [map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero, map_zero] at ht
  exact sub_eq_zero.mp ht

private def powerClaim (p g n a : ℕ) : Prop := rv p g 32 ^ (p ^ n) = rv p g a

private theorem power_zero (p g : ℕ) : powerClaim p g 0 32 := by
  rw [powerClaim, pow_zero, pow_one]

private theorem power_end {p g n : ℕ} (h : powerClaim p g n 32) :
    rep p g ∣ X ^ (p ^ n : ℕ) - X := by
  rw [← AdjoinRoot.mk_eq_mk, map_pow, ← rep_X p]
  exact h

private theorem step13 {g n a : ℕ} (h : powerClaim 13 g n a)
    (b c d e f q₁ q₂ q₃ q₄ q₅ : ℕ)
    (hc : packedProduct 13 g a a b q₁ ∧ packedProduct 13 g b b c q₂ ∧ packedProduct 13 g c c d q₃ ∧
      packedProduct 13 g d c e q₄ ∧ packedProduct 13 g e a f q₅) :
    powerClaim 13 g (n + 1) f := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc
  have hp : 13 ≤ (19 : ℕ) := by decide
  unfold powerClaim at h ⊢
  rw [pow_succ, pow_mul, h]
  let y := rv 13 g a
  calc
    _ = (((y * y) * (y * y)) * ((y * y) * (y * y))) * ((y * y) * (y * y)) * y := by
      dsimp [y]
      ring
    _ = _ := by
      dsimp [y]
      rw [mul_check hp h₁, mul_check hp h₂, mul_check hp h₃, mul_check hp h₄, mul_check hp h₅]

private theorem step19 {g n a : ℕ} (h : powerClaim 19 g n a)
    (b c d e f j q₁ q₂ q₃ q₄ q₅ q₆ : ℕ)
    (hc : packedProduct 19 g a a b q₁ ∧ packedProduct 19 g b b c q₂ ∧ packedProduct 19 g c c d q₃ ∧
      packedProduct 19 g d d e q₄ ∧ packedProduct 19 g e b f q₅ ∧ packedProduct 19 g f a j q₆) :
    powerClaim 19 g (n + 1) j := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc
  have hp : 19 ≤ (19 : ℕ) := le_rfl
  unfold powerClaim at h ⊢
  rw [pow_succ, pow_mul, h]
  let y := rv 19 g a
  let z := ((y * y) * (y * y)) * ((y * y) * (y * y))
  calc
    _ = (z * z) * (y * y) * y := by
      dsimp [z, y]
      ring
    _ = _ := by
      dsimp [z, y]
      rw [mul_check hp h₁, mul_check hp h₂, mul_check hp h₃, mul_check hp h₄, mul_check hp h₅,
        mul_check hp h₆]

private def codeG13 : ℕ := 1625699600917780282055447582984

private theorem g13_rep : rep 13 codeG13 = g13 := by
  unfold g13
  exact rep_poly _ _ _ (by decide) (by decide)

private theorem g13_1 : powerClaim 13 codeG13 1 36893488147419103232 :=
  step13 (power_zero 13 codeG13)
    1024 1048576 1099511627776 1152921504606846976 36893488147419103232
    0 0 0 0 0
    (by unfold packedProduct; decide)

private theorem g13_2 : powerClaim 13 codeG13 2 12846359986049518257075103749 :=
  step13 g13_1
    285120442829048567147989933155 119156566079215461605367129312 2598213328307912667012563072
    329604229687456577820744194155 12846359986049518257075103749
    1210396683 12664936330394168054432210246 11529790327713171053141660864
    240620178653240959433052202 9345116837714702721
    (by unfold packedProduct; decide)

private theorem g13_3 : powerClaim 13 codeG13 3 277538325831143032921376755020 :=
  step13 g13_2
    446006975711737483997399263241 204391091978826640177691106444 446052683710104324362324738379
    365398098271085865390983784555 277538325831143032921376755020
    10999804123453881821727074 5353552418689200850643163527 15133531015029800099960458626
    3832752144408774174837153959 470428322259152701030018215
    (by unfold packedProduct; decide)

private theorem g13_4 : powerClaim 13 codeG13 4 325811974715061238817242722568 :=
  step13 g13_3
    247786386443106872986618045516 50839411071259191112067319111 213169028202670574851461295104
    251499225262128427028619300131 325811974715061238817242722568
    12418094285613354581264543050 12621415008085983341441326473 1589852228617410544242068491
    6667415974029976353358615851 4149269937288532109990854762
    (by unfold packedProduct; decide)

private theorem g13_5 : powerClaim 13 codeG13 5 169956963120120686645997667652 :=
  step13 g13_4
    445973089221657127919306309670 444433974437674121742997592195 484423837933603153477727623304
    326971143288776010935182791689 169956963120120686645997667652
    15017665320775955423453914340 5342554135456544074020204713 5002768952121503166406765701
    2477326352894440391532713034 15323136065699926293075070242
    (by unfold packedProduct; decide)

private theorem g13_6 : powerClaim 13 codeG13 6 88255445556965438770831824104 :=
  step13 g13_5
    284968185616998126653857072162 277306019600269153435855719781 399095666984144752686424925287
    328524685155288522192316273026 88255445556965438770831824104
    3952209057749114184760664069 12660218500792594369126572328 12426631155075385309546194028
    6508110631303991404365456425 7515028083209804858223994048
    (by unfold packedProduct; decide)

private theorem g13_7 : powerClaim 13 codeG13 7 207009252509249227137412833544 :=
  step13 g13_6
    438626295716495049023029515394 90842398124382917459393651014 172162334026514023433525857378
    198158734804224526663981343940 207009252509249227137412833544
    5157588341112726766091247915 5267630110830666598678865955 4961480303645607279590605185
    10378943573195024864691757153 12767885987233387429020967299
    (by unfold packedProduct; decide)

private theorem g13_8 : powerClaim 13 codeG13 8 368021502823826196657840623810 :=
  step13 g13_7
    484470990840247863886160733259 477935613183095470304825255944 7621262250251080192765396362
    401453402828203702167503911 368021502823826196657840623810
    14902772241522499663173101605 1368695439590361956396375238 1252499098727186876883736842
    282144027870848388656665793 13492102358484035836452074
    (by unfold packedProduct; decide)

private theorem g13_9 : powerClaim 13 codeG13 9 88166969844112266836819685416 :=
  step13 g13_8
    201982954593249237782045624576 9143568002429122733130587232 241401116473915774406554234092
    168754156123815883330655924360 88166969844112266836819685416
    3907257811439481263243729159 14865152777302019333721130336 12091844597870768926271877
    117721919934103538412561580 12572876088095475455912650785
    (by unfold packedProduct; decide)

private theorem g13_10 : powerClaim 13 codeG13 10 42484452930352794717663928673 :=
  step13 g13_9
    435759812361079853437688349730 125042909342039884843393812521 39698909435395759674943122826
    446127704373485751160470244352 42484452930352794717663928673
    5147729258148055801863150987 5077906485093276917929748513 11188808397121834651453892612
    3876202276194276653438009672 11607200618957772187259509832
    (by unfold packedProduct; decide)

private theorem g13_11 : powerClaim 13 codeG13 11 323502769306804836047715860713 :=
  step13 g13_10
    124188162523581824245652883498 356540119629294075357566478662 48367918219913032077123130434
    243023194028477509609872032129 323502769306804836047715860713
    1551441535221324230679366887 11461070525416625877476811042 4185572803534538548483982465
    11453491164181561828760919235 7479861382023925742155477100
    (by unfold packedProduct; decide)

private theorem g13_12 : powerClaim 13 codeG13 12 288713476647040367480068702307 :=
  step13 g13_11
    323348219120865459502437115238 163872359925226731898739362947 320783867867422537708779667721
    1327523666218405639719231879 288713476647040367480068702307
    15292054508862169355353628843 15293378108949430084290322665 3921806494722495420995874880
    7543783747557387562199909705 310886496953631289699015745
    (by unfold packedProduct; decide)

private theorem g13_13 : powerClaim 13 codeG13 13 10099712359243997569246108994 :=
  step13 g13_12
    399012284152489392428275771784 288763117136225882283936095589 481650597515309994922018511943
    13623812592563866458652835914 10099712359243997569246108994
    12767466960025491583663278469 11573394306672761937877933449 12768868356800544078381226252
    7866675370060378976023546920 469516824792003323384533098
    (by unfold packedProduct; decide)

private theorem g13_14 : powerClaim 13 codeG13 14 440752639588191895280515523786 :=
  step13 g13_13
    281442807830464722698986819974 437199599511504099705245281472 134094066189660928094865923360
    124107192869436042189953084806 440752639588191895280515523786
    14936000107541807340260579 12534488964783744046972829803 5430503056558705733519319264
    8938797815004995813192860969 425579753952973712578936938
    (by unfold packedProduct; decide)

private theorem g13_15 : powerClaim 13 codeG13 15 316965063727311597580032641254 :=
  step13 g13_14
    91923510480228513483607506952 86888030299801357400185122021 410185325510364810993016736042
    43797389911542471768996646115 316965063727311597580032641254
    4961481271017547405712271685 5108054365674596240961213705 5000498965218785185086349610
    8908991189756239319811692737 13737303040246913583724829059
    (by unfold packedProduct; decide)

private theorem g13_16 : powerClaim 13 codeG13 16 278662659039547521415008887882 :=
  step13 g13_15
    326858936351859424961663935528 166013372356316169095997461505 87134614236687464193714367523
    371783415708722797401980904460 278662659039547521415008887882
    15205004914776809059902592074 15132352783770461475022406019 4036951968022322676008030371
    10023548790049591923437542759 8943873176911047360007674155
    (by unfold packedProduct; decide)

private theorem g13_17 : powerClaim 13 codeG13 17 251303462074035411057808638118 :=
  step13 g13_16
    407291080151291790980842292585 250182790235137504267439767777 279569193107821377708172518
    83216875576864099907594780713 251303462074035411057808638118
    12459275684037009176425303104 11451109848801684302553359658 12548880262355787154610952449
    3900684090642576728789259 1287630223031421856907593956
    (by unfold packedProduct; decide)

private theorem g13_18 : powerClaim 13 codeG13 18 324776945393641089485648571554 :=
  step13 g13_17
    249067897164834915607341216035 202107244914766274508844341259 251661193017849783696055609736
    80892894915816289516745957508 324776945393641089485648571554
    12502800631199116281379131785 12581331157972902950883132643 14869977958581939296833636742
    5389626398374364610384043396 15286946275488397713912929510
    (by unfold packedProduct; decide)

private theorem g13_19 : powerClaim 13 codeG13 19 32 :=
  step13 g13_18
    1407316164119533424496126984 408955617710212628541448914118 52311429592611593664783980773
    208374281857573595453572060480 32
    14905080234663926602313960550 1672975755090479089198244 11227492799813769406692037676
    12651414756482365115972426887 1511238000176177585295992960
    (by unfold packedProduct; decide)

theorem g13_dvd : g13 ∣ X ^ (13 ^ 19 : ℕ) - X := by
  rw [← g13_rep]
  exact power_end g13_19

private def codeG19 : ℕ := 1642805720891275492963279503595

private theorem g19_rep : rep 19 codeG19 = g19 := by
  unfold g19
  exact rep_poly _ _ _ (by decide) (by decide)

private theorem g19_1 : powerClaim 19 codeG19 1 39614081257132168796771975168 :=
  step19 (power_zero 19 codeG19)
    1024 1048576 1099511627776 1208925819614629174706176 1237940039285380274899124224
    39614081257132168796771975168
    0 0 0 0 0 0
    (by unfold packedProduct; decide)

private theorem g19_2 : powerClaim 19 codeG19 2 178772794687475680988543272144 :=
  step19 g19_1
    558780562253701662635984371201 411545302312828616545085491794 648102037753319311965038093487
    160324304547749113120760806948 376838318370541269053231049230 178772794687475680988543272144
    1636251845368130621558798444 7858590861915958296781882414 6383707280159590380954792336
    11347148342367945051977681128 22918251634133255143253461286 11575885087292258779713125762
    (by unfold packedProduct; decide)

private theorem g19_3 : powerClaim 19 codeG19 3 293607103289889232733444941094 :=
  step19 g19_2
    43534989523358585956334086514 134019685678937482901529373807 536347774733901077190085199945
    173350858036788217551959361648 40058456537183912666880776672 293607103289889232733444941094
    19944197267828539834942723181 1871686434157591499599584592 11534750308043008588469744683
    21219530628308141174427943378 5234776576393319335772302370 5655669581148349559541509391
    (by unfold packedProduct; decide)

private theorem g19_4 : powerClaim 19 codeG19 4 44729548751468963221906755142 :=
  step19 g19_3
    79790817621927145627806870543 488254172039492003292313363460 54836362296482744842907363890
    449806808197669410511606007278 417463054640870325807751856394 44729548751468963221906755142
    13902008430738891509300626862 5048644790901430627988476136 13931984778744203554340679173
    1833010167975830660855219588 4261556277566649485148488973 16790938466030844899711133937
    (by unfold packedProduct; decide)

private theorem g19_5 : powerClaim 19 codeG19 5 291459254183162246244172249168 :=
  step19 g19_4
    636439393569141342496092239075 446049323463997596864841421383 323463932901532241453822030209
    43529074794144828257315493233 494054528621522979341336615138 291459254183162246244172249168
    1956504788820458160509241507 11223685362369143528002851278 9382674550978297447834499629
    9330762389971540730543573378 19859143939487152033396474369 15335920621713911550213234826
    (by unfold packedProduct; decide)

private theorem g19_6 : powerClaim 19 codeG19 6 119168960955074751069275914566 :=
  step19 g19_5
    444575263068161817197215585799 136259334362821266379530225899 84317976339192249497052980331
    399290070795318393663704515944 534925698743142215867834705314 119168960955074751069275914566
    14297060394978442571643427182 9259553051905809198939833920 11267586702901294177982979594
    5666617849297381797997521100 19115882822855089713273935409 18807413984965119531062402091
    (by unfold packedProduct; decide)

private theorem g19_7 : powerClaim 19 codeG19 7 10267722837517763808852087854 :=
  step19 g19_6
    46160761758217043319754919077 278886098813010102567998326829 165034477808700581114034751560
    527908907052410441366797028362 608334098550727521429213226450 10267722837517763808852087854
    11701763249954312931626136008 1277085071451612846022051080 14010849960548406284679100646
    20197902904900900333476493905 16677482995583618959896200559 8976893445952500507219169868
    (by unfold packedProduct; decide)

private theorem g19_8 : powerClaim 19 codeG19 8 319987496480677336232678803627 :=
  step19 g19_7
    556079374491636174231142840748 288925125992338881879952721260 254145267735199196175210522022
    530381197715958994907519265932 729161726725280277002949111363 319987496480677336232678803627
    8659095575680749344762383 7902996618470122361297409612 13941559595871732678135069840
    21178354504926126275004122576 13861589689339503165627180114 444188203379683743383160104
    (by unfold packedProduct; decide)

private theorem g19_9 : powerClaim 19 codeG19 9 437077554346348141267154156897 :=
  step19 g19_8
    369068255954889691667721954406 635120077723152553750693100838 734295502098552142005527879041
    60122463380919846449463707822 418560400312381985704306149900 437077554346348141267154156897
    8937024343978589152806975719 6271159886485217660188960993 11470300426585432384974536017
    1785712761194800413668541860 11771821360393544813137607178 5500091996959222221165277189
    (by unfold packedProduct; decide)

private theorem g19_10 : powerClaim 19 codeG19 10 285351384256548616719995766050 :=
  step19 g19_9
    679831371269221353336486632751 41295028906263610256378606994 646872338101560770950334614951
    648933371670745111379439654406 14875917265136910295034533925 285351384256548616719995766050
    9291161883896568268772611408 5005305124723807277320287333 1719443759170571013754175919
    11580318515697487364915168816 7506561729735649844186724646 699457047302590289106123874
    (by unfold packedProduct; decide)

private theorem g19_11 : powerClaim 19 codeG19 11 5187936562413625216023595599 :=
  step19 g19_10
    129424472056579949600226577609 282415387563830407877504699634 609623069732784023553781858442
    285113720025256250377443297582 405123675040473701379419122960 5187936562413625216023595599
    13774576360537773149469849795 11341582752842860888205791780 14170330815897771273775918605
    20095218856945852613822847373 3178395181382723733801738282 16521869768910490503538609413
    (by unfold packedProduct; decide)

private theorem g19_12 : powerClaim 19 codeG19 12 453521655399159779279941176610 :=
  step19 g19_11
    402996726024878956073620773376 529105027088819201455401580641 279088429724233362883842981384
    95671262212412715806188153895 83257868851580778294621209829 453521655399159779279941176610
    20023167246310227447990417 6852739432588445836660619852 21062560245559025549651094952
    14026239984584830675267917376 1898623060436905184820735555 320638614067346591889949105
    (by unfold packedProduct; decide)

private theorem g19_13 : powerClaim 19 codeG19 13 285229544170079723756478433477 :=
  step19 g19_12
    656362176023337641049185399809 260319292365636761625754094026 608257018691793933594865677450
    21398100985163371280905667663 4992190716528676982587964493 285229544170079723756478433477
    9334434359762119459004946498 11193611082107912211806921933 21288015506853655412978823747
    20387480935069410198604226726 252154929918941677625786926 248379294481750598050029742
    (by unfold packedProduct; decide)

private theorem g19_14 : powerClaim 19 codeG19 14 447601158396694521862010708204 :=
  step19 g19_13
    407766529858034782446854121005 645253502950693818281216851458 56215700203982682894942702095
    735737790960695463298767264304 22379839582406696656501425514 447601158396694521862010708204
    13792953891646548977601773704 6267354203036775367993466986 11820092900301596074850073778
    1905959455898646906212991328 11692925447719773968936277106 481703126868023829381651936
    (by unfold packedProduct; decide)

private theorem g19_15 : powerClaim 19 codeG19 15 481604936008614639013132282409 :=
  step19 g19_14
    204342504189021310753483866384 409152530947688456466262730034 412553513623063339038739174953
    564595483404946398030255441072 726801370090991321463919805771 481604936008614639013132282409
    8757839247970765424262818947 8020214626091056335778034989 6322795424547974431131282753
    6434365306796169904842116402 16561389394080205599527835685 9998387069984998870075127302
    (by unfold packedProduct; decide)

private theorem g19_16 : powerClaim 19 codeG19 16 334956287323883937132185724010 :=
  step19 g19_15
    692146500732651805841582109000 650470450840477584862254276076 168865537986691484100272210499
    650471659766297199491427933676 693384440771937186116481232200 334956287323883937132185724010
    13716782931745616795787134097 5660765123844823576306328995 11621786869320156446695041394
    20389862685265046550610389265 7755679800565630045784291400 18037644816690715992402666032
    (by unfold packedProduct; decide)

private theorem g19_17 : powerClaim 19 codeG19 17 636856129696795004275944202342 :=
  step19 g19_16
    642845435743556636266377285836 537286965948393387546680244326 479259492511345144539842621644
    286042998592056680568232386635 437382353545236203189585397958 636856129696795004275944202342
    9030091891714808832252482728 11549331704942192683221469616 21480839231391828504632953328
    14057437915445500498303011008 21363086949473017370841957576 15481919805766289078705361393
    (by unfold packedProduct; decide)

private theorem g19_18 : powerClaim 19 codeG19 18 564670452120614443220923304336 :=
  step19 g19_17
    735658497511315136171453286471 7565964736282849708327979592 680956684121332099190079503404
    47632186423036249631791588937 732181246747340575936272712904 564670452120614443220923304336
    11236323817829300651796154381 1719789521760458930318155074 21175657980639777799817219
    5588165745448713995695695950 22364571694796291229842743877 3798577637379731339419421711
    (by unfold packedProduct; decide)

private theorem g19_19 : powerClaim 19 codeG19 19 526333743805570413383208187375 :=
  step19 g19_18
    163855691834663922885216895271 614730862572698590192476358795 639373417547480425870329951823
    576283498730875998064604653570 478007089815543867193041166882 526333743805570413383208187375
    8124371774228468114384303150 19905511749001442834416678464 20312946996454376327422181505
    11506576440863029968471491715 22302798407239174119288650184 20507475419086188328728838533
    (by unfold packedProduct; decide)

private theorem g19_20 : powerClaim 19 codeG19 20 562544854805439305880506208423 :=
  step19 g19_19
    575895357693492194812889732651 319595602521363687919634755008 491594443266994854429000639844
    693263780914685813807107256554 410012601568096714547705366058 562544854805439305880506208423
    21246280116181449075469893808 7592449723052379382813525163 8949829334490269586854087786
    13775110322456518066396808516 12582726723509556140254273840 20313851509084061844789233165
    (by unfold packedProduct; decide)

private theorem g19_21 : powerClaim 19 codeG19 21 600750904941854526399023458543 :=
  step19 g19_20
    528640877511844095529919755474 239215141719048733956806651250 692376610837293826734594371720
    525008764839626608071327361519 595469712187550570573058098285 600750904941854526399023458543
    7435392682008537947339010632 21052816373262599305653715214 21490547065530558707895770600
    5654188758247042487690639649 21751265043161990160779936781 1256153554549061315765810240
    (by unfold packedProduct; decide)

private theorem g19_22 : powerClaim 19 codeG19 22 281330353167582026250982766725 :=
  step19 g19_21
    714763432131968436743568505325 175953238616798418845238109702 333164248643508711039844763691
    401455903908798049967372839395 524269201927970932876496733351 281330353167582026250982766725
    20040558371678034401888322978 1552547090969601015209630849 20051519981452576175808660516
    9131510776181420509761743081 11191045767877693494698444335 6626707184370324228721062480
    (by unfold packedProduct; decide)

private theorem g19_23 : powerClaim 19 codeG19 23 48901178760355723245316547649 :=
  step19 g19_22
    640144965781195874891724065892 415378847635949086517500130784 86015497601345948952152781251
    656122861350839887269461528832 61294106382072315052204294414 48901178760355723245316547649
    13633757895235451224770948430 11277356022112002760143572273 6499723942366730542874436625
    5088530786118779235432179014 11223876919878131008612572528 8755170067462301882269447176
    (by unfold packedProduct; decide)

private theorem g19_24 : powerClaim 19 codeG19 24 731661741492254803584148837835 :=
  step19 g19_23
    285003359310912809521090266542 532899992634399282797907283122 126972612298481676383001252196
    686336286323797812492522297383 334495503668405082666954175713 731661741492254803584148837835
    1433825036333921858881074404 13783050634447523026516062763 21133837167982013097311814929
    11624474706292816901466897766 6695193302527067292605523982 10580729266803389226961683878
    (by unfold packedProduct; decide)

private theorem g19_25 : powerClaim 19 codeG19 25 14288753926505056981687512267 :=
  step19 g19_24
    11228701574541394629195546183 167748750549873794003185768966 478007541069381829189036218820
    22719548728551692479742002221 99676558585240042428684548432 14288753926505056981687512267
    1944348814551930969660934656 6425013864012666418430384 20086772521788509822735695407
    13866727663282711156179020226 12371800612953577921454188 21555529953248794803051757679
    (by unfold packedProduct; decide)

private theorem g19_26 : powerClaim 19 codeG19 26 299794375499208961399495863366 :=
  step19 g19_25
    44624571646494441347151903249 180217576697185212323760056427 1564435234703838415108030573
    158659998381646735133705803943 321058060618696932287080074821 299794375499208961399495863366
    8729828719525031162616998 1948923352323380350656521640 20255004801124340086459610447
    1490469700846720964270317 5666469240920776105000251968 469310037941462872830980513
    (by unfold packedProduct; decide)

private theorem g19_27 : powerClaim 19 codeG19 27 158938163621011801167334192331 :=
  step19 g19_26
    487062317314438657387016501451 655581717622025119852495510760 133743775616887781282623441445
    198627091999197098373988716718 167322743064316866810438133264 158938163621011801167334192331
    13669818147585449236409623748 13753365194500721964242829388 11415029556729314429536322094
    11529773843038134751281381505 4424862563157299060903291952 11230320358261870351981357350
    (by unfold packedProduct; decide)

private theorem g19_28 : powerClaim 19 codeG19 28 556315144091401211296288845103 :=
  step19 g19_27
    572297301810600863792412890441 133865571444909029771147811139 198384894690023257154791533
    647611945658284464708400554536 673594143290574674873164078466 556315144091401211296288845103
    20131081240517097899246850085 8025243117662261181784752462 11528447049614634643068782730
    7275166889089621822470 19165478881678449395104780751 14215762661799788457248464107
    (by unfold packedProduct; decide)

private theorem g19_29 : powerClaim 19 codeG19 29 175803522897883847174359566466 :=
  step19 g19_28
    491831425779129880552157725925 19039679985911012153060925481 640017729257630944184469362220
    86003107249489762792260192324 83658879224164470446765774882 175803522897883847174359566466
    7899700214356873887649150145 13788454274932835164098731377 19619674828461434034431432
    11275969108034173497341360267 6316683751874179263444890028 11182946572590098968425738374
    (by unfold packedProduct; decide)

private theorem g19_30 : powerClaim 19 codeG19 30 32 :=
  step19 g19_29
    120277629976285222890482672197 282676558214165852763858190507 557163140810178364473103387148
    438853842222505868645068313641 642736495878254565097868865568 32
    20058733984281258710774644940 11181889915473972618503471555 14173690144078110275350370851
    7515909572697108394034859022 17527697858267236597725664747 9370969954231023094592738528
    (by unfold packedProduct; decide)

theorem g19_dvd : g19 ∣ X ^ (19 ^ 30 : ℕ) - X := by
  rw [← g19_rep]
  exact power_end g19_30

private def codeQ19 : ℕ := 1554

private theorem q19_rep : rep 19 codeQ19 = q19 := by
  unfold q19
  exact rep_poly _ _ _ (by decide) (by decide)

private theorem q19_1 : powerClaim 19 codeQ19 1 579 :=
  step19 (power_zero 19 codeQ19)
    97 458 427 453 105 579
    1 9 6 17 4 3
    (by unfold packedProduct; decide)

private theorem q19_2 : powerClaim 19 codeQ19 2 32 :=
  step19 q19_1
    522 174 204 169 530 32
    1 9 6 17 4 3
    (by unfold packedProduct; decide)

theorem q19_pow : q19 ∣ X ^ (19 ^ 2 : ℕ) - X := by
  rw [← q19_rep]
  exact power_end q19_2

theorem q19_dvd : q19 ∣ g19 := by
  have hc : packedProduct 19 0 codeQ19 1719742481119665745970796776 codeG19 0 := by
    unfold packedProduct
    decide
  have ht := residue_check le_rfl hc
  rw [rep_zero, zero_mul, sub_zero, q19_rep, g19_rep] at ht
  exact ⟨_, (sub_eq_zero.mp ht).symm⟩

theorem g19_q_dvd : g19 ∣ (X ^ (19 ^ 15 : ℕ) - X) * q19 := by
  have ha : packedProduct 19 codeG19 481604936008614639013132282409 codeQ19
      49728 397 := by
    unfold packedProduct
    decide
  have hb : packedProduct 19 codeG19 32 codeQ19 49728 0 := by
    unfold packedProduct
    decide
  have ht := (mul_check le_rfl ha).trans (mul_check le_rfl hb).symm
  have hpow := g19_15
  unfold powerClaim at hpow
  rw [← hpow] at ht
  unfold rv at ht
  rw [g19_rep, q19_rep, rep_X] at ht
  rw [sub_mul, ← AdjoinRoot.mk_eq_mk, map_mul, map_mul, map_pow]
  exact ht

end ResidueCert

section
open Polynomial

theorem elim_degree : eliminant.natDegree = 20 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le Finset.univ
      (fun k : Fin 21 => C (elimCoeffs k) * X ^ k.val)
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)
  · change (fromCoeffs elimCoeffs).coeff (20 : Fin 21).val ≠ 0
    rw [fromCoeffs_coeff]
    decide

theorem elim_ne : eliminant ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < eliminant.natDegree by rw [elim_degree]; norm_num)

def normEntry (i : Fin 21) : ℤ :=
  if i.val = 20 then 1 else elimCoeffs i * elimCoeffs 20 ^ (19 - i.val)

theorem normEntry_eq (i : Fin 21) :
    eliminant.integralNormalization.coeff i.val = normEntry i := by
  have hl : eliminant.leadingCoeff = elimCoeffs 20 := by
    rw [leadingCoeff, elim_degree]
    exact fromCoeffs_coeff elimCoeffs 20
  unfold normEntry
  by_cases h : i.val = 20
  · rw [if_pos h, h, ← elim_degree, integralNormalization_coeff_natDegree elim_ne]
  · rw [if_neg h, integralNormalization_coeff_ne_natDegree (p := eliminant) (i := i.val) (by rwa [elim_degree]),
      elim_degree, hl, show eliminant.coeff i.val = elimCoeffs i from fromCoeffs_coeff _ _]

theorem reduction_eq (p : ℕ) (l : List ℕ) (hl : l.length = 21)
    (hc : ∀ i : Fin 21, normEntry i % (p : ℤ) = (l.getD i.val 0 : ℤ) % (p : ℤ)) :
    eliminant.integralNormalization.map (Int.castRingHom (ZMod p)) = ResidueCert.poly p l := by
  apply Polynomial.ext
  intro n
  rw [coeff_map, ResidueCert.coeff_poly]
  by_cases h : n < 21
  · let i : Fin 21 := ⟨n, h⟩
    have hi := (ZMod.intCast_eq_intCast_iff' _ _ p).mpr (hc i)
    rw [Int.cast_natCast, ← normEntry_eq] at hi
    exact hi
  · have hd : eliminant.integralNormalization.natDegree < n := by
      rw [natDegree_integralNormalization, elim_degree]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hd, map_zero, List.getD_eq_default l 0
        (show l.length ≤ n by rw [hl]; omega), Nat.cast_zero]

theorem reduction13 :
    eliminant.integralNormalization.map (Int.castRingHom (ZMod 13)) = ResidueCert.g13 := by
  unfold ResidueCert.g13
  apply reduction_eq
  · rfl
  decide

theorem reduction19 :
    eliminant.integralNormalization.map (Int.castRingHom (ZMod 19)) = ResidueCert.g19 := by
  unfold ResidueCert.g19
  apply reduction_eq
  · rfl
  decide

end

section IntegralRoots

open scoped NumberField

private theorem enumerate_roots {α : Type} (s : Multiset α) (n : ℕ) (hc : s.card = n) :
    ∃ x : Fin n → α, s = Finset.univ.val.map x := by
  subst n
  rw [← Multiset.length_toList s]
  refine ⟨s.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private theorem cast_map_twice {S T : Type} [CommRing S] [CommRing T]
    (g : Polynomial ℤ) (j : S →+* T) :
    (g.map (Int.castRingHom S)).map j = g.map (Int.castRingHom T) := by
  rw [Polynomial.map_map, Subsingleton.elim (j.comp (Int.castRingHom S)) (Int.castRingHom T)]

/-- The rational algebra used to construct the splitting field is unique. -/
private theorem galois_of_rat_normal {K : Type} [Field K] [NumberField K]
    (h : ∃ A : Algebra ℚ K, @Normal ℚ K inferInstance inferInstance A) : IsGalois ℚ K := by
  refine isGalois_iff.mpr ⟨inferInstance, ?_⟩
  let A₀ : Algebra ℚ K := inferInstance
  obtain ⟨A, hA⟩ := h
  rw [Subsingleton.elim A A₀] at hA
  exact hA

private theorem integral_split {K : Type} [Field K] (g : Polynomial ℤ) (hm : g.Monic)
    (hs : (g.map (Int.castRingHom K)).Splits) :
    (g.map (Int.castRingHom (𝓞 K))).Splits := by
  apply Polynomial.Splits.of_splits_map_of_injective
    (NumberField.RingOfIntegers.coe_injective (K := K))
  · rw [cast_map_twice]
    exact hs
  · intro a ha
    rw [cast_map_twice] at ha
    have he := Polynomial.isRoot_of_mem_roots ha
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at he
    have hi : IsIntegral ℤ a := ⟨g, hm, he⟩
    exact ⟨⟨a, hi⟩, rfl⟩

/-- The integral roots are enumerated with multiplicities before reduction. -/
theorem integral_roots (hdeg : eliminant.natDegree = 20) (hne : eliminant ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : K →+* ℂ) (x : Fin 20 → 𝓞 K),
      (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots =
        Finset.univ.val.map x := by
  let f := eliminant.integralNormalization.map (Int.castRingHom ℚ)
  let K := f.SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ K
  have hn : ∃ A : Algebra ℚ K, @Normal ℚ K inferInstance inferInstance A :=
    ⟨_, Polynomial.SplittingField.instNormal f⟩
  let emb : K →+* ℂ :=
    (Polynomial.SplittingField.lift f (IsAlgClosed.splits (f.map (algebraMap ℚ ℂ)))).toRingHom
  refine ⟨K, inferInstance, inferInstance, galois_of_rat_normal hn, emb, ?_⟩
  have hm := Polynomial.monic_integralNormalization hne
  have hs : (eliminant.integralNormalization.map (Int.castRingHom K)).Splits := by
    have ht := Polynomial.SplittingField.splits
      (eliminant.integralNormalization.map (Int.castRingHom ℚ))
    rw [cast_map_twice] at ht
    exact ht
  have hb := integral_split _ hm hs
  apply enumerate_roots
  rw [← hb.natDegree_eq_card_roots, hm.natDegree_map,
    Polynomial.natDegree_integralNormalization, hdeg]

theorem unscale_roots {K : Type} [Field K] [NumberField K]
    (hdeg : eliminant.natDegree = 20) (hne : eliminant ≠ 0) (x : Fin 20 → 𝓞 K)
    (hx : (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots =
      Finset.univ.val.map x) (i : Fin 20) :
    (eliminant.map (Int.castRingHom K)).eval ((x i : K) / eliminant.leadingCoeff) = 0 := by
  have hi : x i ∈ (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots := by
    rw [hx]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have he := Polynomial.isRoot_of_mem_roots hi
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at he
  have hk := congrArg (algebraMap (𝓞 K) K) he
  rw [Polynomial.ringHom_eval₂_intCastRingHom, map_zero] at hk
  have hc : Int.castRingHom K eliminant.leadingCoeff ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  have hd : 1 ≤ eliminant.natDegree := by rw [hdeg]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hr := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (Int.castRingHom K)
    (algebraMap (𝓞 K) K (x i) / Int.castRingHom K eliminant.leadingCoeff)
  rw [mul_div_cancel₀ _ hc, hk] at hr
  rw [Polynomial.eval_map]
  exact (mul_eq_zero.mp hr.symm).resolve_left (pow_ne_zero _ hc)

end IntegralRoots

section
open scoped NumberField

/-- Reduce the integers of a Galois number field at one prime over p.
The automorphism on the integer ring extends to the fraction field. -/
theorem lift_frobenius (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (red : 𝓞 K →+* F)
      (σ : Gal(K/ℚ)), ∀ x : 𝓞 K, ∃ y : 𝓞 K, (y : K) = σ (x : K) ∧ red y = red x ^ p := by
  obtain ⟨Q, hQ, hQP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)})
  have hc : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← hQP.over, Int.card_ideal_quot]
  haveI : CharP (ℤ ⧸ Ideal.span {(p : ℤ)}) p := ringChar.of_eq (Int.ringChar_idealQuot p)
  have hchar : CharP (𝓞 K ⧸ Q) p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ Q)) p hp.out.ne_zero
  letI : Finite (𝓞 K ≃ₐ[ℤ] 𝓞 K) :=
    Finite.of_equiv Gal(K/ℚ) (galRestrict ℤ ℚ K (𝓞 K)).toEquiv
  haveI : Algebra.IsInvariant ℤ (𝓞 K) (𝓞 K ≃ₐ[ℤ] 𝓞 K) :=
    Algebra.isInvariant_of_isGalois' ℤ ℚ K (𝓞 K)
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (𝓞 K ≃ₐ[ℤ] 𝓞 K) Q
  refine ⟨𝓞 K ⧸ Q, Ideal.Quotient.field Q, hchar, Ideal.Quotient.mk Q,
    (galRestrict ℤ ℚ K (𝓞 K)).symm τ, fun x => ⟨τ x, ?_, ?_⟩⟩
  · exact (galRestrict_symm_algebraMap_apply (A := ℤ) (K := ℚ) (L := K) τ x).symm
  · have h := hτ.mk_apply x
    rw [hc] at h
    exact h

end

section
open Polynomial
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

def labels (x : Fin 20 → 𝓞 K) : Fin 20 → K :=
  fun i => (x i : K) / (eliminant.leadingCoeff : K)

theorem roots_image {B : Type} [CommRing B] [IsDomain B] (f : 𝓞 K →+* B)
    (x : Fin 20 → 𝓞 K)
    (hx : (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots =
      Finset.univ.val.map x) :
    (eliminant.integralNormalization.map (Int.castRingHom B)).roots =
      Finset.univ.val.map (fun i => f (x i)) := by
  have hm := monic_integralNormalization elim_ne
  have he := (hm.map (Int.castRingHom (𝓞 K))).roots_map_of_card_eq_natDegree f (by
    rw [hx, Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin,
      hm.natDegree_map, natDegree_integralNormalization, elim_degree])
  rw [hx, Multiset.map_map, cast_map_twice] at he
  exact he.symm

theorem roots_member {B : Type} [CommRing B] [IsDomain B] {g : B[X]} {u : Fin 20 → B}
    (hu : g.roots = Finset.univ.val.map u) (i : Fin 20) : g.IsRoot (u i) := by
  apply isRoot_of_mem_roots
  rw [hu]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem labels_injective (x : Fin 20 → 𝓞 K) (hi : Function.Injective x) :
    Function.Injective (labels x) := by
  have hl : (eliminant.leadingCoeff : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr elim_ne)
  intro i j hij
  exact hi (NumberField.RingOfIntegers.coe_injective ((div_left_inj' hl).mp hij))

theorem permutation_on_roots (x : Fin 20 → 𝓞 K)
    (hx : (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots =
      Finset.univ.val.map x)
    (hi : Function.Injective x) (σ : Gal(K/ℚ)) :
    ∃ τ ∈ rootGroup (labels x), ∀ i, (x (τ i) : K) = σ (x i : K) := by
  let e := algebraMap (𝓞 K) K
  have ha := roots_image (σ.toRingEquiv.toRingHom.comp e) x hx
  have hb := roots_image e x hx
  have hex (i : Fin 20) : ∃ j, (x j : K) = σ (x i : K) := by
    have hm : σ (x i : K) ∈ (eliminant.integralNormalization.map (Int.castRingHom K)).roots := by
      rw [ha]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [hb] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    exact ⟨j, hj⟩
  choose t ht using hex
  have hinj : Function.Injective t := by
    intro i j h
    apply hi
    apply NumberField.RingOfIntegers.coe_injective
    apply σ.injective
    change σ (x i : K) = σ (x j : K)
    rw [← ht i, ← ht j, h]
  let τ : Equiv.Perm (Fin 20) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ, ⟨σ.toRingEquiv, fun i => ?_⟩, ht⟩
  change σ ((x i : K) / (eliminant.leadingCoeff : K)) =
    (x (t i) : K) / (eliminant.leadingCoeff : K)
  rw [map_div₀, map_intCast, ht]

theorem permutation_at_prime [IsGalois ℚ K] (x : Fin 20 → 𝓞 K)
    (hx : (eliminant.integralNormalization.map (Int.castRingHom (𝓞 K))).roots =
      Finset.univ.val.map x)
    (p : ℕ) [Fact p.Prime] (g : (ZMod p)[X])
    (hg : eliminant.integralNormalization.map (Int.castRingHom (ZMod p)) = g)
    (hs : g.Separable) :
    Function.Injective (labels x) ∧
    ∃ (F : Type) (_ : Field F) (e : ZMod p →+* F) (u : Fin 20 → F)
      (τ : Equiv.Perm (Fin 20)), τ ∈ rootGroup (labels x) ∧ Function.Injective u ∧
      (g.map e).roots = Finset.univ.val.map u ∧ ∀ i, u (τ i) = u i ^ p := by
  obtain ⟨F, instF, instC, red, σ, hσ⟩ := lift_frobenius K p
  let e := ZMod.castHom (dvd_refl p) F
  let u := fun i => red (x i)
  have hu : (g.map e).roots = Finset.univ.val.map u := by
    rw [← hg, cast_map_twice]
    exact roots_image red x hx
  have hd : (g.map e).roots.Nodup := nodup_roots hs.map
  rw [hu] at hd
  have hi : Function.Injective u :=
    fun i j hij => Multiset.inj_on_of_nodup_map hd i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hx' : Function.Injective x := fun _ _ hij => hi (congrArg red hij)
  obtain ⟨τ, ht, ha⟩ := permutation_on_roots x hx hx' σ
  refine ⟨labels_injective x hx', F, instF, e, u, τ, ht, hi, hu, fun i => ?_⟩
  obtain ⟨y, hy, hr⟩ := hσ (x i)
  have he : x (τ i) = y := NumberField.RingOfIntegers.coe_injective ((ha i).trans hy.symm)
  exact (congrArg red he).trans hr

theorem iterated_residue {F : Type} [Field F] {p : ℕ} {u : Fin 20 → F}
    {τ : Equiv.Perm (Fin 20)} (h : ∀ i, u (τ i) = u i ^ p) (n : ℕ) (i : Fin 20) :
    u ((τ ^ n) i) = u i ^ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, pow_zero, pow_one]
  | succ n ih =>
    rw [pow_succ' τ, Equiv.Perm.mul_apply, h, ih, pow_succ p, pow_mul]

end

section
open Polynomial ResidueCert

local instance prime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance prime19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem sep13 : g13.Separable :=
  (galois_poly_separable (K := ZMod 13) 13 (13 ^ 19)
    (dvd_pow (dvd_refl 13) (by norm_num : (19 : ℕ) ≠ 0))).of_dvd g13_dvd

theorem sep19 : g19.Separable :=
  (galois_poly_separable (K := ZMod 19) 19 (19 ^ 30)
    (dvd_pow (dvd_refl 19) (by norm_num : (30 : ℕ) ≠ 0))).of_dvd g19_dvd

variable {F : Type} [Field F]

theorem cycle13 (e : ZMod 13 →+* F) (u : Fin 20 → F) (τ : Equiv.Perm (Fin 20))
    (hi : Function.Injective u) (hu : (g13.map e).roots = Finset.univ.val.map u)
    (h : ∀ i, u (τ i) = u i ^ 13) :
    (Finset.univ.filter (fun i => τ i = i)).card = 1 ∧ τ ^ 19 = 1 := by
  have ht : τ ^ 19 = 1 := by
    apply Equiv.ext
    intro i
    have hr := (roots_member hu i).dvd (Polynomial.map_dvd e g13_dvd)
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
      eval_X, sub_eq_zero] at hr
    apply hi
    rw [iterated_residue h, Equiv.Perm.one_apply, hr]
  have hn : τ ≠ 1 := by
    intro he
    apply FiniteField.X_pow_card_sub_X_ne_zero F (by norm_num : 1 < (13 : ℕ))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      rw [eval_sub, eval_pow, eval_X, ← h i, he, Equiv.Perm.one_apply, sub_self]
    · rw [Fintype.card_fin, FiniteField.X_pow_card_sub_X_natDegree_eq F
          (by norm_num : 1 < (13 : ℕ))]
      norm_num
  have ho : orderOf τ = 19 := orderOf_eq_prime ht hn
  have hc : τ.IsCycle := Equiv.Perm.isCycle_of_prime_order' (σ := τ)
    (by rw [ho]; norm_num) (by rw [ho, Fintype.card_fin]; norm_num)
  have hs : τ.support.card = 19 := hc.orderOf.symm.trans ho
  have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => τ i = i)
  change (Finset.univ.filter (fun i => τ i = i)).card + τ.support.card =
    (Finset.univ : Finset (Fin 20)).card at ha
  rw [hs, Finset.card_univ, Fintype.card_fin] at ha
  exact ⟨by omega, ht⟩

theorem cycle19 (e : ZMod 19 →+* F) (u : Fin 20 → F) (τ : Equiv.Perm (Fin 20))
    (hi : Function.Injective u) (hu : (g19.map e).roots = Finset.univ.val.map u)
    (h : ∀ i, u (τ i) = u i ^ 19) :
    (∀ i, τ i ≠ i) ∧ (τ ^ 15).support.card = 2 := by
  have hn : ∀ i, τ i ≠ i := by
    intro i he
    have hr : ((X ^ 19 - X : (ZMod 19)[X]).map e).IsRoot (u i) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
        eval_X, ← h i, he, sub_self]
    obtain ⟨z, hz⟩ := (GaloisField.splits_zmod_X_pow_sub_X 19).mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero (ZMod 19) (by norm_num : 1 < (19 : ℕ))) hr
    have hz' := (roots_member hu i).eq_zero
    rw [← hz, eval_map_apply] at hz'
    exact root19 z (e.injective (hz'.trans (map_zero e).symm))
  have hd : (q19.map e).natDegree = 2 := by rw [natDegree_map, q19_degree]
  have hne := ne_zero_of_natDegree_gt (show 0 < (q19.map e).natDegree by rw [hd]; norm_num)
  have hle : (τ ^ 15).support.card ≤ 2 := by
    by_contra! hlt
    apply hne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (q19.map e)
      (hi.comp (Subtype.val_injective (p := fun i => i ∈ (τ ^ 15).support)))
    · intro j
      have hr := (roots_member hu j.val).dvd (Polynomial.map_dvd e g19_q_dvd)
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def,
        eval_mul, eval_sub, eval_pow, eval_X, ← iterated_residue h 15] at hr
      exact (mul_eq_zero.mp hr).resolve_left
        (sub_ne_zero.mpr (hi.ne (Equiv.Perm.mem_support.mp j.property)))
    · rw [Fintype.card_coe, hd]
      exact hlt
  have hg : (g19.map e).natDegree = 20 := by
    rw [← reduction19, cast_map_twice, (monic_integralNormalization elim_ne).natDegree_map,
      natDegree_integralNormalization, elim_degree]
  have hs : (g19.map e).Splits := by
    rw [splits_iff_card_roots, hu, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
      Fintype.card_fin, hg]
  have hg0 := ne_zero_of_natDegree_gt (show 0 < (g19.map e).natDegree by rw [hg]; norm_num)
  have hq := hs.of_dvd hg0 (Polynomial.map_dvd e q19_dvd)
  obtain ⟨z, hz⟩ := hq.exists_eval_eq_zero (by rw [degree_eq_natDegree hne, hd]; norm_num)
  have hroot : (q19.map e).IsRoot z := hz
  have hm := (mem_roots hg0).mpr (hroot.dvd (Polynomial.map_dvd e q19_dvd))
  rw [hu] at hm
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm
  have hr := hroot.dvd (Polynomial.map_dvd e q19_pow)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow, eval_X,
    sub_eq_zero, ← iterated_residue h 2] at hr
  have htwo := hi hr
  have hodd : τ ^ 15 ≠ 1 := by
    intro he
    have hall (n : ℕ) : (τ ^ (2 * n)) i = i := by
      induction n with
      | zero => rw [Nat.mul_zero, pow_zero, Equiv.Perm.one_apply]
      | succ n ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, htwo, ih]
    have he' : (τ ^ (2 * 7 + 1 : ℕ)) i = i := by
      change (τ ^ 15) i = i
      rw [he, Equiv.Perm.one_apply]
    rw [pow_succ', Equiv.Perm.mul_apply, hall] at he'
    exact hn i he'
  exact ⟨hn, Nat.le_antisymm hle (Equiv.Perm.two_le_card_support_of_ne_one hodd)⟩

end

end PairLemmas

open PairLemmas

theorem main_pair :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  obtain ⟨K, instK, instN, instG, emb, x, hx⟩ := integral_roots elim_degree elim_ne
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨hinj, F, instF, e, u, p, hp, hi, hu, h⟩ :=
    permutation_at_prime x hx 13 ResidueCert.g13 reduction13 sep13
  obtain ⟨_, L, instL, d, v, q, hq, hj, hv, k⟩ :=
    permutation_at_prime x hx 19 ResidueCert.g19 reduction19 sep19
  obtain ⟨hfix, hpow⟩ := cycle13 e u p hi hu h
  obtain ⟨hmove, htwo⟩ := cycle19 d v q hj hv k
  exact pair_from_two_primes emb (labels x) hinj
    (unscale_roots elim_degree elim_ne x hx) p q hp hq hfix hpow hmove htwo

end DimensionTen
end

end OAI
