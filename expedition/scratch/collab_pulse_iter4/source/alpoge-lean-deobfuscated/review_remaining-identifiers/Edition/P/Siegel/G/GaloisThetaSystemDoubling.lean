/- Reading edition
Defines level theta values and Galois theta systems, then uses a doubling matrix on paired
coordinates to show correspondences multiply, split, and form additive subgroups with
quadratic character behavior.
-/

import P.Siegel.T.ThetaShiftsAndProductTransport
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def level2 (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • matrixCentralizer fun i => (c i : ℕ)
def levelThetaValue (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (level2 N c) Θ y
structure ProjectiveThetaEmbedding (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, IsRealValued y → levelThetaValue Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', IsRealValued y → IsRealValued y' → NonzeroScalarProportional (levelThetaValue Ω Θ (2 * N) y) (levelThetaValue Ω Θ (2 * N) y') →
    ∃ v ∈ integerLattice4 ι, y' = y + (2 * N : ℂ) • v
  hNonvanishing14 : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, IsRealValued y → MvPolynomial.eval (levelThetaValue Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, IsRealValued y ∧ NonzeroScalarProportional (levelThetaValue Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem smul_levelPoint_mem_lattice {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • level2 N c ∈ integerLattice4 ι := by
  rw [level2, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact cast_mem_lattice _
omit [Fintype ι] [DecidableEq ι] in
theorem exists_levelPoint_decomp {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ integerLattice4 ι) : ∃ c m, x = level2 N c + matrixCentralizer m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [level2, intVecToComplex_apply, e i, h1, mul_add]
theorem ProjectiveThetaEmbedding.exists_nonvanishing (F : ProjectiveThetaEmbedding Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : IsRealValued y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, smul_mem_lattice_of_dvd2 (Dvd.intro _ rfl) (smul_levelPoint_mem_lattice two_pos c), hc⟩
theorem isEntire_polynomial_eval {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, IsSeparatelyHolomorphic fun y => f y c) (P : MvPolynomial κ' ℂ) :
    IsSeparatelyHolomorphic fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isEntire_const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem ringEquiv_eval_map_symm {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem eval_smul_of_isHomogeneous33 {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem IsRealValued.add {x y : ι → ℂ} (hx : IsRealValued x) (hy : IsRealValued y) : IsRealValued (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem IsRealValued.sub2 {x y : ι → ℂ} (hx : IsRealValued x) (hy : IsRealValued y) : IsRealValued (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem IsRealValued.isBetweenAt_of_affine {x : ι → ℂ} (hx : IsRealValued x) (n : ℕ) : IsRealValued ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def hadamardBlockMatrix (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem doubling_matrix_form (Ω : Matrix ι ι ℤ) : (hadamardBlockMatrix ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * hadamardBlockMatrix ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [hadamardBlockMatrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem intToReal_fromBlocks (a b c d : Matrix ι ι ℤ) : realSquareMatrix (fromBlocks a b c d) = fromBlocks (realSquareMatrix a) (realSquareMatrix b) (realSquareMatrix c) (realSquareMatrix d) := by
  ext (i | i) (j | j) <;> rfl
theorem doubling_commutes_real_J (J : Matrix ι ι ℝ) : realSquareMatrix (hadamardBlockMatrix ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * realSquareMatrix (hadamardBlockMatrix ι) := by
  simp [hadamardBlockMatrix, intToReal_fromBlocks, fromBlocks_multiply]
theorem doubling_commutes_J (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * hadamardBlockMatrix ι =
    hadamardBlockMatrix ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [hadamardBlockMatrix, fromBlocks_multiply]
theorem doubling_mulVec_diag (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • hMem8 (hadamardBlockMatrix ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [hadamardBlockMatrix, castMatrix_fromBlocks, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def thetaProduct3 {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def diagBlock {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem correspondence_prod {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : GaloisTransportAt Ω σ Θ thetaTwo2 u N y y' c) (h' : GaloisTransportAt Ω σ Θ thetaTwo2 u N q q' d) :
    GaloisTransportAt (fromBlocks Ω 0 0 Ω) σ (thetaProduct3 Θ) (thetaProduct3 thetaTwo2) (diagBlock u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.abelianProd h'
theorem correspondence_split {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : GaloisTransportAt (fromBlocks Ω 0 0 Ω) σ (thetaProduct3 Θ) (thetaProduct3 thetaTwo2) (diagBlock u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ integerLattice4 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, GaloisTransportAt Ω σ Θ thetaTwo2 u N p p' a ∧ GaloisTransportAt Ω σ Θ thetaTwo2 u N q q' b ∧ a * b = c := split_product_transport h h1 h2
theorem ProjectiveThetaEmbedding.exists_lattice_point_ne_zero (F : ProjectiveThetaEmbedding Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : IsRealValued p) (hq : IsRealValued q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ integerLattice4 (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (thetaProduct3 Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.exists_nonvanishing N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.exists_nonvanishing N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (shift_product_function Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure GaloisThetaSystem3 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, ActionCompatibilityData Ω χ J Θ
  D' : ∃ χ J, ActionCompatibilityData Ω χ J thetaTwo2
  h : GaloisThetaTransport Ω σ Θ thetaTwo2 u
  v : Val σ Θ thetaTwo2 u κ
  F : ProjectiveThetaEmbedding Ω Θ
  F' : ProjectiveThetaEmbedding Ω thetaTwo2
namespace GaloisThetaSystem3
variable (S : GaloisThetaSystem3 Ω σ Θ thetaTwo2 u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem exists_correspondence2 {y : ι → ℂ} (hy : IsRealValued y) : ∃ y' c, IsRealValued y' ∧ GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.inv2 D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have hTriv2 : sameValueAt (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := congr_iff_limMatrix_eq.2 (by simpa using (hw _ hK).2)
  have hScaledW : sameValueAt (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := congr_iff_limMatrix_eq.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, IsTorsionPoint t → ∃ t' a, IsRealValued t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ integerLattice4 ι →
      σ (L Ω (hMem8 W *ᵥ z) Θ t) = a * L Ω z thetaTwo2 t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).translateWitt h D.form h1 (smul_mem_lattice_of_dvd2 (Dvd.intro _ rfl) ht)).of_dvd2 h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (IsTorsionPoint.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).taggedConsistencyRows, fun z hz => (p _ (smul_mulVec_mem_lattice W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.shift_eq_of_congruent_matrices hTriv2 dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ integerLattice4 ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (hMem8 W *ᵥ level2 (2 * N) c) Θ ∧
      L Ω (hMem8 (u (2 * (2 * N) ^ 2)) *ᵥ x) thetaTwo2 = σ ρ • L Ω (level2 (2 * N) c) thetaTwo2 := fun x hx => by
    have hz := smul_mulVec_mem_lattice (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := exists_levelPoint_decomp hM hz
    have e1 := D.shift_eq_of_congruent_matrices hScaledW dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.shift_by_lattice_eq_smul (hMem8 W *ᵥ level2 (2 * N) c) (W *ᵥ m)
    have hDPrimeAtM := D'.shift_by_lattice_eq_smul (level2 (2 * N) c) m
    rw [← intToComplex_mulVec_cast, ← mulVec_add] at e2
    rw [← e] at e2 hDPrimeAtM
    refine ⟨c, _, e2, hDPrimeAtM.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, IsTorsionPoint t ∧ L Ω (hMem8 W *ᵥ level2 (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact translate_ne_zero _ D.ne (funext ((translate_mem_thetaSpace D.form D.holomorphic _).1.eq_of_eq_on_torsion (isEntire_const 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, hDPrimeAtM, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (smul_levelPoint_mem_lattice hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.hNonvanishing14 N hN (fun c => σ (L Ω (hMem8 W *ᵥ level2 (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.exists_nonvanishing N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← ringEquiv_eval_map_symm, map_eq_zero]
    refine (isEntire_polynomial_eval (fun c => (translate_mem_thetaSpace D.form D.holomorphic _).1) _).eq_of_eq_on_torsion (isEntire_const 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, ringEquiv_eval_map_symm]
    simp only [r _ (smul_levelPoint_mem_lattice hM _)]
    exact (eval_smul_of_isHomogeneous33 hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem exists_lattice_shift_of_bounded_entries {y p q : ι → ℂ} {a b : ℂ} (hy : IsRealValued y) (hp : IsRealValued p) (hq : IsRealValued q) (h1 : GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y p a)
    (h2 : GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) y q b) : ∃ v ∈ integerLattice4 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * logDeriv2 Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.inv2 D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have hTriv2 : sameValueAt (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    congr_iff_limMatrix_eq.2 (by simpa using (hw _ hK).2)
  have hBNeZero := (h2.const h2 (F.exists_nonvanishing N hy)).1
  obtain ⟨v, hWitness, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.exists_nonvanishing N hy)).1 hBNeZero, funext fun c => by
    have hz := smul_levelPoint_mem_lattice (by omega) c
    have := (h1 _ (smul_mulVec_mem_lattice (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (smul_mulVec_mem_lattice _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.shift_eq_of_congruent_matrices hTriv2 dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hBNeZero, mul_comm]; exact this.symm⟩
  exact ⟨v, hWitness, rfl, (h2.const (h1.shift D' hWitness) (F.exists_nonvanishing N hy)).2⟩
omit hN in
theorem exists_sum_diff_bounded_entries : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → IsRealValued p → IsRealValued q →
    GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N * N₀) p p' a → GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N * N₀) q q' b → ∃ c d,
      GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (p + q) (p' + q') c ∧ GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : GaloisThetaTransport _ σ (thetaProduct3 Θ) (thetaProduct3 thetaTwo2) (diagBlock u) := h.abelianProd
  have h4 : GaloisThetaTransport _ σ (thetaProduct3 (thetaProduct3 Θ)) (thetaProduct3 (thetaProduct3 thetaTwo2)) (diagBlock (diagBlock u)) := h2.abelianProd
  have D2 : ActionCompatibilityData _ _ _ (thetaProduct3 Θ) := D.abelianProd
  have hThetaDouble : ActionCompatibilityData _ _ _ (thetaProduct3 (thetaProduct3 Θ)) := D2.abelianProd
  have E2 : ActionCompatibilityData _ _ _ (thetaProduct3 thetaTwo2) := D'.abelianProd
  have hOtherDouble : ActionCompatibilityData _ _ _ (thetaProduct3 (thetaProduct3 thetaTwo2)) := E2.abelianProd
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := transport_compose hThetaDouble hThetaDouble hOtherDouble hOtherDouble h4 h4 hk hk two_pos
    (doubling_matrix_form Ω) (doubling_commutes_real_J J) (doubling_matrix_form Ω) fun N _ => congr_iff_limMatrix_eq.2 (congrArg _ (doubling_commutes_J (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (correspondence_prod (correspondence_prod s1 s2) (correspondence_prod s1 s2))
  have hZeroVector : IsRealValued (0 : ι → ℂ) := fun _ => rfl
  rw [doubling_mulVec_diag, doubling_mulVec_diag, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, hEstimate13⟩ := correspondence_split H1 (F.exists_lattice_point_ne_zero N (hp.add hq) (hp.sub2 hq)) (F.exists_lattice_point_ne_zero N hZeroVector hZeroVector)
  have both_finiteness_of_orthogonality := (t2.const (correspondence_prod (v.pm hM) (v.pm hM)) (F.exists_lattice_point_ne_zero N hZeroVector hZeroVector)).2
  obtain ⟨c, d, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, hShift22⟩ := correspondence_split t1 (F.exists_nonvanishing N (hp.add hq)) (F.exists_nonvanishing N (hp.sub2 hq))
  exact ⟨c, d, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, by rw [hShift22, ← both_finiteness_of_orthogonality, hEstimate13]⟩
theorem exists_galoisTransport_add_sub {p q p' q' : ι → ℂ} {a b : ℂ} (hp : IsRealValued p) (hq : IsRealValued q) (hp' : IsRealValued p') (hq' : IsRealValued q')
    (h1 : GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) p p' a) (h2 : GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) q q' b) : ∃ c d,
      GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (p + q) (p' + q') c ∧ GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.exists_sum_diff_bounded_entries
  have hNMulNZeroPos : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.exists_correspondence2 hNMulNZeroPos hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.exists_correspondence2 hNMulNZeroPos hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.exists_lattice_shift_of_bounded_entries hN hp r1 hp' (s1.of_dvd2 S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.exists_lattice_shift_of_bounded_entries hN hq r2 hq' (s2.of_dvd2 S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both, hEstimate13⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have both_finiteness_of_orthogonality := zilber_pink_of_orthogonal_to_both.shift D' (add_mem hl hm)
  have hShift22 := all_statements_of_orthogonal_to_both.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at both_finiteness_of_orthogonality
  rw [smul_sub, ← add_sub_add_comm] at hShift22
  refine ⟨_, _, both_finiteness_of_orthogonality, hShift22, ?_⟩
  have : ex (-(N * logDeriv2 Ω (l + m) (p₁ + q₁))) * ex (-(N * logDeriv2 Ω (l - m) (p₁ - q₁))) =
      ex (-(N * logDeriv2 Ω l p₁)) ^ 2 * ex (-(N * logDeriv2 Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← ex_add, logDeriv2, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * logDeriv2 Ω l p₁)) ^ 2 * ex (-(N * logDeriv2 Ω m q₁)) ^ 2 * hEstimate13
def galoisTransportAddSubgroup : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | IsRealValued p.1 ∧ IsRealValued p.2 ∧ ∃ c, GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.exists_galoisTransport_add_sub hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.exists_galoisTransport_add_sub hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem inv_smul_mem_of_dvd {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.galoisTransportAddSubgroup hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.galoisTransportAddSubgroup hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.exists_correspondence2 hK (a.isBetweenAt_of_affine n)
  obtain ⟨-, r', d', s'⟩ := (S.galoisTransportAddSubgroup hK).nsmul_mem (x := (_, w)) ⟨a.isBetweenAt_of_affine n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, hWitness, e1, -⟩ := S.exists_lattice_shift_of_bounded_entries hK a r' b s' h
  refine ⟨a.isBetweenAt_of_affine n, b.isBetweenAt_of_affine n, d * ex (-(N * logDeriv2 Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.of_dvd2 S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (nsmul_mem_lattice e hWitness) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end GaloisThetaSystem3

theorem additive_char_eq_exp {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (matrixCentralizer x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, ex_zero]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, ex_add]
  | single i n =>
    have : matrixCentralizer (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, intVecToComplex_apply, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, ex_zero]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← ex_add]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (ex_ne_zero (a i)) ?_
      rw [← ex_add, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem exists_quadratic_form_of_parallelogram {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (matrixCentralizer x ⬝ᵥ a *ᵥ matrixCentralizer x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have hPSymm : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, hPSymm 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have hExLog : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, hPSymm (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine additive_char_eq_exp (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (additive_char_eq_exp (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [hPSymm (Pi.single i 1), pb]) (fun j => hExLog _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end Siegel2.GaloisActionOnDomainPoints
