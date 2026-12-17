/- Reading edition
Defines entrywise congruence of integer matrices modulo N, records how integer matrices
preserve lattice points and real vectors, and shows alternating integer quadratic forms
vanish identically.
-/

import P.Siegel.G.GaloisThetaSystemDoubling
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {Θ thetaTwo2 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def intToComplex3 {a b : Type} (X : Matrix a b ℤ) : Matrix a b ℂ := X.map Int.cast
def IsRealMatrix {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ i j, (X i j).im = 0
def MatrixModEq {a b : Type} (N : ℕ) (X Y : Matrix a b ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (X - Y) i j
theorem smul_mulVec_mem_lattice2 {a b : Type} [Fintype b] (X : Matrix a b ℤ) {c : ℂ} {v : b → ℂ} (h : c • v ∈ integerLattice4 b) : c • intToComplex3 X *ᵥ v ∈ integerLattice4 a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨X *ᵥ m, by rw [← mulVec_smul, ← hm]; ext i; simp [intToComplex3, mulVec, dotProduct, intVecToComplex_apply]⟩
theorem IsRealMatrix.mul_vec_eq_of_cm_fixed_torsion {a b : Type} [Fintype b] {X : Matrix a b ℂ} (h : IsRealMatrix X) {v : b → ℂ} (hWitness : IsRealValued v) : IsRealValued (X *ᵥ v) :=
  fun i => by simp [mulVec, dotProduct, h i, hWitness _]
theorem isReal_castMatrix {a b : Type} (X : Matrix a b ℤ) : IsRealMatrix (intToComplex3 X) := fun _ _ => by simp [intToComplex3]
theorem IsRealMatrix.sub2 {a b : Type} {X Y : Matrix a b ℂ} (h : IsRealMatrix X) (h' : IsRealMatrix Y) : IsRealMatrix (X - Y) := fun i j => by simp [h i j, h' i j]
def AffineTransportCondition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) (v v' : Matrix ι ρ ℂ)
    (s s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ) : Prop :=
  ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ integerLattice4 ρ → GaloisTransportAt Ω σ Θ thetaTwo2 u N (v *ᵥ m) ((v' - intToComplex3 (B K)) *ᵥ m)
    (κ * ex ((m ⬝ᵥ (s' - intToComplex3 (C K)) *ᵥ m + logDeriv2 Ω (intToComplex3 (B K) *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
theorem symm_entries_divisible_of_exp_trivial {S : Matrix ρ ρ ℂ} {K : ℕ} (hK : 0 < K) (h : ∀ m, (K : ℂ) • m ∈ integerLattice4 ρ → ex (m ⬝ᵥ S *ᵥ m / 2) = 1)
    (i j : ρ) : ∃ z : ℤ, S i j + S j i = 2 * K * z := by
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ∀ n : ρ → ℤ, ∃ z : ℤ, matrixCentralizer n ⬝ᵥ S *ᵥ matrixCentralizer n = 2 * K ^ 2 * z := fun n => by
    obtain ⟨z, hz⟩ := exists_int_of_ex_eq_one (h ((K : ℂ)⁻¹ • matrixCentralizer n) (by rw [smul_inv_smul₀ h0]; exact cast_mem_lattice n))
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hz
    exact ⟨z, by field_simp at hz; linear_combination hz⟩
  have h2 : ∀ i : ρ, matrixCentralizer (Pi.single i 1 : ρ → ℤ) = Pi.single i 1 := fun i => by ext; simp [intVecToComplex_apply, Pi.single_apply]
  obtain ⟨a, ha⟩ := h1 (Pi.single i 1)
  obtain ⟨b, hb⟩ := h1 (Pi.single j 1)
  obtain ⟨c, hc⟩ := h1 (Pi.single i 1 + Pi.single j 1)
  simp only [map_add, h2, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul,
    col_apply] at ha hb hc
  exact ⟨K * (c - a - b), by push_cast; linear_combination hc - ha - hb⟩
theorem quadForm_alternating_eq_zero (F : CoordDual Ω) (X : Matrix ι ρ ℤ) (m : ρ → ℂ) : m ⬝ᵥ intToComplex3 (Xᵀ * Ω * X) *ᵥ m = 0 := by
  have : intToComplex3 (Xᵀ * Ω * X) = (intToComplex3 X)ᵀ * hMem8 Ω * intToComplex3 X := by ext; simp [intToComplex3, mul_apply, intToComplex_apply]
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]; exact F.self _

theorem GaloisThetaSystem3.lift (S : GaloisThetaSystem3 Ω σ Θ thetaTwo2 u κ) {v : Matrix ι ρ ℂ} (hWitness : IsRealMatrix v) (s : Matrix ρ ρ ℂ) {L₀ : ℕ} (hL : 0 < L₀) :
    ∃ (v' : Matrix ι ρ ℂ) (s' : Matrix ρ ρ ℂ) (B : ℕ → Matrix ι ρ ℤ) (C : ℕ → Matrix ρ ρ ℤ), IsRealMatrix v' ∧ s'.IsSymm ∧
      B L₀ = 0 ∧ C L₀ = 0 ∧ (∀ N N', 0 < N' → N ∣ N' → MatrixModEq N (B N) (B N') ∧ MatrixModEq N (C N) (C N')) ∧
      (∀ N, 0 < N → C N - (C N)ᵀ = -((B N)ᵀ * Ω * B N)) ∧ AffineTransportCondition Ω σ Θ thetaTwo2 u κ v v' s s' B C := by
  obtain ⟨χ', J', D'⟩ := S.D'
  have : ∀ K j, ∃ w, IsRealValued w ∧ ∀ hK : 0 < K, (v.col j, w) ∈ S.galoisTransportAddSubgroup hK := fun K j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact ⟨0, fun _ => rfl, by simp⟩
    obtain ⟨w, c, a, b⟩ := S.exists_correspondence2 hK (y := v.col j) fun i => hWitness i j
    exact ⟨w, a, fun _ => ⟨fun i => hWitness i j, a, c, b⟩⟩
  choose w wr hw using this
  let W : ℕ → Matrix ι ρ ℂ := fun K => (Matrix.of (w K))ᵀ
  have hWSymm : ∀ K, IsRealMatrix (W K) := fun K i j => wr K j i
  have hWDiv : ∀ K K', 0 < K' → K ∣ K' → ∃ Δ, W K = W K' + (2 * K : ℂ) • intToComplex3 Δ := fun K K' h hd => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    have : ∀ j, ∃ m, w K j = w K' j + (2 * K : ℂ) • matrixCentralizer m := fun j => by
      obtain ⟨a, b, c, p⟩ := hw K j hK
      obtain ⟨-, b', c', p'⟩ := hw K' j h
      obtain ⟨_, ⟨m, rfl⟩, e, -⟩ := S.exists_lattice_shift_of_bounded_entries hK a b' b (p'.of_dvd2 S.h D' (by omega) (Nat.mul_dvd_mul_left 2 hd)) p
      exact ⟨m, e⟩
    choose m hm using this
    exact ⟨(Matrix.of m)ᵀ, by ext i j; exact congrFun (hm j) i⟩
  have hWReduce : ∀ K, ∃ X, 0 < K → W K = W L₀ - intToComplex3 ((2 : ℤ) • X) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := hWDiv K (K * L₀) (by positivity) (Dvd.intro _ rfl)
    obtain ⟨b, hb⟩ := hWDiv L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl)
    exact ⟨(L₀ : ℤ) • b - (K : ℤ) • a, fun _ => by rw [ha, hb]; ext; simp [intToComplex3, -zsmul_eq_mul]; ring⟩
  choose X hX using hWReduce
  let Q : ℕ → ℕ → (ρ → ℂ) → ℂ → Prop := fun N K m e => GaloisTransportAt Ω σ Θ thetaTwo2 u (2 * N) (v *ᵥ m) (W K *ᵥ m)
    (κ * e * ex (-logDeriv2 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)))
  have s0 : ∀ a, σ (ex a) ≠ 0 := fun a => (map_ne_zero σ).2 (ex_ne_zero a)
  have hSv := S.v.1
  have hExistsQ : ∀ N K : ℕ, 0 < N → 0 < K → N * N ∣ K → ∀ m, (N : ℂ) • m ∈ integerLattice4 ρ → ∃ e, Q N K m e := by
    rintro N K hN hK hd m ⟨n, hn⟩
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : (v *ᵥ matrixCentralizer n, W K *ᵥ matrixCentralizer n) ∈ S.galoisTransportAddSubgroup hK := by
      convert (S.galoisTransportAddSubgroup hK).sum_mem fun j (_ : j ∈ Finset.univ) => (S.galoisTransportAddSubgroup hK).zsmul_mem (hw K j hK) (n j) using 1
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, mulVec, dotProduct, intVecToComplex_apply, W, mul_comm]
    obtain ⟨-, -, c, p⟩ := S.inv_smul_mem_of_dvd hN hK hd h1
    simp only [hn, mulVec_smul, inv_smul_smul₀ h0] at p
    refine ⟨c * σ (ex (m ⬝ᵥ s *ᵥ m / 2)) / κ / ex (-logDeriv2 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2), ?_⟩
    convert p using 1
    have := s0 (m ⬝ᵥ s *ᵥ m / 2)
    have := ex_ne_zero (-(logDeriv2 Ω (W K *ᵥ m) (W L₀ *ᵥ m) / 2))
    field_simp
  have hQUnique : ∀ {N K m e e'}, IsRealValued m → Q N K m e → Q N K m e' → e ≠ 0 ∧ e = e' := fun {N K m e e'} hm p p' => by
    obtain ⟨a, b⟩ := p.const p' (S.F.exists_nonvanishing N (hWitness.mul_vec_eq_of_cm_fixed_torsion hm))
    exact ⟨fun h => a (by simp [h]), mul_left_cancel₀ hSv (mul_right_cancel₀ (ex_ne_zero _) ((div_left_inj' (s0 _)).1 b))⟩
  have hQMono : ∀ {N K N₁ K₁ : ℕ} {m e}, 0 < N₁ → 0 < K₁ → N ∣ N₁ → K ∣ K₁ → N * N ∣ K → (N : ℂ) • m ∈ integerLattice4 ρ → Q N₁ K₁ m e →
      Q N K m e := by
    rintro N _ N₁ K₁ m e h1 h2 d1 d2 ⟨t, rfl⟩ hm p
    obtain ⟨Δ, hΔ⟩ := hWDiv _ _ h2 d2
    have hl := nsmul_mem_lattice t (smul_mulVec_mem_lattice2 Δ hm)
    obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hl (smul_mulVec_mem_lattice2 ((2 : ℤ) • X K₁) hm)
    have e1 : W (N * N * t) *ᵥ m = W K₁ *ᵥ m + (2 * N : ℂ) • (t : ℂ) • (N : ℂ) • intToComplex3 Δ *ᵥ m := by
      rw [hΔ, add_mulVec, smul_mulVec, smul_smul, smul_smul]; congr 2; push_cast; ring
    have e2 : W L₀ *ᵥ m = W K₁ *ᵥ m + intToComplex3 ((2 : ℤ) • X K₁) *ᵥ m := by rw [hX K₁ h2, ← add_mulVec, sub_add_cancel]
    have := (p.of_dvd2 S.h D' (by omega) (Nat.mul_dvd_mul_left 2 d1)).shift D' hl
    rw [div_mul_eq_mul_div, mul_assoc (κ * e), ← ex_add, ex_add_int2 n (b := -logDeriv2 Ω (W (N * N * t) *ᵥ m) (W L₀ *ᵥ m) / 2) (by
      rw [e1, form_add_left, form_smul_left _ _ _ (2 * N), ← hn, form_smul_right, e2, form_add_right, form_add_right]; ring), ← e1] at this
    exact this
  have hQCompat : ∀ {N K N' K' : ℕ} {m e}, 0 < N → 0 < K → 0 < N' → 0 < K' → N * N ∣ K → N' * N' ∣ K' → (N : ℂ) • m ∈ integerLattice4 ρ →
      (N' : ℂ) • m ∈ integerLattice4 ρ → Q N K m e → Q N' K' m e := fun {N K N' K' m e} a b c d f f' g g' p => by
    obtain ⟨e', p'⟩ := hExistsQ (N * N') (K * K') (by positivity) (by positivity)
      (by rw [mul_mul_mul_comm]; exact Nat.mul_dvd_mul f f') m (smul_mem_lattice_of_dvd2 (Dvd.intro _ rfl) g)
    rw [(hQUnique (IsTorsionPoint.taggedConsistencyRows ⟨N, a, g⟩) p (hQMono (by positivity) (by positivity) (Dvd.intro _ rfl) (Dvd.intro _ rfl) f g p')).2]
    exact hQMono (by positivity) (by positivity) (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl) f' g' p'
  have hSymmFamily : ∀ N : ℕ, ∃ A : Matrix ρ ρ ℂ, A.IsSymm ∧ (0 < N → ∀ N' K' : ℕ, 0 < N' → 0 < K' → N' * N' ∣ K' → ∀ m,
      (N : ℂ) • m ∈ integerLattice4 ρ → (N' : ℂ) • m ∈ integerLattice4 ρ → Q N' K' m (ex (m ⬝ᵥ A *ᵥ m / 2))) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, isSymm_zero, by simp⟩
    have h4 : 0 < 4 * N := by omega
    have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : ∀ n : ρ → ℤ, ((4 * N : ℕ) : ℂ) • ((4 * N : ℕ) : ℂ)⁻¹ • matrixCentralizer n ∈ integerLattice4 ρ := fun n => by
      rw [smul_inv_smul₀ (by exact_mod_cast h4.ne')]; exact cast_mem_lattice n
    have hr := fun n => IsTorsionPoint.taggedConsistencyRows ⟨_, h4, hz n⟩
    choose f hf using fun n => hExistsQ _ _ h4 (by positivity) dvd_rfl _ (hz n)
    obtain ⟨a, as, ha⟩ := exists_quadratic_form_of_parallelogram (f := f) (fun n => (hQUnique (hr n) (hf n) (hf n)).1)
      (hQUnique (hr 0) (hf 0) (by simpa [Q, form_zero_left, ex_zero] using S.v.pm (Ω := Ω) (N := 2 * (4 * N)) (by omega))).2
      fun x y => by
        obtain ⟨c, d, p1, p2, e⟩ := S.exists_galoisTransport_add_sub h4 (hWitness.mul_vec_eq_of_cm_fixed_torsion (hr x)) (hWitness.mul_vec_eq_of_cm_fixed_torsion (hr y)) ((hWSymm _).mul_vec_eq_of_cm_fixed_torsion (hr x)) ((hWSymm _).mul_vec_eq_of_cm_fixed_torsion (hr y))
          (hf x) (hf y)
        have hfAdd := hf (x + y)
        have hfSub := hf (x - y)
        have r1 := hWitness.mul_vec_eq_of_cm_fixed_torsion (hr (x + y))
        have r2 := hWitness.mul_vec_eq_of_cm_fixed_torsion (hr (x - y))
        simp only [Q, map_add, map_sub, smul_add, smul_sub] at hfAdd hfSub r1 r2
        rw [← mulVec_add, ← mulVec_add] at p1
        rw [← mulVec_sub, ← mulVec_sub] at p2
        rw [(p1.const hfAdd (S.F.exists_nonvanishing _ r1)).2, (p2.const hfSub (S.F.exists_nonvanishing _ r2)).2] at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • matrixCentralizer x = p at e
        generalize ((4 * N : ℕ) : ℂ)⁻¹ • matrixCentralizer y = q at e
        generalize W (4 * N * (4 * N)) = Y at e
        have e1 : σ (ex ((p + q) ⬝ᵥ s *ᵥ (p + q) / 2)) * σ (ex ((p - q) ⬝ᵥ s *ᵥ (p - q) / 2)) =
            σ (ex (p ⬝ᵥ s *ᵥ p / 2)) ^ 2 * σ (ex (q ⬝ᵥ s *ᵥ q / 2)) ^ 2 := by
          simp only [sq, ← map_mul, ← ex_add, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 2; ring
        have e2 : ex (-logDeriv2 Ω (Y *ᵥ (p + q)) (W L₀ *ᵥ (p + q)) / 2) * ex (-logDeriv2 Ω (Y *ᵥ (p - q)) (W L₀ *ᵥ (p - q)) / 2) =
            ex (-logDeriv2 Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2) ^ 2 * ex (-logDeriv2 Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2) ^ 2 := by
          simp only [sq, ← ex_add, logDeriv2, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
            dotProduct_sub]
          congr 1; ring
        rw [div_mul_div_comm, e1, mul_mul_mul_comm, e2] at e
        have := s0 (p ⬝ᵥ s *ᵥ p / 2)
        have := s0 (q ⬝ᵥ s *ᵥ q / 2)
        have := ex_ne_zero (-(logDeriv2 Ω (Y *ᵥ p) (W L₀ *ᵥ p) / 2))
        have := ex_ne_zero (-(logDeriv2 Ω (Y *ᵥ q) (W L₀ *ᵥ q) / 2))
        field_simp at e
        linear_combination e
    refine ⟨(2 * N ^ 2 : ℂ) • a, as.smul _, fun _ N' K' c d f' m ⟨n, hn⟩ g' => ?_⟩
    have e : ((4 * N : ℕ) : ℂ)⁻¹ • matrixCentralizer ((4 : ℤ) • n) = m := by
      rw [intVecToComplex_zsmul, hn, smul_smul, smul_smul]; convert one_smul ℂ m; push_cast; field_simp
    have p := hf ((4 : ℤ) • n)
    rw [e, ha, hn] at p
    convert hQCompat h4 (by positivity) c d dvd_rfl f' (e ▸ hz _) g' p using 2
    simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  choose A As hA using hSymmFamily
  have A1 : ∀ K K', 0 < K' → K ∣ K' → ∀ i j, ∃ z : ℤ, A K i j - A K' i j = K * z := fun K K' h hd i j => by
    have hK := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨z, hz⟩ := symm_entries_divisible_of_exp_trivial (S := A K - A K') hK (fun m hm => by
      have := (hQUnique (IsTorsionPoint.taggedConsistencyRows ⟨K, hK, hm⟩) (hA K hK K _ hK (by positivity) dvd_rfl m hm hm)
        (hA K' h K _ hK (by positivity) dvd_rfl m (smul_mem_lattice_of_dvd2 hd hm) hm)).2
      refine mul_right_cancel₀ (ex_ne_zero (m ⬝ᵥ A K' *ᵥ m / 2)) ?_
      rw [← ex_add, one_mul, ← this, sub_mulVec, dotProduct_sub]; congr 1; ring) i j
    simp only [Matrix.sub_apply, (As K).apply i j, (As K').apply i j] at hz
    exact ⟨z, by linear_combination hz / 2⟩
  have A2 : ∀ K i j, ∃ z : ℤ, 0 < K → A L₀ i j - A K i j = z := fun K i j => by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    obtain ⟨a, ha⟩ := A1 K (K * L₀) (by positivity) (Dvd.intro _ rfl) i j
    obtain ⟨b, hb⟩ := A1 L₀ (K * L₀) (by positivity) (Dvd.intro_left _ rfl) i j
    exact ⟨L₀ * b - K * a, fun _ => by push_cast; linear_combination hb - ha⟩
  choose T hT using A2
  have hXZero : X L₀ = 0 := by
    ext i j; simpa [intToComplex3, -zsmul_eq_mul] using congrFun (congrFun (sub_eq_self.1 (hX L₀ hL).symm) i) j
  refine ⟨W L₀, A L₀, fun K => (2 : ℤ) • X K, fun K => Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K), hWSymm _, As _,
    by simp [hXZero], ?_, fun N N' h hd => ?_, fun N hN => ?_, fun N K hK hd m hm => ?_⟩
  · ext i j; have := hT L₀ i j hL; simpa [hXZero] using this.symm
  · have hN := Nat.pos_of_dvd_of_pos hd h
    obtain ⟨Δ, e⟩ := hWDiv N N' h hd
    have e1 : X N' = X N + (N : ℤ) • Δ := by
      ext i j
      have := congrFun (congrFun e i) j
      rw [hX N hN, hX N' h] at this
      simp only [intToComplex3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
      refine Int.cast_injective (α := ℂ) ?_
      push_cast at this ⊢; linear_combination this / 2
    refine ⟨fun i j => ⟨-2 * Δ i j, by simp [e1, -zsmul_eq_mul]; ring⟩, fun i j => ?_⟩
    obtain ⟨z, hz⟩ := A1 N N' h hd i j
    have e2 : T N i j - T N' i j = N * -z := Int.cast_injective (α := ℂ) (by
      push_cast; linear_combination hT N' i j h - hT N i j hN - hz)
    refine ⟨-z + 2 * (Δᵀ * Ω * X N + (X N)ᵀ * Ω * Δ + (N : ℤ) • (Δᵀ * Ω * Δ)) i j, ?_⟩
    simp only [e1, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
    linear_combination e2
  · have e1 : (Matrix.of (T N))ᵀ = Matrix.of (T N) := by
      ext i j
      exact Int.cast_injective (α := ℂ) ((hT N j i hN).symm.trans (by rw [(As _).apply i j, (As N).apply i j]; exact hT N i j hN))
    simp only [transpose_sub, e1, transpose_smul, transpose_mul, transpose_transpose, D'.form.fiberPerm, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    module
  · have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    have d : N * N ∣ K := Dvd.dvd.trans ⟨2, by ring⟩ hd
    have p := (hA K hK N K hN hK d m (smul_mem_lattice_of_dvd2 ((Dvd.intro _ rfl).trans d) hm) hm).of_dvd2 S.h D' (by omega)
      (Dvd.intro_left 2 rfl)
    have e : A L₀ - intToComplex3 (Matrix.of (T K) - (2 : ℤ) • ((X K)ᵀ * Ω * X K)) = A K + (2 : ℂ) • intToComplex3 ((X K)ᵀ * Ω * X K) := by
      ext i j
      simp only [intToComplex3, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, of_apply]
      push_cast; linear_combination hT K i j hK
    rw [mul_assoc, ← ex_add, hX K hK] at p
    convert p using 4
    rw [e, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, quadForm_alternating_eq_zero D'.form, sub_mulVec, logDeriv2, logDeriv2, sub_dotProduct,
      ← logDeriv2, ← logDeriv2, D'.form.self]
    simp only [smul_zero]; ring

end Siegel2.GaloisActionOnDomainPoints
