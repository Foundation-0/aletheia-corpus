module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Slopes
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Homogenisation
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.BorderedDeterminant
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
namespace IntegralEquations
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.ThetaSize AbcNumberFields.Extra.Towers.Normal.Homog
open Fintype (card)

section Sizes
variable {τ : Type} {w : ℕ}

def PowSized (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := Sized (w ^ e) (w ^ e) F

private theorem four_mul_pow_le (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem one_le_pow_of_four (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem powSized_mono (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : PowSized w e F) : PowSized w e' F :=
  sized_mono hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem powSized_of_sized {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : Sized d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : PowSized w e F :=
  sized_mono hF hd hb

theorem powSized_add (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : PowSized w e F)
    (hG : PowSized w e G) : PowSized w (e + 1) (F + G) := by
  have h4 := four_mul_pow_le hw e
  have h1 := one_le_pow_of_four hw e
  exact sized_mono (sized_add hF hG) (by omega) (by omega)

theorem powSized_mul (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : PowSized w e F)
    (hG : PowSized w e G) : PowSized w (e + 1) (F * G) := by
  have h4 := four_mul_pow_le hw e
  have h1 := one_le_pow_of_four hw e
  exact sized_mono (sized_mul hF hG) (by omega) (by omega)

theorem powSized_of_many (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : Many (w ^ e) (w ^ e) k F) (hk : k ≤ w) : PowSized w (e + 3) F := by
  have h1 := one_le_pow_of_four hw e
  have e3 : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have hkA := Nat.mul_le_mul_right (w ^ e) hk
  have hwA := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine sized_mono hF ?_ ?_
  · rw [e3]
    exact hkA.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [e3]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem powSized_pow (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : PowSized w e F)
    (hk : k ≤ w) : PowSized w (e + 3) (F ^ k) := by
  have h := many_mul_pow (many_one (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact powSized_of_many hw h hk

theorem powSized_sum {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, PowSized w e (f i)) :
    PowSized w (e + 1) (∑ i ∈ u, f i) := by
  have h := sized_sum_zsmul u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := four_mul_pow_le hw e
  exact sized_mono h (by omega) (by omega)

private theorem factorial_le_two_pow (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem powSized_det {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, PowSized w e (M i j)) :
    PowSized w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), Sized (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := many_prod_pow (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact powSized_of_many hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorial_le_two_pow hw hκ
  have h := sized_sum_zsmul Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ hterm
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := four_mul_pow_le hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact sized_mono h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end Sizes

section Numerators
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

def cofactor (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, Slopes.lift Sum.inl (𝒮.A l')

def denom : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  Slopes.lift Sum.inl (Polynomial.derivative 𝒮.W) * Slopes.lift Sum.inl 𝒮.B * ∏ l, Slopes.lift Sum.inl (𝒮.A l)

def clearedSlope (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  Slopes.logNum 𝒮 Sum.inl Z l * cofactor 𝒮 l

def unitDir (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def minorMat (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => clearedSlope 𝒮 (unitDir j) (I i)

def borderDet (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (Bordered.borderedMatrix₂ (minorMat 𝒮 I) (fun i => clearedSlope 𝒮 Z (I i)) (fun j => clearedSlope 𝒮 (unitDir j) l)
    (clearedSlope 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem evalRoot_eq_hom (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    evalRoot p t θ F = Polynomial.eval₂RingHom (evalAt p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem evalRoot_denom : evalRoot p t θ (denom (ι := ι) 𝒮) = evalRoot (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    evalRoot (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, evalRoot (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [denom, evalRoot_eq_hom, map_mul, map_prod]
  simp only [← evalRoot_eq_hom, Slopes.evalRoot_lift]

theorem evalRoot_clearedSlope (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : evalRoot p t θ (denom (ι := ι) 𝒮) ≠ 0) :
    evalRoot p t θ (clearedSlope 𝒮 Z l) =
      𝒮.logSlope (p ∘ Sum.inl) t θ (fun k => evalAt p t (Z k)) l * evalRoot p t θ (denom (ι := ι) 𝒮) := by
  rw [evalRoot_denom] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, evalRoot (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : evalRoot p t θ (cofactor (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, evalRoot (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [cofactor, evalRoot_eq_hom, map_prod]
    simp only [← evalRoot_eq_hom, Slopes.evalRoot_lift]
  rw [clearedSlope, evalRoot_eq_hom, map_mul, ← evalRoot_eq_hom, ← evalRoot_eq_hom, hc,
    Slopes.eval_logNum 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => evalRoot (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem evalAt_unitDir (j : Fin s) : (fun k => evalAt p t (unitDir (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [unitDir]
  · by_cases h : k = j
    · subst h; simp [unitDir]
    · simp [unitDir, h]

theorem bordered_smul {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    Bordered.borderedMatrix₂ (x • M) (x • a) (x • c) (x * α) = x • Bordered.borderedMatrix₂ M a c α := by
  ext (i | i) (j | j) <;> simp [Bordered.borderedMatrix₂]

theorem evalRoot_minorMat (I : Fin s → σ ⊕ Fin r) (h : evalRoot p t θ (denom (ι := ι) 𝒮) ≠ 0) :
    evalRoot p t θ (minorMat (ι := ι) 𝒮 I).det = evalRoot p t θ (denom (ι := ι) 𝒮) ^ s * 𝒮.minor (p ∘ Sum.inl) t θ I := by
  rw [evalRoot_eq_hom, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (evalAt p t) θ).mapMatrix (minorMat (ι := ι) 𝒮 I) =
      evalRoot p t θ (denom (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.logSlope (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← evalRoot_eq_hom, evalRoot_clearedSlope 𝒮 p t θ _ _ h, evalAt_unitDir]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem evalRoot_borderDet (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : evalRoot p t θ (denom (ι := ι) 𝒮) ≠ 0) :
    evalRoot p t θ (borderDet 𝒮 Z I l) = evalRoot p t θ (denom (ι := ι) 𝒮) ^ (s + 1) *
      (Bordered.borderedMatrix₂ (Matrix.of fun j i => 𝒮.logSlope (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.logSlope (p ∘ Sum.inl) t θ (fun k => evalAt p t (Z k)) (I i))
        (fun j => 𝒮.logSlope (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.logSlope (p ∘ Sum.inl) t θ (fun k => evalAt p t (Z k)) l)).det := by
  rw [borderDet, evalRoot_eq_hom, Bordered.map_det_bordered]
  set x := evalRoot p t θ (denom (ι := ι) 𝒮)
  have e : Bordered.borderedMatrix₂ ((minorMat (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (evalAt p t) θ))
      ((Polynomial.eval₂RingHom (evalAt p t) θ) ∘ fun i => clearedSlope 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (evalAt p t) θ) ∘ fun j => clearedSlope 𝒮 (unitDir j) l)
      ((Polynomial.eval₂RingHom (evalAt p t) θ) (clearedSlope 𝒮 Z l)) =
      Bordered.borderedMatrix₂ (x • Matrix.of fun j i => 𝒮.logSlope (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.logSlope (p ∘ Sum.inl) t θ (fun k => evalAt p t (Z k)) (I i))
        (x • fun j => 𝒮.logSlope (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.logSlope (p ∘ Sum.inl) t θ (fun k => evalAt p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, minorMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← evalRoot_eq_hom,
        evalRoot_clearedSlope 𝒮 p t θ _ _ h, evalAt_unitDir, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← evalRoot_eq_hom,
        evalRoot_clearedSlope 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← evalRoot_eq_hom,
        evalRoot_clearedSlope 𝒮 p t θ _ _ h, evalAt_unitDir, x]
      ring
    · rw [← evalRoot_eq_hom, evalRoot_clearedSlope 𝒮 p t θ _ _ h]
      ring
  rw [e, bordered_smul, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem regular_iff (c : γ → K) (l : σ ⊕ Fin r) (hW : evalRoot c t θ 𝒮.W = 0) :
    𝒮.Regular c t θ ↔ evalRoot c t θ (Polynomial.derivative 𝒮.W) * evalRoot c t θ 𝒮.B *
      ∏ l, evalRoot c t θ (𝒮.A l) ≠ 0 := by
  simp only [Sheet.Regular, Sheet.coord, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end Numerators

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem pow_mul_aeval_eq {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem clear_eq {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

def dirPoly (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def homogCoeff {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (minorMat 𝒮 I').det ^ (m I' : ℕ)) * (minorMat 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def denomD (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ) :=
  denom 𝒮 * (minorMat 𝒮 I).det

def integralEquationNumerator (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ) :=
  borderDet 𝒮 (dirPoly n b) I l ^ n * (minorMat 𝒮 I).det ^ n +
    ∑ k : Fin n, homogCoeff 𝒮 b I l k * borderDet 𝒮 (dirPoly n b) I l ^ (k : ℕ) * denomD 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : WitnessIdx γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem evalRoot_integralEquationNumerator (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (denom (ι := WitnessIdx γ σ s r n) 𝒮) ≠ 0)
    (hmin : 𝒮.minor (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y) (I j) = 0) :
    evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (integralEquationNumerator 𝒮 n b I l) =
      evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (denomD 𝒮 n I) ^ n *
        evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.minor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.minor (algebraMap S S' ∘ c) t ϑ I)
          (eqnOf u b I l k) * 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := evalRoot p t ϑ (denom (ι := WitnessIdx γ σ s r n) 𝒮) with hΔdef
  have hmm : ∀ I', evalRoot p t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.minor (algebraMap S S' ∘ c) t ϑ I' := fun I' => evalRoot_minorMat 𝒮 p t ϑ I' hΔ
  set mI := evalRoot p t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I).det with hmIdef
  have hmI : mI ≠ 0 := by rw [hmIdef, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) hmin
  have hdir : (fun k => evalAt p t (dirPoly (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ dirOf u b) 0 := by
    funext k
    rcases k with k | k <;> simp [dirPoly, evalAt, p, dirOf]
  have hN := evalRoot_borderDet 𝒮 p t ϑ (dirPoly n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) 0) (I j) +
      ∑ j', y j' * 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← Slopes.logSlope_elim]
    exact hy j
  have hbd := Bordered.mul_det_eq_det_borderedMatrix (Matrix.of fun j i =>
    𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hmin
    (fun i => 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) 0) (I i))
    (fun j => 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) 0) l) y hy'
  have hx : evalRoot p t ϑ (borderDet 𝒮 (dirPoly n b) I l) / (Δ * mI) =
      𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y) l := by
    rw [hN, ← hbd, hmIdef, hmm, Slopes.logSlope_elim 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ dirOf u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := hmin
    field_simp
    simp only [Sheet.minor, ← hΔdef]
    ring
  have hD : evalRoot p t ϑ (denomD 𝒮 n I) = Δ * mI := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, evalRoot p t ϑ (homogCoeff 𝒮 b I l k) =
      mI ^ n * aeval (fun I' => 𝒮.minor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.minor (algebraMap S S' ∘ c) t ϑ I)
        (eqnOf u b I l k) := by
    intro k
    have hratio : (fun I' => 𝒮.minor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.minor (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => evalRoot p t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det / mI := by
      funext I'
      rw [hmIdef, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [hratio, show eqnOf u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      pow_mul_aeval_eq (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => evalRoot p t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det) mI hmI]
    simp only [homogCoeff, evalRoot_eq_hom, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [evalAt, p]
  rw [evalRoot_eq_hom, integralEquationNumerator]
  simp only [map_add, map_mul, map_pow, map_sum, ← evalRoot_eq_hom, hH, hD]
  rw [clear_eq _ _ _ (mul_ne_zero hΔ hmI), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem powSized_lift {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized g (g + g) h)
    (hg : g + g ≤ w ^ 2) : PowSized w 2 (Slopes.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  powSized_of_sized (Slopes.sized_lift Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem powSized_cofactor {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, Sized g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : PowSized w 5 (cofactor (ι := ι) 𝒮 l) := by
  have h := many_prod_pow (fun l' => Slopes.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => powSized_lift (sized_mono (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact powSized_of_many hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem powSized_denom {ι : Type} (hw : 4 ≤ w) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B)
    (hA : ∀ l, Sized g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    PowSized w 6 (denom (ι := ι) 𝒮) := by
  have hW' := powSized_lift (ι := ι) (sized_derivative hW) hg
  have hB' := powSized_lift (ι := ι) (sized_mono hB le_rfl (by omega)) hg
  have h := many_prod_pow (fun l => Slopes.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => powSized_lift (sized_mono (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact powSized_mul hw (powSized_mono hw (by norm_num) (powSized_mul hw hW' hB')) (powSized_of_many hw h hι)

theorem powSized_clearedSlope {ι : Type} (hw : 4 ≤ w) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B)
    (hA : ∀ l, Sized g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (hZ : ∀ k, Bounded (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    PowSized w 6 (clearedSlope 𝒮 Z l) := by
  have h := Slopes.sized_logNum 𝒮 Sum.inl_injective hZ (sized_mono hW (by omega) (by omega))
    (sized_mono hB (by omega) (by omega)) l (sized_mono (hA l) (by omega) (by omega))
  have h2 : PowSized w 2 (Slopes.logNum 𝒮 Sum.inl Z l) := powSized_of_sized h (by omega) hg
  exact powSized_mul hw (powSized_mono hw (by norm_num) h2) (powSized_cofactor 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem powSized_bordered {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, PowSized w e (M i j)) (ha : ∀ i, PowSized w e (a i)) (hc : ∀ j, PowSized w e (c j))
    (hα : PowSized w e α) : ∀ i j, PowSized w e (Bordered.borderedMatrix₂ M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem bounded_unitDir {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (unitDir (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact bounded_mono' (BoundedLaws.bounded_zero 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [unitDir] using bounded_mono' (AbcNumberFields.LangStark.HallLangStarkExplicit.Sized.BoundedProdOf.bounded_one) (Nat.zero_le (g + 1))
    · simpa [unitDir, h] using BoundedLaws.bounded_zero (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem bounded_dirPoly {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (dirPoly (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact bounded_mono' (BoundedLaws.bounded_X _) (by omega)
  · exact BoundedLaws.bounded_zero _

theorem powSized_homogCoeff {n : ℕ} (hw : 4 ≤ w)
    (hdet : ∀ I', PowSized w 10 (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : PowSized w 15 (homogCoeff 𝒮 b I l k) := by
  refine powSized_sum hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := many_mul_pow (many_prod_pow (fun I' => (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det) hdet
    (fun I' => (m I' : ℕ)) Finset.univ) (hdet I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : PowSized w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ)) :=
    powSized_of_sized (sized_C (BoundedLaws.bounded_X _)) (Nat.zero_le _) (one_le_pow_of_four hw 13)
  exact powSized_mul hw hC (powSized_of_many hw h hn)

theorem powSized_integralEquationNumerator {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : PowSized w 10 (borderDet 𝒮 (dirPoly (s := s) (r := r) n b) I l))
    (hm : PowSized w 10 (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, PowSized w 15 (homogCoeff 𝒮 b I l k)) (hD : PowSized w 11 (denomD 𝒮 n I)) (hn : n ≤ w) :
    PowSized w 19 (integralEquationNumerator 𝒮 n b I l) := by
  unfold integralEquationNumerator
  have h1 := powSized_mul hw (powSized_pow hw hN hn) (powSized_pow hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      PowSized w 17 (homogCoeff 𝒮 b I l k * borderDet 𝒮 (dirPoly n b) I l ^ (k : ℕ) * denomD 𝒮 n I ^ (n - k)) := by
    intro k _
    exact powSized_mul hw (powSized_mul hw (hH k)
      (powSized_mono hw (by norm_num) (powSized_pow hw hN (k.2.le.trans hn))))
      (powSized_mono hw (by norm_num) (powSized_pow hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact powSized_add hw (powSized_mono hw (by norm_num) h1) (powSized_sum hw (by norm_num) _ _ hcard h2)

end Bounds

end IntegralEquations

open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.ThetaSize IntegralEquations
open Fintype (card)

theorem integralNumerator : IntegralNumerator := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with hwdef
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hsw : s ≤ w := by omega
  have hnw : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold fair at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : Sized g g 𝒮.W := hS.2.1
  have hB : Sized g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, Sized g g (𝒮.A l) := hS.2.2.2.1
  have hΔs := powSized_denom (ι := WitnessIdx γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', PowSized w 6 (clearedSlope 𝒮 (unitDir (ι := WitnessIdx γ σ s r n) j) l') := fun j l' =>
    powSized_clearedSlope 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_unitDir j k) l'
  have hL : ∀ l', PowSized w 6 (clearedSlope 𝒮 (dirPoly (s := s) (r := r) n b) l') := fun l' =>
    powSized_clearedSlope 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_dirPoly (r := r) b k) l'
  have hdet : ∀ I', PowSized w 10 (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I').det := fun I' =>
    powSized_det hw (by norm_num) (by rw [Fintype.card_fin]; exact hsw) _ fun j i => hT j (I' i)
  have hNb : PowSized w 10 (borderDet 𝒮 (dirPoly (s := s) (r := r) n b) I l) :=
    powSized_det hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (powSized_bordered _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : PowSized w 11 (denomD 𝒮 n I) :=
    powSized_mul hw (powSized_mono hw (by norm_num) hΔs) (hdet I)
  have hPs := powSized_integralEquationNumerator 𝒮 hw b I l hNb (hdet I) (powSized_homogCoeff 𝒮 hw hdet hnw hcard b I l) hDs hnw
  refine ⟨denomD 𝒮 n I, integralEquationNumerator 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h11 : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact sized_mono hDs (h11.trans hfin) (h11.trans hfin)
  · exact sized_mono hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have hΔiff : evalRoot (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.Regular (algebraMap S S' ∘ c) t ϑ ↔
      evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (denom (ι := WitnessIdx γ σ s r n) 𝒮) ≠ 0) := fun hW0 => by
    rw [evalRoot_denom, hpc]
    exact regular_iff 𝒮 t ϑ _ l hW0
  have hDv : evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (denomD 𝒮 n I) =
      evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (denom (ι := WitnessIdx γ σ s r n) 𝒮) *
        evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro hLhs hW0 hD
    rw [hDv] at hD
    have hΔ := left_ne_zero_of_mul hD
    have hmI := right_ne_zero_of_mul hD
    rw [evalRoot_minorMat 𝒮 _ t ϑ I hΔ] at hmI
    have hmin : 𝒮.minor (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul hmI
    have hreg := (hΔiff hW0).mpr hΔ
    obtain ⟨y, hy⟩ := Bordered.exists_solution (Matrix.of fun j i =>
      𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hmin
      (fun i => 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) 0) (I i))
    have hv : ∀ j, 𝒮.logSlope (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ dirOf u b) y) (I j) = 0 :=
      fun j => by rw [Slopes.logSlope_elim]; exact hy j
    rw [evalRoot_integralEquationNumerator 𝒮 c u t ϑ b I l hΔ hmin y hv, hLhs hreg y hmin hv, mul_zero]
  · intro hRhs hreg y hmin hv
    have hΔ := (hΔiff hreg.1).mp hreg
    have hm0 : evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (minorMat (ι := WitnessIdx γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [evalRoot_minorMat 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) hmin
    have hP := hRhs hreg.1 (by rw [hDv]; exact mul_ne_zero hΔ hm0)
    rw [evalRoot_integralEquationNumerator 𝒮 c u t ϑ b I l hΔ hmin y hv] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [hDv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end AbcNumberFields.Extra.Towers.Normal.Systems
