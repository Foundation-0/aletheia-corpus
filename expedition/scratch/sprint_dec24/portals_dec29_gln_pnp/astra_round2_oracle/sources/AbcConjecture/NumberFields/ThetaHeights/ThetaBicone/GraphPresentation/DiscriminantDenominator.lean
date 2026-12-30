module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private def companionMatrix {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem companionMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (companionMatrix F N).map φ = companionMatrix (F.map φ) N := by
  ext i j
  simp only [companionMatrix, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem trace_map_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def powerSumDet {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (companionMatrix F N ^ ((i : ℕ) + j)).trace).det

private theorem powerSumDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (powerSumDet F N) = powerSumDet (F.map φ) N := by
  rw [powerSumDet, RingHom.map_det, powerSumDet]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← companionMatrix_map, trace_map_pow]

private theorem vandermonde_mul_companionMatrix {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hv : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * companionMatrix G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, companionMatrix, Matrix.of_apply]
  split_ifs with hj
  · have hev := hv k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at hev
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -hev
  · have hjN : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hjN⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem trace_companionMatrix_pow {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hv : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (companionMatrix G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hpow : V * companionMatrix G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_mul_companionMatrix hG hN v hv,
        ← mul_assoc, ← pow_succ]
  have hC : companionMatrix G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← hpow, ← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem powerSumDet_ne_zero {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : powerSumDet G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have hv : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have hmat : (Matrix.of fun i j : Fin N => (companionMatrix G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      trace_companionMatrix_pow hG hN v hv hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [powerSumDet, hmat, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem evalPair_eq_eval₂ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : evalPair H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [evalPair, Polynomial.eval_map]

private theorem eval_aeval_coord (𝒢 : GraphData ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.coords x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem eq_zero_of_evalPair_roots {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (hdeg : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, evalPair F s y = 0 → evalPair H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have hGm : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have hzero : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hGm.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt hdeg
    have := congrArg (fun p => Polynomial.coeff p j) hzero
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def Represents (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : GraphData ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.disc ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      evalPair H (𝒢.coords x) (eval x 𝒢.sep) = eval (𝒢.coords x) 𝒢.disc ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : GraphData ι d} {ℓ : L}

private theorem Represents.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : Represents P 𝒢 ℓ z v)
    (he : z = z') (hv : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → v x = v' x) :
    Represents P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, hv x hx hD]⟩

private theorem Represents.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : Represents P 𝒢 ℓ z₁ v₁) (h₂ : Represents P 𝒢 ℓ z₂ v₂) :
    Represents P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.disc ^ m₂) + H₂ * Polynomial.C (𝒢.disc ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [evalPair_eq_eval₂, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem Represents.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : Represents P 𝒢 ℓ z₁ v₁) (h₂ : Represents P 𝒢 ℓ z₂ v₂) :
    Represents P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [evalPair_eq_eval₂, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem Represents.neg {z : L} {v : (ι → ℂ) → ℂ} (h : Represents P 𝒢 ℓ z v) :
    Represents P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [evalPair_eq_eval₂, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem Represents.ofCoord (c : MvPolynomial (Fin d) ℂ) :
    Represents P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.coords x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [evalPair_eq_eval₂]⟩

private theorem Represents.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : Represents P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Represents P 𝒢 ℓ (Polynomial.aeval z E) (fun x => evalPair E (𝒢.coords x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (Represents.ofCoord a).congr (by simp) (fun x _ _ => by simp [evalPair_eq_eval₂])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [evalPair_eq_eval₂])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [evalPair_eq_eval₂, pow_succ, mul_assoc])

private theorem Represents.eq_zero {h : MvPolynomial ι ℂ} (hpres : 𝒢.IsPresentation P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (hroot : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : Represents P 𝒢 ℓ z v)
    (hv : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨hmon, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have hdeg : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine eq_zero_of_evalPair_roots hmon hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H hmon hdeg) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have hDx : eval (𝒢.coords x) 𝒢.disc ≠ 0 := hcx ▸ hs
    have hH := p x hx hDx
    rw [hv x hx hDx, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [evalPair_eq_eval₂, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, hroot]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem Represents.apply_eq_zero
    (hF : ∀ x ∈ zeroLocus ℂ P, evalPair 𝒢.eqn (𝒢.coords x) (eval x 𝒢.sep) = 0)
    (hker : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : Represents P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := hker H e.symm
  intro x hx hD
  have q := p x hx hD
  have hFx := hF x hx
  rw [evalPair_eq_eval₂] at hFx
  rw [evalPair_eq_eval₂, Polynomial.eval₂_mul, hFx, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem Represents.eqOn
    (hF : ∀ x ∈ zeroLocus ℂ P, evalPair 𝒢.eqn (𝒢.coords x) (eval x 𝒢.sep) = 0)
    (hker : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : Represents P 𝒢 ℓ z v) (hz' : Represents P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.neg).apply_eq_zero hF hker (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def graphHom (𝒢 : GraphData ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.numer i) * (algebraMap _ L 𝒢.disc)⁻¹

private theorem represents_graphHom (hD : algebraMap _ L 𝒢.disc ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → ∀ i,
      eval (𝒢.coords x) 𝒢.disc * x i = evalPair (𝒢.numer i) (𝒢.coords x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : Represents P 𝒢 ℓ (graphHom 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (Represents.ofCoord (MvPolynomial.C a)).congr (by simp [graphHom])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : Represents P 𝒢 ℓ (graphHom 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.numer i, 1, by simp [graphHom, hD], fun x hx hDx => by
        rw [pow_one]; exact (hnum x hx hDx i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem eval_eval₂_aeval {ι : Type} {d : ℕ} (𝒢 : GraphData ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      evalPair H (𝒢.coords x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.coords x) :=
    RingHom.ext fun c => eval_aeval_coord 𝒢 x c
  rw [evalPair_eq_eval₂, Polynomial.hom_eval₂, hc]

private theorem map_homogenize {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hpow : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjN]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, hpow]
  field_simp

private theorem discriminantDenominator_of_powerBasis {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : GraphData ι d}
    (hP : P.IsPrime) (hpres : 𝒢.IsPresentation P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (hmin : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.coords x) 𝒢.disc ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have hpres' := hpres
  obtain ⟨hmon, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := hpres'
  have hnum' : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → ∀ i,
      eval (𝒢.coords x) 𝒢.disc * x i = evalPair (𝒢.numer i) (𝒢.coords x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp hinjK
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.disc ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have hroot : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← hmin, minpoly.aeval]
  have hker : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← hmin]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ hmon]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).1
      (Polynomial.map_injective _ hinjK (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, Represents P 𝒢 pb.gen (graphHom 𝒢 pb.gen f) (fun x => eval x f) :=
    represents_graphHom hDL hnum'
  have hΦB : graphHom 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have hvan := (rep B).apply_eq_zero hF hker h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.disc ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.disc) = 0
      rw [map_mul, eval_aeval_coord]
      by_cases hD : eval (𝒢.coords x) 𝒢.disc = 0
      · rw [hD, mul_zero]
      · rw [hvan x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.disc hD0 h1
  have hintΦ : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (graphHom 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : graphHom 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [graphHom]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, hEm, hE⟩ := hint i
      refine ⟨E, hEm, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).eq_zero hpres hinj hroot (fun x hx _ => by simpa using hE x hx)
  set z := graphHom 𝒢 pb.gen A / graphHom 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).eq_zero hpres hinj hroot
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases hBx : eval x B = 0
        · rw [map_mul, hBx, mul_zero]
        · rw [map_mul, map_homogenize (MvPolynomial.eval x) q A B hBx]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right hΦB
    rw [map_homogenize (graphHom 𝒢 pb.gen) q A B hΦB] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ hΦB)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (graphHom 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) hintΦ
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, hmon, by rw [← Polynomial.aeval_def]; exact hroot⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, hH₀⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at hH₀
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, hmin, hmon.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (companionMatrix 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, hmin]
    ext i j
    simp only [companionMatrix, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (powerSumDet 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, powerSumDet, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, trace_map_pow]
  have hδ : ∀ s, eval s 𝒢.disc ≠ 0 → eval s (powerSumDet 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [powerSumDet_map]
    exact powerSumDet_ne_zero (hmon.map _) (by rw [hmon.natDegree_map, hdim]) (hsep s hs)
  have hrad : 𝒢.disc ∈ (Ideal.span {powerSumDet 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := hrad
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.disc ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, hH₀, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD hBx => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    Represents P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => evalPair (Polynomial.C E * H₀) (𝒢.coords x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (Represents.ofCoord (P := P) (ℓ := pb.gen) (𝒢.disc ^ k))
  have heq : graphHom 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      graphHom 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.disc ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := Represents.eqOn hF hker r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [eval_eval₂_aeval]
  apply mul_left_cancel₀ hBx
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem discriminantDenominator_holds : DiscriminantDenominator := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have hFk : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk hFk
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis hFk.ne_zero).finite
  refine discriminantDenominator_of_powerBasis hP hpres (AdjoinRoot.powerBasis hFk.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hFk.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end AbcNumberFields.ThetaHeights
