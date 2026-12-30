import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations
open AbcFoundations.JetTheory (Kb)

section Dehomogenize
variable {R : Type} [CommRing R]

def dehomogenize : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem weight_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem add_eq_of_mem_support {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n := by
  rw [← weight_fin_two]
  exact hP (MvPolynomial.mem_support_iff.1 hm)

theorem coeff_dehomogenize (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  rw [dehomogenize, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

theorem coeff_dehomogenize_of_isHomogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) : (dehomogenize P).coeff (m 1) = P.coeff m := by
  rw [coeff_dehomogenize]
  have key : ∀ b ∈ P.support, m 1 = b 1 → b = m := by
    intro b hb hbm
    have := add_eq_of_mem_support hP hb
    ext i
    fin_cases i <;> simp <;> omega
  by_cases hmem : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b hb hbm => if_neg fun h => hbm (key b hb h))
      (fun h => absurd hmem h), if_pos rfl]
  · have h0 : P.coeff m = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.2 h)
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · rw [key b hb h] at hb
      exact absurd hb hmem
    · rfl

theorem exists_coeff_dehomogenize {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (k : ℕ) :
    ∃ m, (dehomogenize P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have := coeff_dehomogenize_of_isHomogeneous hP (Finsupp.single 0 (n - k) + Finsupp.single 1 k)
      (by simp; omega)
    simpa using this
  · rw [coeff_dehomogenize]
    have h1 : P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) = 0 := by
      by_contra h
      have := add_eq_of_mem_support hP (MvPolynomial.mem_support_iff.2 h)
      simp at this
      omega
    rw [h1]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
    have := add_eq_of_mem_support hP hb
    omega

theorem eq_of_dehomogenize_eq {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : dehomogenize P = dehomogenize Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_dehomogenize_of_isHomogeneous hP m hm, ← coeff_dehomogenize_of_isHomogeneous hQ m hm, h]
  · have h1 : P.coeff m = 0 := by
      by_contra h'
      exact hm (add_eq_of_mem_support hP (MvPolynomial.mem_support_iff.2 h'))
    have h2 : Q.coeff m = 0 := by
      by_contra h'
      exact hm (add_eq_of_mem_support hQ (MvPolynomial.mem_support_iff.2 h'))
    rw [h1, h2]

theorem eval_zero_one_eq_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (dehomogenize P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_dehomogenize]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := add_eq_of_mem_support hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, if_pos (by omega)]
  · rw [zero_pow h0, mul_zero, if_neg (by omega)]

theorem natDegree_dehomogenize_le (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_dehomogenize]
  refine Finset.sum_eq_zero fun m hm => if_neg fun h => ?_
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
  omega

theorem map_dehomogenize {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).map f = dehomogenize (MvPolynomial.map f P) := by
  have h : (Polynomial.mapRingHom f).comp dehomogenize = dehomogenize.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun h P

end Dehomogenize

section Homogenize
variable {K : Type} [Field K]

theorem totalDegree_le_natDegree_of_dvd {Δ h : BinaryFormRing K} {n : ℕ} (hΔ : Δ.IsHomogeneous n)
    (h01 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) : h.totalDegree ≤ (dehomogenize h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  have hne : h * q ≠ 0 := fun h0 => h01 (by rw [h0, map_zero])
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hne
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hne
  have hc : (dehomogenize (h * q)).coeff n ≠ 0 := by rwa [← eval_zero_one_eq_coeff hΔ]
  have hdeg : (dehomogenize (h * q)).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_dehomogenize_le _).trans hΔ.totalDegree_le) hc
  have htot : (h * q).totalDegree = n := hΔ.totalDegree hne
  rw [MvPolynomial.totalDegree_mul_of_isDomain hh0 hq0] at htot
  have hne' : dehomogenize (h * q) ≠ 0 := fun h0 => hc (by rw [h0, Polynomial.coeff_zero])
  rw [map_mul] at hdeg hne'
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hdeg
  have := natDegree_dehomogenize_le h
  have := natDegree_dehomogenize_le q
  omega

def homogenize (k : ℕ) (g : K[X]) : BinaryFormRing K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) * MvPolynomial.X 1 ^ i

theorem isHomogeneous_homogenize (k : ℕ) (g : K[X]) : (homogenize k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (k - i))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)
  convert this using 1
  omega

theorem dehomogenize_homogenize {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    dehomogenize (homogenize k g) = g := by
  rw [homogenize, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dehomogenize, Polynomial.C_mul_X_pow_eq_monomial]

theorem homogenize_dvd {P : BinaryFormRing K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ dehomogenize P) :
    homogenize g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : dehomogenize P = 0
  · have : P = 0 := eq_of_dehomogenize_eq hP (MvPolynomial.isHomogeneous_zero _ _ n) (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have hdeg : g.natDegree + r.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hg0 hr0, ← hr]
    exact (natDegree_dehomogenize_le P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenize r.natDegree r, ?_⟩
  refine eq_of_dehomogenize_eq hP ?_ ?_
  · have := (isHomogeneous_homogenize g.natDegree g).mul
      ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - g.natDegree - r.natDegree)).mul
        (isHomogeneous_homogenize r.natDegree r))
    convert this using 1
    omega
  · rw [map_mul, map_mul, map_pow, dehomogenize_homogenize le_rfl, dehomogenize_homogenize le_rfl, hr]
    simp [dehomogenize]

theorem natDegree_gcd_lt [DecidableEq K] {Δ Φ : BinaryFormRing K} {D e c μ : ℕ} (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : BinaryFormRing K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ) (hne : dehomogenize Δ ≠ 0) :
    (gcd (dehomogenize Φ) (dehomogenize Δ)).natDegree + c < μ := by
  set g := gcd (dehomogenize Φ) (dehomogenize Δ) with hgdef
  have hg0 : g ≠ 0 := fun h => hne (by rw [hgdef, gcd_eq_zero_iff] at h; exact h.2)
  have hne' : homogenize g.natDegree g ≠ 0 := by
    intro h
    apply hg0
    rw [← dehomogenize_homogenize (le_refl g.natDegree), h, map_zero]
  have := hR _ (homogenize_dvd hΔ (gcd_dvd_right _ _)) (homogenize_dvd hΦ (gcd_dvd_left _ _))
  rwa [(isHomogeneous_homogenize g.natDegree g).totalDegree hne'] at this

end Homogenize

section Sylvester
variable {R : Type} [CommRing R]

def polyOfVec {n : ℕ} (v : Fin n → R) : R[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeff_polyOfVec {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polyOfVec v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  rw [polyOfVec, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun (e : (b : ℕ) = i) => h (e ▸ b.2)

theorem polyOfVec_coeff {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polyOfVec (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_polyOfVec]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_mul_eq_zero_of_le {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : q.natDegree ≤ b)
    (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def sylvesterColumn (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def sylvesterMatrix (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (sylvesterColumn e D δ φ j).coeff i

theorem sylvesterMatrix_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvesterMatrix e D δ φ).map f = sylvesterMatrix e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | right j =>
    simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem sum_smul_sylvesterColumn (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • sylvesterColumn e D δ φ j = polyOfVec (fun j : Fin e => c (Fin.castAdd D j)) * δ +
      polyOfVec (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  rw [Fin.sum_univ_add]
  simp only [sylvesterColumn, Fin.addCases_left, Fin.addCases_right, polyOfVec, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] <;> ring

theorem sylvesterMatrix_mulVec (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvesterMatrix e D δ φ).mulVec c i = (∑ j, c j • sylvesterColumn e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvesterMatrix, Polynomial.finsetSum_coeff, mul_comm]

theorem coeff_sylvesterColumn_eq_zero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e)
    (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) : (sylvesterColumn e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases with
  | left j =>
    have := j.2
    rw [sylvesterColumn, Fin.addCases_left, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  | right j =>
    have := j.2
    rw [sylvesterColumn, Fin.addCases_right, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

end Sylvester

section SylvesterRank
variable {K : Type} [Field K]

theorem natDegree_add_rank_le {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (hδ0 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hδ0
  have hδ'0 : δ' ≠ 0 := right_ne_zero_of_mul hδ0
  set k := h.natDegree with hk
  have hdδ : k + δ'.natDegree ≤ D := by rw [← Polynomial.natDegree_mul hh0 hδ'0]; exact hδ
  have hw : ∀ w : degreeLT K k, ∀ i, k ≤ i → (w : K[X]).coeff i = 0 := fun w i hi =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 w.2) (by exact_mod_cast hi))
  have hu : ∀ w : degreeLT K k, ∀ i, e ≤ i → ((w : K[X]) * φ').coeff i = 0 := by
    intro w i hi
    by_cases h0 : φ' = 0
    · rw [h0, mul_zero, Polynomial.coeff_zero]
    · have : k + φ'.natDegree ≤ e := by rw [← Polynomial.natDegree_mul hh0 h0]; exact hφ
      exact coeff_mul_eq_zero_of_le (hw w) le_rfl i (by omega)
  have hv : ∀ w : degreeLT K k, ∀ i, D ≤ i → ((w : K[X]) * -δ').coeff i = 0 := by
    intro w i hi
    rw [mul_neg, Polynomial.coeff_neg, coeff_mul_eq_zero_of_le (hw w) le_rfl i (by omega), neg_zero]
  let Ψ : degreeLT K k →ₗ[K] (Fin (e + D) → K) :=
    { toFun := fun w => Fin.addCases (fun j : Fin e => ((w : K[X]) * φ').coeff j)
        (fun j : Fin D => ((w : K[X]) * -δ').coeff j)
      map_add' := by
        intro w w'
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_add, add_mul, Polynomial.coeff_add,
          Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro a w
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_smul, smul_mul_assoc, Polynomial.coeff_smul,
          Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }
  have hΨker : ∀ w, Ψ w ∈ LinearMap.ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [sylvesterMatrix_mulVec, sum_smul_sylvesterColumn]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
    rw [polyOfVec_coeff (hu w), polyOfVec_coeff (hv w)]
    have : (w : K[X]) * φ' * (h * δ') + (w : K[X]) * -δ' * (h * φ') = 0 := by ring
    rw [this, Polynomial.coeff_zero, Pi.zero_apply]
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    have hz : (w : K[X]) * -δ' = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < D
      · have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply] at this
        exact this
      · exact hv w i (not_lt.1 hi)
    have : (w : K[X]) = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · exact h'
      · exact absurd (neg_eq_zero.1 h') hδ'0
    exact Subtype.ext this
  have hle : Module.finrank K (degreeLT K k) ≤
      Module.finrank K (LinearMap.ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict _ hΨker)
      (fun a b hab => hΨinj (congrArg Subtype.val hab))
  rw [(Polynomial.degreeLTEquiv K k).finrank_eq, Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

theorem le_natDegree_gcd_add_rank [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D) (hδ0 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) : e + D ≤ (gcd φ δ).natDegree + (sylvesterMatrix e D δ φ).rank := by
  set g := gcd φ δ with hg
  have hg0 : g ≠ 0 := fun h => hδ0 (((gcd_eq_zero_iff _ _).1 h).2)
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hδ0
  have hδg : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hδ10 : δ / g ≠ 0 := fun h => hδ0 (by rw [← hδg, h, mul_zero])
  have hdeg : g.natDegree + (δ / g).natDegree = D := by rw [← Polynomial.natDegree_mul hg0 hδ10, hδg, hδ]
  set s := (δ / g).natDegree with hs
  have hker : ∀ c ∈ LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin,
      polyOfVec (fun j : Fin e => c (Fin.castAdd D j)) * δ + polyOfVec (fun j : Fin D => c (Fin.natAdd e j)) * φ
        = 0 := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← sum_smul_sylvesterColumn]
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < e + D
    · have := congrFun hc ⟨i, hi⟩
      rwa [sylvesterMatrix_mulVec] at this
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_smul, coeff_sylvesterColumn_eq_zero hδ.le hφ j (not_lt.1 hi), smul_zero]
  let Θ : LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin × degreeLT K s →ₗ[K] (Fin D → K) :=
    { toFun := fun x j => (x.1 : Fin (e + D) → K) (Fin.natAdd e j) + (x.2 : K[X]).coeff j
      map_add' := by
        intro x y
        funext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Polynomial.coeff_add]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hr' : ∀ i, s ≤ i → r.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hr) (by exact_mod_cast hi))
    have hV : polyOfVec (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      have hfun : (fun j : Fin D => c (Fin.natAdd e j)) = fun j : Fin D => (-r).coeff j := by
        funext j
        have := congrFun hx j
        simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [Polynomial.coeff_neg]
        exact eq_neg_of_add_eq_zero_left this
      rw [hfun, polyOfVec_coeff (fun i hi => by rw [Polynomial.coeff_neg, hr' i (by omega), neg_zero])]
    have hU := hker c hc
    rw [hV] at hU
    have h1 : δ / g ∣ r * (φ / g) := by
      refine ⟨polyOfVec (fun j : Fin e => c (Fin.castAdd D j)), ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (r * (φ / g)) = r * (g * (φ / g)) := by ring
        _ = r * φ := by rw [hφg]
        _ = polyOfVec (fun j : Fin e => c (Fin.castAdd D j)) * δ := by linear_combination (-1 : K[X]) * hU
        _ = g * (δ / g * polyOfVec (fun j : Fin e => c (Fin.castAdd D j))) := by nth_rw 1 [← hδg]; ring
    have h2 : δ / g ∣ r := hcop.symm.dvd_of_dvd_mul_right h1
    have hr0 : r = 0 := by
      by_contra hne
      have h3 := Polynomial.natDegree_le_of_dvd h2 hne
      have h4 : r.natDegree < s := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hne]
        exact Polynomial.mem_degreeLT.1 hr
      omega
    rw [hr0, neg_zero] at hV
    rw [hr0, neg_zero, zero_mul, add_zero] at hU
    have hU0 : polyOfVec (fun j : Fin e => c (Fin.castAdd D j)) = 0 := by
      rcases mul_eq_zero.1 hU with h' | h'
      · exact h'
      · exact absurd h' hδ0
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        have := congrArg (fun p => p.coeff j) hU0
        simpa [coeff_polyOfVec] using this
      | right j =>
        have := congrArg (fun p => p.coeff j) hV
        simpa [coeff_polyOfVec] using this
    subst hc0 hr0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  rw [Module.finrank_prod, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv K s).finrank_eq,
    Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D δ φ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

end SylvesterRank

end AbcNumberFields.D
