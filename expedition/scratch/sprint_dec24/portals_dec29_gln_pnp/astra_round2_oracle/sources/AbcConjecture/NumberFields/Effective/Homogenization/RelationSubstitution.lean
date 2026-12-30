import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem negBinom_succ (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mul_one_add_of_pascal {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_pow_eq_zero {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem ptNu_inl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) := rfl

theorem ptNu_tT (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n tT = 1 + nuH p K n := rfl

theorem ptNu_place (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      uni p (fun _ : Tw' ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aeval_mul_eq_hom {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : Tw' ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt tT ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (MaxSupportWeight w U) * aeval pt (hom (s := s) w (MaxSupportWeight w U) U) := by
  classical
  have h1 : pt tT * b 1 = 1 := by rw [mul_comm, ← pow_one (pt tT), hb]
  have hu : IsUnit (pt tT) := ⟨⟨pt tT, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ MaxSupportWeight w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt tT ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt tT ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (MaxSupportWeight w U) * pt tT ^ (MaxSupportWeight w U - Finsupp.weight w a) * pt tT ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (MaxSupportWeight w U) * pt tT ^ (MaxSupportWeight w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem dehom_X_t0 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    dehom (ι := ι) (φ := φ) (s := s) K n hn (X (t0 n hn)) = 1 := by
  rw [dehom]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem dehom_X_of_ne (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : Var (fun _ : Tw' ι φ s => n))
    (hv : v ≠ t0 n hn) : dehom K n hn (X v) = X v := by
  rw [dehom]
  refine (aeval_X _ _).trans ?_
  exact if_neg hv

theorem coeff_zero_nu_eq_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (nuH (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [nuH]

theorem truncate_inverseSeries_mul_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kk : ℕ) :
    WittVector.truncate n (bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n kk) *
      WittVector.truncate n (1 + nuH (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n) ^ kk = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (nuH (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) (m + 1)) with hNdef
  have hN : N ^ (m + 1) = 0 := by
    rw [hNdef, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_pow_eq_zero _ (coeff_zero_nu_eq_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kk, WittVector.truncate (m + 1) (bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) (m + 1) kk) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kk + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kk
    simp only [bK, map_sum, map_mul, map_intCast, map_pow, hNdef]
  rw [map_add, map_one, ← hNdef]
  induction kk with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kk ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_of_pascal N m hN (fun i => (-1 : ℤ) ^ i * ((kk + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kk + i - 1).choose i : ℤ)) (by simp) (fun i => negBinom_succ kk i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kk), ← mul_assoc, step, ih]

end

theorem relPhi : RelPhi := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have htr : ∀ x y : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htr
    have hfun : ∀ l : ι, WittVector.truncate n (WittVector.map (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ).toRingHom
        (uni p (fun _ : ι => n) (JetTheory.Kb p) l)) =
        WittVector.truncate n (ptNu (s := s) (φ := φ) p (JetTheory.Kb p) n (Sum.inl l)) *
          WittVector.truncate n (bK (s := s) (φ := φ) p (JetTheory.Kb p) n (kap n k τ l)) := by
      intro l
      rw [← map_mul, ptNu_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (uni p (fun _ : ι => n) (JetTheory.Kb p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [uni, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, homogenisingSubst, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ).toRingHom
          (wittRelations p n ρ i))
        = aeval (fun l => WittVector.truncate n (ptNu (s := s) (φ := φ) p (JetTheory.Kb p) n (Sum.inl l)) *
            WittVector.truncate n (bK (s := s) (φ := φ) p (JetTheory.Kb p) n (kap n k τ l))) (ρ i) := by
          rw [show wittRelations p n ρ i = aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i) from rfl,
            map_aeval_int, map_aeval_int]
          simp only [Function.comp_def, hfun]
      _ = WittVector.truncate n (bK (s := s) (φ := φ) p (JetTheory.Kb p) n (MaxSupportWeight (kap n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ ptNu (s := s) (φ := φ) p (JetTheory.Kb p) n)
              (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i)) :=
          aeval_mul_eq_hom (kap n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ ptNu p (JetTheory.Kb p) n)
            (fun kk => WittVector.truncate n (bK p (JetTheory.Kb p) n kk))
            (fun kk => by
              simp only [Function.comp_apply, ptNu_tT]
              exact truncate_inverseSeries_mul_pow p n hn kk)
      _ = _ := by rw [map_mul, map_aeval_int]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (O (JetTheory.Kb p) (fun _ : Tw' ι φ s => n))).coeff m = 0 ∨
        (nuH (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (coeff_zero_nu_eq_zero p _ n)
      · exact Or.inl (h1 m h)
    have hmap : ∀ l : Tw' ι φ s, WittVector.map (dehom (JetTheory.Kb p) n hn).toRingHom
        (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) l) = ptNu p (JetTheory.Kb p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [ptNu_inl]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [uni, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehom_X_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : Var (fun _ : Tw' ι φ s => n) => v.1.1) h
            simp [tT, t0] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + nuH p (JetTheory.Kb p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [uni, nuH, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact dehom_X_t0 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact dehom_X_of_ne _ n hn _ (fun h => by
              have := congrArg (fun v : Var (fun _ : Tw' ι φ s => n) => v.1.2) h
              simp [t0] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [ptNu_place]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [uni, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact dehom_X_of_ne _ n hn _ (fun h => by
            have := congrArg (fun v : Var (fun _ : Tw' ι φ s => n) => v.1.1) h
            simp [tT, t0] at this)
        · rw [dif_neg hm, map_zero]
    have hr : rNew (s := s) p n k τ ρ u (Sum.inl i) = aeval (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p))
        (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i)) := rfl
    have hc : dehom (JetTheory.Kb p) n hn ((aeval (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p))
        (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (dehom (JetTheory.Kb p) n hn).toRingHom (aeval (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p))
          (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, map_aeval_int]
    simp only [Function.comp_def, hmap]

end AbcNumberFields.E.Homog
