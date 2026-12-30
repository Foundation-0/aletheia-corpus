import AbcConjecture.NumberFields.Effective.Homogenization.TruncatedWittVectors

noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section general

theorem ev_congr_of_truncate {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : O K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : Var (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem ev_ev {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {dep' : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (O K dep')) (P : O K dep) :
    ev K dep' z (ev K dep R P) = ev K dep (Pt.map (ev K dep' z).toRingHom R) P := by
  change (ev K dep' z).comp (aeval fun v : Var dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def scalePt (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (Tw' ι φ s) K) : Pt p (Tw' ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ omN n k τ v) * x v

theorem coeff_scalePt (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (Tw' ι φ s) K) (v : Tw' ι φ s) (j : ℕ) :
    (scalePt n k τ c x v).coeff j = c⁻¹ ^ (omN n k τ v * p ^ j) * (x v).coeff j := by
  rw [scalePt, WittJetsTheory.teich_mul_coeff, ← pow_mul]

theorem ev_scalePt_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (Tw' ι φ s) K)
    (b : Mon (fun _ : Tw' ι φ s => n)) (r : K) :
    ev K (fun _ : Tw' ι φ s => n) (scalePt n k τ c x) (monomial b r) =
      c⁻¹ ^ wtN p n k τ b * ev K (fun _ : Tw' ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, coeff_scalePt, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (omN n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ wtN p n k τ b := by
    simp only [wtN, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem natWeight_add_single_homogenisingVar {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : Mon (fun _ : Tw' ι φ s => n)) (m : ℕ) :
    wtN p n k τ (a + Finsupp.single (t0 n hn) m) = wtN p n k τ a + m := by
  rw [wtN, wtN, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [t0, omN, tT]

theorem ev_scalePoint_weightHomogenisation {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : Pt p (Tw' ι φ s) K)
    (F : O K (fun _ : Tw' ι φ s => n)) (hF : ∀ a ∈ F.support, wtN p n k τ a ≤ N) :
    ev K (fun _ : Tw' ι φ s => n) (scalePt n k τ c x) (WeightHomogenisation p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : Tw' ι φ s => n) x (WeightHomogenisation p K n k hn τ N F) := by
  simp only [WeightHomogenisation, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_scalePt_monomial, natWeight_add_single_homogenisingVar, Nat.add_sub_cancel' (hF a ha)]

theorem ev_weightHomogenisation_of_coord_eq_one {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : Pt p (Tw' ι φ s) K)
    (hx : (x tT).coeff 0 = 1) (F : O K (fun _ : Tw' ι φ s => n)) :
    ev K (fun _ : Tw' ι φ s => n) x (WeightHomogenisation p K n k hn τ N F) = ev K (fun _ : Tw' ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [WeightHomogenisation, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (t0 n hn) (N - wtN p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : Tw' ι φ s => n) x (monomial (Finsupp.single (t0 n hn) (N - wtN p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x tT).coeff 0) ^ (N - wtN p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem truncate_map_ev_nu [CharP K p] {n : ℕ} (x : Pt p (Tw' ι φ s) K) (hx : (x tT).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x tT) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x tT).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom (nuH (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [nuH, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [nuH, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [nuH, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow]

theorem truncate_map_universal_mul_inverseSeries [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (Tw' ι φ s) K)
    (hx : (x tT).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) * bK (ι := ι) (φ := φ) (s := s) p K n (kap n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x tT) ^ kap n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_map_ev_nu (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kap n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, uni, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [bK, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_sum_choose hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem natWeight_le_of_deg_le₂ {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : Mon (fun _ : Tw' ι φ s => n))
    (h : deg p (omH n k τ) a ≤ E) : wtN p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : Tw' ι φ s, omH n k τ t = (omN n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [omH, omN]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (wtN p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * deg p (omH (m + 1) k τ) a := by
    simp only [wtN, deg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, dv]
    field_simp
    ring
  have h' : (wtN p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : wtN p (m + 1) k τ a ≤ p ^ m * E)


theorem hKe : HKe := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep hzero
  have ht : (q : ℤ) ^ iQ n k q J * z' tT ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep tT
  have hl : ∀ l, (q : ℤ) ^ (iQ n k q J * kap n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : JetTheory.Kb p := ((z' tT : ℤ) : JetTheory.Kb p) with hcdef
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' tT := (CharP.intCast_eq_zero_iff (JetTheory.Kb p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ iQ n k q J * z' tT :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ iQ n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : Pt p (Tw' ι φ s) (JetTheory.Kb p) := auxiliaryPoint p (JetTheory.Kb p) z' with hxdef
  have hx0 : (x tT).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)) (z' tT)
    simp only [hxdef, auxiliaryPoint, hcdef]
    exact h
  set x' := scalePt n k τ c x with hx'def
  have hx' : (x' tT).coeff 0 = 1 := by
    rw [hx'def, coeff_scalePt, hx0]
    simp [omN, tT, hc]
  have hF : ∀ a ∈ (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P).support, wtN p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => natWeight_le_of_deg_le₂ hn k τ E a (((Finsupp.mem_supported (JetTheory.Kb p) _).mp hP) ha)
  have hF0 : ev (JetTheory.Kb p) _ x' (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P) = 0 := by
    rw [← ev_weightHomogenisation_of_coord_eq_one hn k τ (p ^ (n - 1) * E) x' hx', hx'def, ev_scalePoint_weightHomogenisation hn k τ _ c x _ hF]
    have h0 : ev (JetTheory.Kb p) _ x (WeightHomogenisation p (JetTheory.Kb p) n k hn τ (p ^ (n - 1) * E)
        (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P)) = 0 := hzero
    rw [h0, mul_zero]
  rw [show ev (JetTheory.Kb p) _ x' (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P) =
      ev (JetTheory.Kb p) (fun _ : ι => n) (Pt.map (ev (JetTheory.Kb p) _ x').toRingHom
        (fun l => uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) (Sum.inl l) *
          bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n (kap n k τ l))) P from ev_ev x' _ P] at hF0
  rw [ev_congr_of_truncate (w := auxiliaryPoint p (JetTheory.Kb p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := truncate_map_universal_mul_inverseSeries k τ x' hx' l
  have hmod : z' (Sum.inl l) ≡ z l * z' tT ^ kap n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' tT ^ kap n k τ l)
    have h2 := (ht.pow (kap n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (iQ n k q J * kap n k τ l) * z' (Sum.inl l) * z' tT ^ kap n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ iQ n k q J * z' tT) ^ kap n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (JetTheory.Kb p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (JetTheory.Kb p)) *
        WittVector.truncate n ((z' tT : ℤ) : WittVector p (JetTheory.Kb p)) ^ kap n k τ l := by
    rw [truncate_intCast_eq_of_modEq n hmod]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (JetTheory.Kb p)) *
      WittVector.truncate n (x' tT) ^ kap n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ kap n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (JetTheory.Kb p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ kap n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (JetTheory.Kb p)) = _
      rw [map_pow]
    have e2 : x' tT = WittVector.teichmuller p c⁻¹ * ((z' tT : ℤ) : WittVector p (JetTheory.Kb p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' tT : ℤ) : WittVector p (JetTheory.Kb p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end AbcNumberFields.E.Homog
