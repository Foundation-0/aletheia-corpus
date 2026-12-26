import Conjectures.Erdos349Completeness.Countable

/-!
# Erdős–Graham 349 below the plastic constant

Statements of the partial theorem of `results/erdos-349-geometric-completeness`. The sequence
is `term t α n = ⌊t α ^ (n + 1)⌋`, `n ≥ 0`. `FS a I` is the set of sums of `a n` over finite
sets of indices in `I`, and `IsComplete' S` says that `S` contains every large integer. The
condition `α ^ 3 < α + 1` for `α > 1` says that `α` is below the plastic constant
(`lt_plastic_iff`).
-/

open Filter Topology Polynomial

namespace Erdos349

/-- For `α > 1`, `α ^ 3 < α + 1` says that `α` is below the plastic constant. -/
theorem lt_plastic_iff {ρ α : ℝ} (hρ1 : 1 < ρ) (hρ : ρ ^ 3 = ρ + 1) (hα : 1 < α) :
    α < ρ ↔ α ^ 3 < α + 1 := by
  have key : α ^ 3 - α - 1 = (α - ρ) * (α ^ 2 + α * ρ + ρ ^ 2 - 1) := by
    linear_combination hρ
  have hpos : 0 < α ^ 2 + α * ρ + ρ ^ 2 - 1 := by
    have h1 : 1 < α ^ 2 := one_lt_pow₀ hα two_ne_zero
    have h2 : 0 < α * ρ := mul_pos (by linarith) (by linarith)
    have h3 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    linarith
  constructor
  · intro h
    have := mul_neg_of_neg_of_pos (sub_neg.2 h) hpos
    linarith
  · intro h
    by_contra hc
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hpos.le
    linarith

/-- Every algebraic number is a root of an irreducible integer polynomial. -/
theorem exists_irreducible_int {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ∃ P : ℤ[X], Irreducible P ∧ aeval α P = 0 := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  set m := minpoly ℚ α with hm
  obtain ⟨b, hb, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m with hQ
  have hb0 : (b : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hb
  have hmapC : Q.map (algebraMap ℤ ℚ) = C (b : ℚ) * m := by
    rw [hmap, zsmul_eq_mul, map_intCast]
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hmapC
    exact mul_ne_zero (C_ne_zero.2 hb0) hm0 hmapC.symm
  have hcont : Q.content ≠ 0 := by
    rwa [Ne, content_eq_zero_iff]
  have hQmap : Q.map (algebraMap ℤ ℚ) = C (Q.content : ℚ) * Q.primPart.map (algebraMap ℤ ℚ) := by
    conv_lhs => rw [Q.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C]
    rfl
  have hcQ : (Q.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have hassoc : Associated m (Q.primPart.map (algebraMap ℤ ℚ)) := by
    have h1 : Associated m (C (b : ℚ) * m) :=
      (associated_isUnit_mul_left_iff (isUnit_C.2 (isUnit_iff_ne_zero.2 hb0))).2 (.refl m)
        |>.symm
    have h2 : Associated (C (Q.content : ℚ) * Q.primPart.map (algebraMap ℤ ℚ))
        (Q.primPart.map (algebraMap ℤ ℚ)) :=
      (associated_isUnit_mul_left_iff (isUnit_C.2 (isUnit_iff_ne_zero.2 hcQ))).2 (.refl _)
    rw [← hmapC, hQmap] at h1
    exact h1.trans h2
  refine ⟨Q.primPart, ?_, ?_⟩
  · exact (Q.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2
      (hassoc.irreducible (minpoly.irreducible hint))
  · have h1 : aeval α (Q.primPart.map (algebraMap ℤ ℚ)) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hassoc.dvd (minpoly.aeval ℚ α)
    rwa [aeval_map_algebraMap] at h1

/-- **Every algebraic base below the plastic constant**: ultimate periodicity modulo
`lcm (1, …, D)`, for every cofinite set of indices. -/
theorem algebraic_ultimately_periodic {P : ℤ[X]} (hP : Irreducible P) {α t : ℝ} (hα : 1 < α)
    (hρ : α ^ 3 < α + 1) (ht : 0 < t) (hroot : aeval α P = 0) {I : Set ℕ} {K : ℕ}
    (hI : Set.Ici K ⊆ I) :
    ∀ᶠ m : ℕ in atTop, (∃ s ∈ FS (term t α) I, s ≡ m [MOD modulus P]) → m ∈ FS (term t α) I :=
  ultimately_periodic (plasticTail_term ht hα hρ) (modulus_pos P)
    (spectrum_torsion hP hα hρ ht hroot) hI

/-- **The finite-prefix criterion** at an algebraic base, for every cofinite set of indices. -/
theorem algebraic_complete_iff {P : ℤ[X]} (hP : Irreducible P) {α t : ℝ} (hα : 1 < α)
    (hρ : α ^ 3 < α + 1) (ht : 0 < t) (hroot : aeval α P = 0) {I : Set ℕ} {K : ℕ}
    (hI : Set.Ici K ⊆ I) :
    IsComplete' (FS (term t α) I) ↔
      ∃ L, ∀ z : ZMod (modulus P), ∃ F : Finset ℕ, ↑F ⊆ I ∩ Set.Iio L ∧
        ((∑ n ∈ F, term t α n : ℕ) : ZMod (modulus P)) = z :=
  complete_iff_residues (plasticTail_term ht hα hρ) (modulus_pos P)
    (spectrum_torsion hP hα hρ ht hroot) hI

/-- **Headline.** For each algebraic base `α` below the plastic constant there is a modulus
`M` such that for every `t > 0`, every large integer is a sum of terms `⌊t α ^ (n + 1)⌋` with
distinct indices if and only if a finite prefix represents all residues modulo `M`. -/
theorem erdos349_algebraic {α : ℝ} (halg : IsAlgebraic ℚ α) (hα : 1 < α) (hρ : α ^ 3 < α + 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℝ, 0 < t →
      ((∀ᶠ m : ℕ in atTop, ∃ F : Finset ℕ, ∑ n ∈ F, ⌊t * α ^ (n + 1)⌋₊ = m) ↔
        ∃ L : ℕ, ∀ z : ZMod M, ∃ F ⊆ Finset.range L,
          ((∑ n ∈ F, ⌊t * α ^ (n + 1)⌋₊ : ℕ) : ZMod M) = z) := by
  obtain ⟨P, hP, hroot⟩ := exists_irreducible_int halg
  refine ⟨modulus P, modulus_pos P, fun t ht => ?_⟩
  have h := algebraic_complete_iff hP hα hρ ht hroot (I := Set.univ) (K := 0) (Set.subset_univ _)
  have h1 : IsComplete' (FS (term t α) Set.univ) ↔
      ∀ᶠ m : ℕ in atTop, ∃ F : Finset ℕ, ∑ n ∈ F, ⌊t * α ^ (n + 1)⌋₊ = m := by
    refine eventually_congr (Eventually.of_forall fun m => ?_)
    exact ⟨fun ⟨F, _, hF⟩ => ⟨F, hF⟩, fun ⟨F, hF⟩ => ⟨F, Set.subset_univ _, hF⟩⟩
  rw [← h1, h]
  refine exists_congr fun L => forall_congr' fun z => exists_congr fun F =>
    and_congr_left fun _ => ?_
  rw [Set.univ_inter]
  constructor
  · exact fun hF n hn => Finset.mem_range.2 (hF hn)
  · exact fun hF n hn => Finset.mem_range.1 (hF hn)

/-- Sums of distinct **values** of the sequence restricted to a cofinite set of indices `J`
are the index sums over a cofinite set of indices of first occurrence. `FS id W` is the set
of sums of finitely many distinct elements of `W`. -/
theorem distinct_values_deleted {t α : ℝ} (ht : 0 < t) (hα : 1 < α) {J : Set ℕ}
    (hJ : ∃ K, Set.Ici K ⊆ J) :
    ∃ I : Set ℕ, (∃ K, Set.Ici K ⊆ I) ∧ I ⊆ J ∧ FS id (term t α '' J) = FS (term t α) I := by
  classical
  obtain ⟨K, hK⟩ := hJ
  set a := term t α with ha
  set I : Set ℕ := {n | n ∈ J ∧ ∀ m < n, m ∈ J → a m ≠ a n} with hI
  have hinj : Set.InjOn a I := by
    intro x hx y hy h
    rcases lt_trichotomy x y with hlt | heq | hlt
    · exact absurd h (hy.2 x hlt hx.1)
    · exact heq
    · exact absurd h.symm (hx.2 y hlt hy.1)
  refine ⟨I, ?_, fun n hn => hn.1, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (term_eventually ht hα (lt_add_one α))
    rw [← ha] at hN
    have hmono : StrictMono fun k => a (k + N) := strictMono_nat_of_lt_succ fun k => by
      have := (hN (k + N) (by omega)).2.1
      rwa [show k + N + 1 = k + 1 + N by omega] at this
    set B := (Finset.range N).sup a with hB
    refine ⟨N + K + B + 1, fun n hn => ?_⟩
    have hn' : N + K + B + 1 ≤ n := hn
    refine ⟨hK (Set.mem_Ici.2 (by omega)), fun m hm _ h => ?_⟩
    have h1 : n - N ≤ a n := by
      have := hmono.le_apply (x := n - N)
      rwa [Nat.sub_add_cancel (by omega)] at this
    by_cases hmN : m < N
    · have : a m ≤ B := Finset.le_sup (Finset.mem_range.2 hmN)
      omega
    · have := hmono (show m - N < n - N by omega)
      simp only [Nat.sub_add_cancel (show N ≤ m by omega),
        Nat.sub_add_cancel (show N ≤ n by omega)] at this
      omega
  · ext s
    constructor
    · rintro ⟨V, hV, rfl⟩
      have hfirst : ∀ v ∈ V, ∃ n ∈ I, a n = v := by
        intro v hv
        have h1 : ∃ n, n ∈ J ∧ a n = v := hV hv
        refine ⟨Nat.find h1, ⟨(Nat.find_spec h1).1, fun m hm hmJ h => ?_⟩, (Nat.find_spec h1).2⟩
        exact Nat.find_min h1 hm ⟨hmJ, h.trans (Nat.find_spec h1).2⟩
      choose! f hfI hfv using hfirst
      refine ⟨V.image f, fun n hn => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
        exact hfI v hv
      · rw [Finset.sum_image]
        · exact Finset.sum_congr rfl hfv
        · intro x hx y hy h
          rw [← hfv x hx, ← hfv y hy, h]
    · rintro ⟨F, hF, rfl⟩
      refine ⟨F.image a, fun v hv => ?_, Finset.sum_image (hinj.mono hF)⟩
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      exact ⟨n, (hF hn).1, rfl⟩

/-- The same criterion when the summands must be distinct **values** of the sequence: the
values are the terms at the indices of first occurrence, a cofinite set. -/
theorem distinct_values {t α : ℝ} (ht : 0 < t) (hα : 1 < α) :
    ∃ I : Set ℕ, (∃ K, Set.Ici K ⊆ I) ∧
      {m | ∃ V : Finset ℕ, ↑V ⊆ Set.range (term t α) ∧ ∑ v ∈ V, v = m} = FS (term t α) I := by
  obtain ⟨I, hI, -, h⟩ := distinct_values_deleted ht hα (J := Set.univ) ⟨0, Set.subset_univ _⟩
  rw [Set.image_univ] at h
  exact ⟨I, hI, h⟩

/-- **Strong completeness in value form**: deleting finitely many values from the set of values
is equivalent to deleting finitely many indices from the sequence. -/
theorem distinct_values_strong {t α : ℝ} (ht : 0 < t) (hα : 1 < α) :
    (∀ D : Finset ℕ, IsComplete' (FS id (Set.range (term t α) \ ↑D))) ↔
      ∀ F : Finset ℕ, IsComplete' (FS (term t α) (↑F)ᶜ) := by
  classical
  have hcof : ∀ F : Finset ℕ, ∃ K, Set.Ici K ⊆ (↑F : Set ℕ)ᶜ := by
    intro F
    refine ⟨F.sup id + 1, fun n hn hF => ?_⟩
    have h1 : n ≤ F.sup id := Finset.le_sup (f := id) hF
    have : F.sup id + 1 ≤ n := hn
    omega
  constructor
  · intro h F
    obtain ⟨I, -, hIJ, hv⟩ := distinct_values_deleted ht hα (hcof F)
    refine (h (F.image (term t α))).mono fun m hm => FS_mono _ hIJ ?_
    rw [← hv]
    refine FS_mono id ?_ hm
    rintro v ⟨⟨n, rfl⟩, hD⟩
    refine ⟨n, fun hn => hD ?_, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hn)
  · intro h D
    have hJ : ∃ K, Set.Ici K ⊆ {n | term t α n ∉ D} := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (term_eventually ht hα (lt_add_one α))
      have hmono : StrictMono fun k => term t α (k + N) := strictMono_nat_of_lt_succ fun k => by
        have := (hN (k + N) (by omega)).2.1
        rwa [show k + N + 1 = k + 1 + N by omega] at this
      refine ⟨N + D.sup id + 1, fun n hn hD => ?_⟩
      have hn' : N + D.sup id + 1 ≤ n := hn
      have h1 : n - N ≤ term t α n := by
        have := hmono.le_apply (x := n - N)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have h2 : term t α n ≤ D.sup id := Finset.le_sup (f := id) hD
      omega
    obtain ⟨I, ⟨K, hK⟩, -, hv⟩ := distinct_values_deleted ht hα hJ
    have himg : term t α '' {n | term t α n ∉ D} = Set.range (term t α) \ ↑D := by
      ext v
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, rfl⟩, hn⟩
      · rintro ⟨⟨n, rfl⟩, hn⟩
        exact ⟨n, hn, rfl⟩
    rw [himg] at hv
    rw [hv]
    refine (h ((Finset.range K).filter (· ∉ I))).mono fun m hm => FS_mono _ (fun n hn => ?_) hm
    by_contra hnI
    refine hn (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hnI⟩))
    by_contra hc
    exact hnI (hK (Set.mem_Ici.2 (not_lt.1 hc)))

/-- At a reduced rational base `p / q` the modulus is `lcm (1, …, p - 1)`. -/
theorem rational_base {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q) :
    ∃ P : ℤ[X], Irreducible P ∧ aeval ((p : ℝ) / q) P = 0 ∧
      modulus P = (Finset.Icc 1 (p - 1)).lcm id ∧ 1 < (p : ℝ) / q := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  set P : ℤ[X] := C (q : ℤ) * X + C (-(p : ℤ)) with hP
  have hdeg : P.natDegree = 1 := natDegree_linear hq0
  have hc0 : P.coeff 0 = -(p : ℤ) := by simp [hP]
  have hc1 : P.coeff 1 = q := by
    rw [hP, coeff_add, coeff_C_mul_X, coeff_C]
    simp
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have hprim : P.IsPrimitive := by
      intro r hr
      rw [C_dvd_iff_dvd_coeff] at hr
      have h0 := hr 0
      have h1 := hr 1
      rw [hc0, dvd_neg] at h0
      rw [hc1] at h1
      have h2 : r.natAbs ∣ p := Int.natAbs_dvd_natAbs.2 h0 |>.trans (by simp)
      have h3 : r.natAbs ∣ q := Int.natAbs_dvd_natAbs.2 h1 |>.trans (by simp)
      have h4 : r.natAbs ∣ 1 := hcop ▸ Nat.dvd_gcd h2 h3
      exact Int.isUnit_iff_natAbs_eq.2 (Nat.dvd_one.1 h4)
    refine (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2 ?_
    refine irreducible_of_degree_eq_one ?_
    rw [degree_map_eq_of_injective (RingHom.injective_int _),
      degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), hdeg]
    rfl
  · have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [hP, map_add, map_mul, aeval_X, aeval_C, aeval_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_natCast]
    field_simp
    ring
  · have h : height P = p - 1 := by
      unfold height
      rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
        Finset.sum_range_one, hc0, hc1]
      omega
    rw [modulus, h]
  · rw [one_lt_div (by exact_mod_cast hq)]
    exact_mod_cast hqp

/-- **Criterion at a rational base** below the plastic constant, with the explicit modulus
`lcm (1, …, p - 1)`, for every cofinite set of indices. -/
theorem rational_complete_iff {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hρ : ((p : ℝ) / q) ^ 3 < (p : ℝ) / q + 1) {t : ℝ} (ht : 0 < t) {I : Set ℕ} {K : ℕ}
    (hI : Set.Ici K ⊆ I) :
    IsComplete' (FS (term t ((p : ℝ) / q)) I) ↔
      ∃ L, ∀ z : ZMod ((Finset.Icc 1 (p - 1)).lcm id), ∃ F : Finset ℕ, ↑F ⊆ I ∩ Set.Iio L ∧
        ((∑ n ∈ F, term t ((p : ℝ) / q) n : ℕ) : ZMod ((Finset.Icc 1 (p - 1)).lcm id)) = z := by
  obtain ⟨P, hP, hroot, hM, h1⟩ := rational_base hq hqp hcop
  rw [← hM]
  exact algebraic_complete_iff hP h1 hρ ht hroot hI

/-- At the base `5 / 4` the criterion holds with modulus `12`. -/
theorem five_quarters_complete_iff {t : ℝ} (ht : 0 < t) {I : Set ℕ} {K : ℕ}
    (hI : Set.Ici K ⊆ I) :
    IsComplete' (FS (term t (5 / 4)) I) ↔
      ∃ L, ∀ z : ZMod 12, ∃ F : Finset ℕ, ↑F ⊆ I ∩ Set.Iio L ∧
        ((∑ n ∈ F, term t (5 / 4) n : ℕ) : ZMod 12) = z := by
  have h := rational_complete_iff (p := 5) (q := 4) (by omega) (by omega) (by decide)
    (by norm_num) ht hI
  rw [show (Finset.Icc 1 (5 - 1)).lcm id = 12 by decide] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Spectral criterion for strong completeness** for every strictly increasing sequence of
positive integers with `limsup a (n + 1) / a n` below the plastic constant. -/
theorem strong_complete_iff_of_ratio {a : ℕ → ℕ} (hmono : StrictMono a) (hpos : ∀ n, 0 < a n)
    {r : ℝ} (hr : r ^ 3 < r + 1) (hratio : ∀ᶠ n in atTop, (a (n + 1) : ℝ) ≤ r * a n) :
    (∀ F : Finset ℕ, IsComplete' (FS a (↑F)ᶜ)) ↔
      ∀ θ : UnitAddCircle, (Summable fun n => ‖a n • θ‖) → θ = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hratio
  have hr1 : 1 < r := by
    have h1 := hN N le_rfl
    have h2 : (a N : ℝ) < a (N + 1) := by exact_mod_cast hmono (Nat.lt_succ_self N)
    have h3 : (0 : ℝ) < a N := by exact_mod_cast hpos N
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) h3.le
    linarith
  exact strong_complete_iff ⟨r, hr1, hr, N, fun n hn =>
    ⟨hpos n, hmono (Nat.lt_succ_self n), hN n hn⟩⟩

/-- **All real bases.** Outside a countable set of pairs, the criterion holds with modulus `6`,
with ultimate periodicity, for every cofinite set of indices. -/
theorem real_bases_mod_six :
    ∃ E : Set (ℝ × ℝ), E.Countable ∧ ∀ α t : ℝ, 1 < α → α ^ 3 < α + 1 → 0 < t → (α, t) ∉ E →
      ∀ (I : Set ℕ) (K : ℕ), Set.Ici K ⊆ I →
        (∀ᶠ m : ℕ in atTop, (∃ s ∈ FS (term t α) I, s ≡ m [MOD 6]) → m ∈ FS (term t α) I) ∧
        (IsComplete' (FS (term t α) I) ↔
          ∃ L, ∀ z : ZMod 6, ∃ F : Finset ℕ, ↑F ⊆ I ∩ Set.Iio L ∧
            ((∑ n ∈ F, term t α n : ℕ) : ZMod 6) = z) := by
  refine ⟨_, countable_exceptions_six, fun α t hα hρ ht hE I K hI => ?_⟩
  have hspec : ∀ θ, InSpec 1 (term t α) Set.univ θ → 6 • θ = 0 := by
    intro θ hθ
    by_contra h
    exact hE ⟨hα, hρ, ht, θ, hθ, h⟩
  exact ⟨ultimately_periodic (plasticTail_term ht hα hρ) (by norm_num) hspec hI,
    complete_iff_residues (plasticTail_term ht hα hρ) (by norm_num) hspec hI⟩

/-- With a `2`-torsion spectrum, completeness of any cofinite set of indices is the presence
of an odd term there, and strong completeness is the presence of infinitely many. -/
lemma odd_term_criterion {t α : ℝ} (ht : 0 < t) (hα : 1 < α) (hρ : α ^ 3 < α + 1)
    (hspec : ∀ θ, InSpec 1 (term t α) Set.univ θ → 2 • θ = 0) :
    (∀ (I : Set ℕ) (K : ℕ), Set.Ici K ⊆ I →
        (IsComplete' (FS (term t α) I) ↔ ∃ n ∈ I, Odd (term t α n))) ∧
      ((∀ F : Finset ℕ, IsComplete' (FS (term t α) (↑F)ᶜ)) ↔ ∀ N, ∃ n, N ≤ n ∧ Odd (term t α n)) := by
  classical
  have key : ∀ (I : Set ℕ) (K : ℕ), Set.Ici K ⊆ I →
      (IsComplete' (FS (term t α) I) ↔ ∃ n ∈ I, Odd (term t α n)) := by
    intro I K hI
    rw [complete_iff_residues (plasticTail_term ht hα hρ) two_pos hspec hI]
    constructor
    · rintro ⟨L, hL⟩
      obtain ⟨F, hF, h1⟩ := hL 1
      by_contra h
      push Not at h
      have h2 : Even (∑ n ∈ F, term t α n) :=
        Finset.even_sum _ fun n hn => Nat.not_odd_iff_even.1 (h n (hF hn).1)
      rw [(ZMod.natCast_eq_zero_iff_even).2 h2] at h1
      exact zero_ne_one h1
    · rintro ⟨n, hn, hodd⟩
      refine ⟨n + 1, fun z => ?_⟩
      have hz : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      rcases hz z with h | h
      · exact ⟨∅, by simp, by rw [h, Finset.sum_empty, Nat.cast_zero]⟩
      · refine ⟨{n}, ?_, ?_⟩
        · rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact ⟨hn, Set.mem_Iio.2 (Nat.lt_succ_self n)⟩
        · rw [Finset.sum_singleton, h]
          exact ZMod.natCast_eq_one_iff_odd.2 hodd
  refine ⟨key, ?_⟩
  · have hcof : ∀ F : Finset ℕ, Set.Ici (F.sup id + 1) ⊆ (↑F : Set ℕ)ᶜ := by
      intro F n hn hF
      have h1 : n ≤ F.sup id := Finset.le_sup (f := id) hF
      have : F.sup id + 1 ≤ n := hn
      omega
    constructor
    · intro h N
      obtain ⟨n, hn, hodd⟩ := (key _ _ (hcof (Finset.range N))).1 (h (Finset.range N))
      refine ⟨n, ?_, hodd⟩
      simpa using hn
    · intro h F
      rw [key _ _ (hcof F)]
      obtain ⟨n, hn, hodd⟩ := h (F.sup id + 1)
      exact ⟨n, hcof F hn, hodd⟩

/-- **Fixed base**: with countably many exceptional multipliers. -/
theorem fixed_base {α : ℝ} (hα : 1 < α) (hρ : α ^ 3 < α + 1) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t : ℝ, 0 < t → t ∉ E →
      (∀ (I : Set ℕ) (K : ℕ), Set.Ici K ⊆ I →
        (IsComplete' (FS (term t α) I) ↔ ∃ n ∈ I, Odd (term t α n))) ∧
      ((∀ F : Finset ℕ, IsComplete' (FS (term t α) (↑F)ᶜ)) ↔
        ∀ N, ∃ n, N ≤ n ∧ Odd (term t α n)) := by
  refine ⟨_, countable_exceptions_base hα hρ, fun t ht hE => ?_⟩
  refine odd_term_criterion ht hα hρ fun θ hθ => ?_
  by_contra h
  exact hE ⟨ht, θ, hθ, h⟩

/-- **Fixed multiplier**: with countably many exceptional bases. -/
theorem fixed_multiplier {t : ℝ} (ht : 0 < t) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ α : ℝ, 1 < α → α ^ 3 < α + 1 → α ∉ E →
      (∀ (I : Set ℕ) (K : ℕ), Set.Ici K ⊆ I →
        (IsComplete' (FS (term t α) I) ↔ ∃ n ∈ I, Odd (term t α n))) ∧
      ((∀ F : Finset ℕ, IsComplete' (FS (term t α) (↑F)ᶜ)) ↔
        ∀ N, ∃ n, N ≤ n ∧ Odd (term t α n)) := by
  refine ⟨_, countable_exceptions_multiplier ht, fun α hα hρ hE => ?_⟩
  refine odd_term_criterion ht hα hρ fun θ hθ => ?_
  by_contra h
  exact hE ⟨hα, hρ, θ, hθ, h⟩

end Erdos349
