import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def fibre (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* Witt P) :=
  B.preimage (fun τ : 𝓞 F →+* Witt P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem mem_fibre {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* Witt P} :
    τ ∈ fibre B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem card_fibre (B : Finset (Pair F)) (P : Nat.Primes) :
    (fibre B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem card_mul_half_le (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((fibre B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← card_fibre]
  have hlog := AbcFoundations.Heights.MostPrimes.half_le_log P.2
  calc ((fibre B P).card : ℝ) * (1 / 2) ≤ (fibre B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem lp_eq_log_natAbs {m : ℤ} (hm : m ≠ 0) : AbcNumberFields.lp m = Real.log (m.natAbs : ℝ) := by
  rw [AbcNumberFields.lp, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem lp_pow {m : ℤ} (hm : m ≠ 0) (G : ℕ) : AbcNumberFields.lp (m ^ G) = G * AbcNumberFields.lp m := by
  rw [lp_eq_log_natAbs (pow_ne_zero G hm), lp_eq_log_natAbs hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padicValInt_pow (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def primeEmb : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem sum_padicValInt_mul_log_le {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ AbcNumberFields.lp m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [lp_eq_log_natAbs hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primeEmb, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primeEmb).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem logSum_padicVal (a : 𝓞 F) (ha : a ≠ 0) :
    LogSum (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (logNorm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ AbcNumberFields.lp (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (sum_padicValInt_mul_log_le hN s) (Nat.cast_nonneg _)
    _ = logNorm a := rfl

end Count

section Window
variable {A : Host} {n : ℕ} (S : Window A n)

private theorem dim_pos (A : Host) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim

private theorem card_le_of_logSum (B : Finset A.FieldPair) (w : Nat.Primes → ℝ) {X : ℝ} (hX : LogSum w X)
    (hw : ∀ P, ((fibre B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := card_mul_half_le B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dim_pos A).le]

private theorem most_mono {m m' : ℝ} {q q' : A.FieldPair → Prop} (h : S.Most m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.Most m' q' := by
  obtain ⟨B, hB, hqB⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dim_pos A).le),
    fun P hP hPB => hq P hP (hqB P hP hPB)⟩

private theorem most_of_below {f : A.FieldPair → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.Below f g)
    (hg : LogSum g X) (hε : 0 < ε) : S.Most (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP hPB => not_lt.1 fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : LogSum (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((fibre (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (fibre (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ fibre (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (mem_fibre.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (card_le_of_logSum _ _ hX hw).trans_eq (by ring)

private theorem most_of_prime (pc : PairCount) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : LogSum g X)
    (hε : 0 < ε) :
    S.Most (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine most_of_below S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ _τ ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold Host.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem pairCountingLawsOf_holds : PairCountingLawsOf₂ := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => most_mono S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      exist := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      of_below := fun hf hg hε => most_of_below S hf hg hε
      of_prime := fun hg hε => most_of_prime S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP hPB => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at hPB
      exact ⟨hq P hP hPB.1, hq' P hP hPB.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.FieldPair, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP hPB i hi =>
      hr i hi P hP fun hPi => hPB (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold Window.card at h1
      rwa [lt_div_iff₀ (dim_pos A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPW, hPB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPW, hq P hPW hPB⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP hPB => not_not.1 fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((fibre (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((fibre (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (mem_fibre.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dim_pos A).ne'
      unfold Host.dim
      field_simp
    have hL := logSum_padicVal u hu
    exact card_le_of_logSum _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := card_fibre (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold Host.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP hPB h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := logSum_padicVal M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine most_mono S (most_of_prime S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNu : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hpow : logNorm (u ^ G) = G * logNorm u := by
      simp only [logNorm, map_pow, lp_pow hNu]
      ring
    refine ⟨hpow, ?_⟩
    have hv : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dim_pos A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hv) hd.le).trans hg
    have hlog : Real.log (P.1 : ℕ) ≤ S.lP := (S.hP P hP).2
    have hlog0 : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.lP :=
      (mul_le_of_le_one_left hlog0 hle).trans hlog
    rw [depthOff, hpow, map_pow, padicValInt_pow]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end AbcNumberFields.DegreeFree.Layer
