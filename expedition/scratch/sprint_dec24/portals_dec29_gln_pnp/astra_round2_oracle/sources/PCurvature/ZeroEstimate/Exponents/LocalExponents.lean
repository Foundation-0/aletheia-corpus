import PCurvature.ZeroEstimate.Exponents.FormalFrame
import PCurvature.ZeroEstimate.Exponents.Reduction
import PCurvature.ZeroEstimate.FrobeniusAntecedent.HasseDerivatives

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial Filter IsLocalRing Finset
open HahnSeries (single ofPowerSeries)
open scoped PowerSeries LaurentSeries
set_option linter.unusedSectionVars false

variable {F κ ι : Type} [Field F] [NumberField F] [Field κ] [Fintype ι] [DecidableEq ι]
  {q : κ[X]} {G : ℕ → Matrix ι ι κ[X]} {p N C : ℕ} {S : Sys F ι}

theorem large_step (flat : S.Flat) : ∀ᶠ O : ValuationSubring F in large F, ∀ i < ringChar (ResidueField O) ^ 2, ∀ a b,
    PowerSeries.coeff i (S.fund a b) ∈ O ∧ ∀ j, (step S i a b).coeff j ∈ O := by
  have e : (family S (0 : Empty → _)).map MvPolynomial.constantCoeff = S := by
    cases S; simp only [Sys.map, family, Sys.mk.injEq]; constructor <;> ext <;> simp
  filter_upwards [(large_iff (P := fun p O => IsOrder S (0 : Empty → _) O p)).2 (isOrder flat 0)] with O h i hi a b
  rw [← e, Sys.fund_map]
  exact ⟨by simpa using h.point _ (h.fund i hi a b), fun j => by simpa [step, Sys.map, higher_map] using h.point _ (h.higher i hi a b j)⟩

theorem large_lift (flat : S.Flat) : ∀ᶠ O : ValuationSubring F in large F, ∃ (q : O[X]) (G : ℕ → Matrix ι ι O[X]),
    S.q = q.map O.subtype ∧ ∀ i ≤ ringChar (ResidueField O), ∀ a b, step S i a b = (G i a b).map O.subtype := by
  filter_upwards [large_step flat, large_coeff S.q, large_lt 1] with O h hq hp
  obtain ⟨q, e⟩ := exists_lift hq
  choose! G hG using fun i (hi : i ≤ ringChar (ResidueField O)) a b => exists_lift (h i (by nlinarith) a b).2
  exact ⟨q, G, e, hG⟩

theorem dvd_trunc_sub {R : Type} [CommRing R] (n : ℕ) (y : R⟦X⟧) : PowerSeries.X ^ n ∣ (PowerSeries.trunc n y : R⟦X⟧) - y :=
  PowerSeries.X_pow_dvd_iff.2 fun k h => by simp [PowerSeries.coeff_trunc, h]

theorem dvd_coe {R : Type} [CommRing R] {n : ℕ} {f : R[X]} : PowerSeries.X ^ n ∣ (f : R⟦X⟧) ↔ X ^ n ∣ f := by
  simp [PowerSeries.X_pow_dvd_iff, X_pow_dvd_iff]

theorem large_reduced (flat : S.Flat) : ∀ᶠ O : ValuationSubring F in large F,
    Reduced (redP O S.q) (fun i => (step S i).map (redP O))
      (S.fund.map fun y => redP O (PowerSeries.trunc (ringChar (ResidueField O) ^ 2) y)) (ringChar (ResidueField O)) S.deg := by
  filter_upwards [large_step flat, large_lift flat, large_ne_zero S.unit.ne_zero, large_lt 0] with O h ⟨q, G, hq, hG⟩ q0 hp
  generalize ringChar (ResidueField O) = p at *
  refine ⟨by simpa, (natDegree_redP _).trans S.natDegree_q_lt.le, fun i a b => (natDegree_redP _).trans ((natDegree_smul_le _ _).trans
    (natDegree_higher_le S.natDegree_q_lt.le (fun a b => (S.natDegree_A_lt a b).le) i a b)), ?_, fun i hi a b => ?_⟩
  · ext a b; simp [PowerSeries.coeff_trunc, hp, S.constantCoeff_fund_apply, Matrix.one_apply, apply_ite (red O)]
  choose Y hY using fun a b => exists_lift (O := O) (f := PowerSeries.trunc (p ^ 2) (S.fund a b)) fun n => by
    rw [PowerSeries.coeff_trunc]; split_ifs with c; exacts [(h n c a b).1, zero_mem _]
  have e : (S.q : F⟦X⟧) ^ i * Antecedent.hasse i (S.fund a b) = ∑ k, (step S i a k : F⟦X⟧) * S.fund k b := by
    simpa [step, Matrix.mul_apply, ← Antecedent.factorial_smul_hasse, ← Nat.cast_smul_eq_nsmul F, Finset.smul_sum, Nat.factorial_ne_zero,
      -nsmul_eq_mul] using congr((i.factorial : F)⁻¹ • $(S.solves_fund.higher i) a b)
  have : X ^ (p ^ 2 - i) ∣ ∑ k, G i a k * Y k b - q ^ i * hasseDeriv i (Y a b) := by
    rw [← map_dvd_map O.subtype O.subtype_injective (monic_X_pow _), Polynomial.map_pow, map_X, ← dvd_coe]
    convert dvd_sub ((pow_dvd_pow _ (Nat.sub_le _ i)).trans (dvd_sum fun k (_ : k ∈ univ) => (dvd_trunc_sub (p ^ 2) (S.fund k b)).mul_left (step S i a k)))
      ((Antecedent.dvd_hasse (k := i) (dvd_trunc_sub (p ^ 2) (S.fund a b)) (Nat.sub_add_cancel (by nlinarith)).le).mul_left (S.q ^ i)) using 1
    simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, ← hasseDeriv_map, ← hq, ← hY, ← hG i hi]
    rw [← coeToPowerSeries.ringHom_apply, map_sub, map_sum]
    simp [mul_sub, e, Antecedent.hasse_coe]
  simpa [Matrix.mul_apply, hq, hG i hi, hY, Polynomial.map_sum, hasseDeriv_map] using Polynomial.map_dvd (residue O) this

theorem low_of_mul {x w' : ι → κ⸨X⸩} {w : ι → ι → κ⸨X⸩} {m n : ℤ} {c : ι} (h' : ∀ b, Low 0 (w' b))
    (h : ∀ a, Low n (x a * (∑ b, w a b * w' b - if a = c then single m 1 else 0))) (hx : ∀ b, Low n (∑ a, x a * w a b)) :
    Low (n - m) (x c) := by
  have := (Low.sum (t := univ) fun b _ => ((hx b).mul (h' b)).mono (add_zero n).ge).sub (.sum (t := univ) fun a _ => h a)
  simp only [mul_sub, sum_sub_distrib, Finset.mul_sum, Finset.sum_mul] at this
  rw [sum_comm] at this
  exact .cancel (y := single m 1) (by simpa [mul_assoc] using this) (by simp)

theorem Low.scale {n : ℤ} {x : κ⸨X⸩} (h : Low n x) (β : ℤ → κ) : Low n (scale β x) := fun k hk => by simp [h k hk]

theorem exists_approx (tame : S.Tame) (s : Option F) : ∃ (m : ℕ) (H H' : Matrix ι ι F⟦X⟧) (e : ι → ℚ),
    (∀ a c, ∑ b, (H a b : F⸨X⸩) * H' b c = if a = c then single (m : ℤ) 1 else 0) ∧
    ∀ b (w : ι → F⸨X⸩), (∀ a, Low (2 * m + 1) (w a - (H a b : F⸨X⸩))) → ∀ (h : ι → F[X]) ν, (∀ a, Van s ν (h a)) → ∀ i : ℕ,
      Low (i * ord s S.q + ν + m + 1) (∑ a, germ s (par s ^ i * divided S.q (step S) i h a) * w a -
        germ s (S.q ^ i) * scale (fun n => (descPochhammer F i).eval (sgn s * n + e b : F) / i.factorial) (∑ a, germ s (h a) * w a)) := by
  obtain ⟨H, e, det, col⟩ := exists_frame tame s
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible det PowerSeries.X_irreducible
  obtain ⟨H', inv⟩ : ∃ H' : Matrix ι ι F⟦X⟧, H * H' = (PowerSeries.X ^ m : F⟦X⟧) • 1 := ⟨u.1 • H.adjugate, by simp [Matrix.mul_adjugate, ← hu, smul_smul, mul_comm]⟩
  have inv (a c) : ∑ b, (H a b : F⸨X⸩) * H' b c = if a = c then single (m : ℤ) 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (ofPowerSeries ℤ F)] using congr(ofPowerSeries ℤ F ($inv a c))
  refine ⟨m, H, H', e, inv, fun b w hw h ν hν i => ?_⟩
  simp only [van_iff] at hν
  have Q := van_iff.1 (van_pow s S.q i)
  have z (c) : Low (i * ord s S.q + (ν + 0) - m) (germ s (par s ^ i * divided S.q (step S) i h c)) :=
    low_of_mul (x := fun c => germ s (par s ^ i * divided S.q (step S) i h c)) (w := fun a b => H a b) (fun b => low_coe (H' b c))
      (by simp [inv, low_zero]) fun b => by rw [(col b).divided]; exact Q.mul (.scale (.sum fun a _ => (hν a).mul (low_coe _)) _)
  convert Low.sub (n := i * ord s S.q + ν + m + 1) ((Low.sum (t := univ) fun a _ => (z a).mul (hw a)).mono (by omega))
    ((Q.mul ((Low.sum (t := univ) fun a _ => (hν a).mul (hw a)).scale
      fun n => (descPochhammer F i).eval (sgn s * n + e b : F) / i.factorial)).mono (by omega)) using 1
  simp only [mul_sub, sum_sub_distrib, map_sub, (col b).divided]; ring

theorem large_approx (u : F⟦X⟧) (k : ℕ) : ∀ᶠ O : ValuationSubring F in large F, ∃ w : O⸨X⸩, Low 0 w ∧ Low k (lmap O.subtype w - (u : F⸨X⸩)) := by
  filter_upwards [large_coeff (PowerSeries.trunc k u)] with O h
  obtain ⟨w, e⟩ := exists_lift h
  refine ⟨(w : O⟦X⟧), low_coe _, fun n hn => ?_⟩
  simp only [HahnSeries.coeff_sub, coeff_lmap, PowerSeries.coeff_coe, Polynomial.coeff_coe]
  split_ifs
  · simp
  · rw [← coeff_map, ← e, PowerSeries.coeff_trunc, ite_eq_left (by omega), sub_self]

theorem Low.map {R R' : Type} [CommRing R] [CommRing R'] {n : ℤ} {x : R⸨X⸩} (h : Low n x) (φ : R →+* R') : Low n (lmap φ x) :=
  fun k hk => by simp [h k hk]

theorem Low.reduce {O : ValuationSubring F} {n : ℤ} (x : O⸨X⸩) (h : Low n (lmap O.subtype x)) : Low n (lmap (residue O) x) :=
  .map (fun k hk => by simpa using h k hk) _

theorem lmap_scale {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (β : ℤ → R) (x : R⸨X⸩) :
    lmap φ (scale β x) = scale (fun n => φ (β n)) (lmap φ x) := by ext; simp

theorem Van.lift {O : ValuationSubring F} {s : Option O} {ν : ℤ} {f : (ResidueField O)[X]} (h : Van (s.map (residue O)) ν f) :
    ∃ g : O[X], g.map (residue O) = f ∧ Van (s.map O.subtype) ν (g.map O.subtype) := by
  cases s with
  | none =>
    obtain rfl | h := h
    · exact ⟨0, by simp [van_zero]⟩
    obtain ⟨g, e, d⟩ := exists_natDegree_eq_of_mem_lifts ((mem_lifts f).2 (map_surjective _ residue_surjective f))
    exact ⟨g, e, .inr (h.trans (by simpa [ord, ← d] using natDegree_map_le))⟩
  | some s =>
    obtain ⟨f, rfl⟩ := van_some.1 h
    obtain ⟨g, rfl⟩ := map_surjective _ residue_surjective f
    exact ⟨(X - .C s) ^ ν.toNat * g, by simp, van_some.2 (by simp)⟩

theorem low_eigen {x z w : ι → κ⸨X⸩} {Q L φ : κ⸨X⸩} {β : ℤ → κ} {μ : ℤ} (e : ∑ a, x a * w a = φ) (h0 : φ ≠ 0) (hQ : Low μ Q)
    (hw : ∀ a, Low 0 (w a)) (h : Low (μ + 1 + φ.order) (∑ a, z a * w a - Q * scale β φ))
    (hL : ∀ a, Low (μ + 1 + φ.order) (z a - L * x a)) : Low (μ + 1) (L - HahnSeries.C (β φ.order) * Q) := by
  have : Low (1 + φ.order) (scale β φ - HahnSeries.C (β φ.order) * φ) := fun k hk => by
    obtain rfl | c := (by omega : k = φ.order ∨ k < φ.order)
    · simp
    · simp [low_order φ k c]
  refine .cancel ?_ h0
  convert (h.add ((hQ.mul this).mono (by omega))).sub ((Low.sum (t := univ) fun a _ => (hL a).mul (hw a)).mono (by omega)) using 1
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum, e]; ring

def Exponents (q : κ[X]) (G : ℕ → Matrix ι ι κ[X]) (p N C : ℕ) (s : Option κ) : Prop :=
  ∀ (h : ι → κ[X]) (ν : ℤ), (∀ a, Van s ν (h a)) → (∃ a, ¬ Van s (ν + 1) (h a)) →
    ∃ (n : ℕ) (c : ℤ), |c| ≤ C ∧ (p : ℤ) ^ 2 ∣ N * (n - ord s (par s) * ν) - c ∧ ∀ i ≤ p, ∀ l : κ[X],
      (∀ a, Van s (i * ord s q + ν + C) (par s ^ i * (divided q G i h a - l * h a))) →
      Van s (i * ord s q + 1) (par s ^ i * l - n.choose i * q ^ i)

theorem large_exponents_at (flat : S.Flat) (tame : S.Tame) (s : Option F) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ C in atTop, ∀ᶠ O : ValuationSubring F in large F,
      Exponents (redP O S.q) (fun i => (step S i).map (redP O)) (ringChar (ResidueField O)) N.factorial C (s.map (red O)) := by
  obtain ⟨m, H, H', e, inv, approx⟩ := exists_approx tame s
  filter_upwards [eventually_all.2 fun b => eventually_ge_atTop (e b).den] with N hN
  have : ∀ b, ∃ c : ℤ, (c : F) = N.factorial * e b := fun b => by
    obtain ⟨k, h⟩ := Nat.dvd_factorial (e b).pos (hN b)
    exact ⟨(e b).num * k, by simp [h, Rat.cast_def]; field_simp⟩
  choose c hc using this
  have N0 := N.factorial_pos
  generalize N.factorial = N at *
  filter_upwards [eventually_gt_atTop m, eventually_all.2 fun b => eventually_ge_atTop ((c b).natAbs + N * m)] with C Cm Cc
  filter_upwards [large_prime, large_lt N, large_lift flat, large_mem (s.getD 0), large_ne_zero (coeff_germ_ne_zero s S.q_ne_zero),
    eventually_all.2 fun a => eventually_all.2 fun b => large_approx (H a b) (2 * m + 1),
    eventually_all.2 fun a => eventually_all.2 fun b => large_approx (H' a b) (2 * m + 1)] with O hp Np ⟨q, G, hq, hG⟩ hs lead hw hw' h ν hν ⟨a, ha⟩
  obtain ⟨s, rfl⟩ : ∃ t : Option O, t.map O.subtype = s := by cases s; exacts [⟨none, rfl⟩, ⟨some ⟨_, hs⟩, rfl⟩]
  rw [show (s.map O.subtype).map (red O) = s.map (residue O) by cases s <;> simp] at hν ha ⊢
  choose w w0 hw using hw
  choose w' w0' hw' using hw'
  obtain ⟨b, hb⟩ : ∃ b, ¬ Low (ν + (m + 1)) (∑ a, germ (s.map (residue O)) (h a) * lmap (residue O) (w a b)) := by
    by_contra! all
    refine ha (van_iff.2 ((low_of_mul (m := m) (c := a) (fun b => (w0' b a).map (residue O)) (fun k => (van_iff.1 (hν k)).mul ?_) all).mono (by omega)))
    have one {R : Type} [CommRing R] (φ : O →+* R) : lmap φ (if k = a then single (m : ℤ) 1 else 0) = if k = a then single (m : ℤ) 1 else 0 := by
      ext n; split_ifs <;> simp [HahnSeries.coeff_single]
    have := Low.reduce (n := m + 1) (∑ b, w k b * w' b a - if k = a then single (m : ℤ) 1 else 0)
    simp only [map_sub, map_sum, map_mul, one, ← inv, ← sum_sub_distrib] at this
    refine this (.sum fun b _ => ?_)
    convert Low.add (n := m + 1) ((((w0 k b).map O.subtype).mul (hw' b a)).mono (by omega)) (((hw k b).mul (low_coe (H' b a))).mono (by omega)) using 1
    ring
  generalize eφ : ∑ a, germ (s.map (residue O)) (h a) * lmap (residue O) (w a b) = φ at hb
  have φ0 : φ ≠ 0 := by rintro rfl; exact hb low_zero
  have lo := (low_iff φ0).1 (eφ ▸ Low.sum (t := univ) fun a _ => (van_iff.1 (hν a)).mul ((w0 a b).map (residue O)))
  rw [low_iff φ0] at hb
  choose! n hn β hβ res using fun k : ℤ => exists_choose O hp (Nat.not_dvd_of_pos_of_lt N0 Np) (N * (sgn s * k) + c b)
  refine ⟨n φ.order, c b + N * (sgn s * (φ.order - ν)), ?_, ?_, fun i hi l hl => ?_⟩
  · have : |sgn s * (φ.order - ν)| ≤ m := by cases s <;> simp [sgn, abs_le] <;> omega
    grw [abs_add_le, abs_mul, this, ← Cc b]; simp
  · convert hn φ.order using 1; rw [ord_par, sgn_map]; ring
  choose g eg hg using fun a => (hν a).lift
  have le : i * ord (s.map (residue O)) (redP O S.q) ≤ i * ord (s.map O.subtype) S.q := by
    refine mul_le_mul_of_nonneg_left (not_lt.1 fun c => lead ?_) i.cast_nonneg
    simpa only [hq, redP_map, ← lmap_germ, coeff_lmap, ValuationSubring.subtype_apply, red_coe] using van_iff.1 (van_ord _ _) _ c
  have key := Low.reduce (n := i * ord (s.map O.subtype) S.q + ν + m + 1)
    (∑ a, germ s (par s ^ i * divided q G i g a) * w a b - germ s (q ^ i) * scale (β · i) (∑ a, germ s (g a) * w a b))
  simp only [map_sub, map_sum (lmap _), (lmap _).map_mul, lmap_germ, lmap_scale, Polynomial.map_mul, Polynomial.map_pow, par_map,
    divided_map O.subtype fun k hk => hG k (hk.trans hi), ← hq, eg, eφ, ← redP_map q,
    divided_map (G := G) (G' := fun i => (step S i).map (redP O)) (i := i) (residue O) fun k hk a b => by simp [hG k (hk.trans hi)]] at key
  have key := key (by
    convert approx b _ (fun a => (hw a b).mono (by omega)) _ ν hg i using 6 with k
    refine (hβ k i hi).symm.trans ?_
    rw [sgn_map]; simp [hc, add_div, N0.ne'])
  have := low_eigen (L := germ (s.map (residue O)) (par (s.map (residue O)) ^ i * l)) eφ φ0 (van_iff.1 (van_pow (s.map (residue O)) (redP O S.q) i))
    (fun a => (w0 a b).map _) (key.mono (by omega)) fun a => by
      rw [← map_mul, ← map_sub, mul_assoc, ← mul_sub]; exact (van_iff.1 (hl a)).mono (by omega)
  simpa only [van_iff, res _ i hi, map_sub, map_mul, map_natCast] using this

theorem large_exponents (flat : S.Flat) (tame : S.Tame) : ∃ N C, 0 < N ∧ ∀ᶠ O : ValuationSubring F in large F,
    (redP O S.q).Splits ∧ ∀ s, (∀ a ∈ s, (redP O S.q).IsRoot a) →
      Exponents (redP O S.q) (fun i => (step S i).map (redP O)) (ringChar (ResidueField O)) N C s := by
  classical
  have := fun s (_ : s ∈ insertNone S.q.roots.toFinset) => large_exponents_at flat tame s
  simp only [← eventually_all_finset] at this
  obtain ⟨N, h⟩ := this.exists
  obtain ⟨C, h⟩ := h.exists
  refine ⟨_, C, N.factorial_pos, ?_⟩
  filter_upwards [h, large_coeff S.q, (eventually_all_finset S.q.roots.toFinset).2 fun x _ => large_mem x, large_reduced flat] with O h hq mem R
  obtain ⟨q, e⟩ := exists_lift hq
  have split : q.Splits := .of_splits_map_of_injective O.subtype_injective (e ▸ tame.1) fun a ha => ⟨⟨a, mem a (Multiset.mem_toFinset.2 (e ▸ ha))⟩, rfl⟩
  refine ⟨by simpa [e] using split.map (residue O), ?_⟩
  rintro (_ | s) hs
  · exact h none (by simp)
  have q0 : q.map (residue O) ≠ 0 := fun c => R.q_zero (by rw [e, redP_map, c, coeff_zero])
  have := (mem_roots q0).2 (by simpa only [e, redP_map] using hs s rfl)
  rw [split.roots_map_of_ne_zero q0] at this
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 this
  simpa using h (some (O.subtype t)) (some_mem_insertNone.2 (Multiset.mem_toFinset.2 ((mem_roots S.q_ne_zero).2 (e ▸ (isRoot_of_mem_roots ht).map))))

theorem eq_zero_of_van {s : Option κ} {i : ℕ} {c : κ} (hq : q ≠ 0) (h : Van s (i * ord s q + 1) (0 - .C c * q ^ i)) : c = 0 := by
  by_contra c0
  rw [zero_sub, ← neg_mul, ← C_neg, Van, ord_mul (by simpa) (pow_ne_zero _ hq), ord_pow hq, ord_C] at h
  simp [c0, hq] at h

theorem Exponents.dvd [CharP κ p] (hp : p.Prime) (hq : q ≠ 0) {s : Option κ} (H : Exponents q G p N C s) {h : ι → κ[X]} {ν : ℤ}
    (h0 : ∀ a, Van s ν (h a)) (h1 : ∃ a, ¬ Van s (ν + 1) (h a))
    (h2 : ∀ i, i = 1 ∨ i = p → ∀ a, Van s (i * ord s q + ν + C) (par s ^ i * divided q G i h a)) :
    ∃ c : ℤ, |c| ≤ C ∧ (p : ℤ) ^ 2 ∣ N * ν - c := by
  obtain ⟨n, c, hc, ⟨k, hk⟩, h⟩ := H h ν h0 h1
  obtain ⟨n, rfl⟩ := sq_dvd (κ := κ) (n := n) hp fun i hi => eq_zero_of_van (s := s) (i := i) hq <| by
    simpa using h i (by have := hp.pos; omega) 0 (by simpa using h2 i hi)
  rw [ord_par] at hk
  cases s <;> simp [sgn] at hk
  · exact ⟨c, hc, k - N * n, by linear_combination hk⟩
  · exact ⟨-c, by simpa, N * n - k, by linear_combination -hk⟩

end PCurvatureTheory.Zero.Expo
