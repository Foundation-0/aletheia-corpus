import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.DerivationWords
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.FlowsAlongLines
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Curves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def restrictFreeOfInitialVars (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem seriesRestriction_zero (f : MvPowerSeries (Fin m) ℂ) : restrictFreeOfInitialVars f 0 = f := by
  funext d
  simp [restrictFreeOfInitialVars]

theorem restrict_top_eq_zero (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ mS m) : restrictFreeOfInitialVars f m = 0 := by
  funext d
  simp only [restrictFreeOfInitialVars]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [mS, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem X_dvd_seriesRestriction_sub (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ restrictFreeOfInitialVars f j - restrictFreeOfInitialVars f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [restrictFreeOfInitialVars]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem coeff_single_X_mul (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem decomp (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ mS m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => X_dvd_seriesRestriction_sub f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (restrictFreeOfInitialVars f j - restrictFreeOfInitialVars f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => restrictFreeOfInitialVars f j - restrictFreeOfInitialVars f (j + 1)) m,
      Finset.sum_range_sub', seriesRestriction_zero, restrict_top_eq_zero f hf, sub_zero]
  · rw [← coeff_single_X_mul, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [restrictFreeOfInitialVars]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem X_mem_seriesMaximalIdeal (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ mS m := by
  simp [mS, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem mem_seriesMaximalIdeal_sq (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ mS m)
    (hlin : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ mS m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := decomp f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (X_mem_seriesMaximalIdeal j) ?_
  simp only [mS, RingHom.mem_ker]
  rw [hq j, hlin j]

theorem le_sup_pow (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : mS m ≤ H ⊔ mS m ^ 2) :
    ∀ k : ℕ, mS m ≤ H ⊔ mS m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc mS m ≤ H ⊔ mS m ^ 2 := h2
      _ = H ⊔ mS m * mS m := by rw [pow_two]
      _ ≤ H ⊔ mS m * (H ⊔ mS m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (mS m * H ⊔ mS m * mS m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ mS m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem sup_pow_le (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem span_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have e3 : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [e3]
  have e4 : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e4, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : Lat l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem foldr_zero (L : List (Fin m)) (b : Pol) :
    (L.foldr (fun j g => (⇑(Λ.dv (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem foldr_single (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : Pol) :
    (L.foldr (fun j g => (⇑(Λ.dv (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.dv (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases hkL : k ∈ L
      · rw [if_pos hkL, if_pos (List.mem_cons_of_mem _ hkL)]
      · rw [if_neg hkL, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact hkL hk

theorem const_ExpAt (w : Fin 4 → ℂ) (b : Pol) :
    MvPowerSeries.constantCoeff (ExpAt Λ u w b) = MvPolynomial.aeval (Λ.psi w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [ExpAt, derivationTaylorSeries₂, derivationWord, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldr_zero]
  simp

theorem lin_ExpAt (w : Fin 4 → ℂ) (b : Pol) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (ExpAt Λ u w b) =
      MvPolynomial.aeval (Λ.psi w) (Λ.dv (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [ExpAt, derivationTaylorSeries₂, derivationWord, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldr_single Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem ExpAt_mul_pow (w : Fin 4 → ℂ) (a b : Pol) (c : ℕ) :
    ExpAt Λ u w (a * b ^ c) = ExpAt Λ u w a * ExpAt Λ u w b ^ c := by
  show CommutingDerivationTaylor.expHom _ _ (a * b ^ c) =
    CommutingDerivationTaylor.expHom _ _ a * CommutingDerivationTaylor.expHom _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : Lat l)

theorem psi_castAdd (z : Fin 4 → ℂ) (i : Fin 4) : Λ.psi z (Fin.castAdd 4 i) = Λ.xz i (z i) := by
  unfold Lat.psi
  exact Fin.addCases_left _

theorem psi_natAdd (z : Fin 4 → ℂ) (i : Fin 4) : Λ.psi z (Fin.natAdd 4 i) = Λ.yz i (z i) := by
  unfold Lat.psi
  exact Fin.addCases_right _

theorem xz_add_mem (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.blk i).lattice) :
    Λ.xz i (x + t) = Λ.xz i x := by
  simp only [Lat.xz]
  rw [PeriodPair.weierstrassP_add_coe (Λ.blk i) x ⟨t, ht⟩]

theorem parity (hinj : WeierstrassPairInjective) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def AvoidedTranslates (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal Pol) {J : Finset (Fin 4)} (h : IsCompl (cS J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem mem_lattice_of_mem_tset (hV0 : ∀ (i : Fin 4) (c : ℂ), xv i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = g) (hG : Gen Λ p J Γ p1) (hla : la ∈ Λ.Lam)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ AvoidedTranslates (la - γ) γ p1 Γ i)
    (hφ : xv i - MvPolynomial.C (Λ.xz i t) ∈ p) : t ∈ (Λ.blk i).lattice := by
  have hw := hV0 i _ hφ
  have hlat : ∀ g ∈ Γ, g i ∈ (Λ.blk i).lattice := by
    intro g hg
    obtain ⟨la', hla', rfl⟩ := hΓ g hg
    have h0 := hw _ (proj_spec h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact hla' i (Set.mem_univ i)
  have hv0 : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (proj_spec h la).2)
  have hγL : γ i ∈ (Λ.blk i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at hv0
    rw [← hv0]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [AvoidedTranslates, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [hv0, neg_zero]
    exact (Λ.blk i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, xz_add_mem Λ i _ _ hγL]
    · rw [hp1 hi, add_zero]
      exact hγL
  · exact (Λ.blk i).lattice.sub_mem hγL (hlat g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, xz_add_mem Λ i _ _ ((Λ.blk i).lattice.add_mem hγL (hlat g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.blk i).lattice.add_mem hγL (hlat g hg)

open Classical in
def fac (i : Fin 4) (t : ℂ) : Pol :=
  if xv i - MvPolynomial.C (Λ.xz i t) ∈ p then 1 else xv i - MvPolynomial.C (Λ.xz i t)

def eP : Pol := ∏ i : Fin 4, ∏ t ∈ AvoidedTranslates (la - γ) γ p1 Γ i, fac Λ p i t

theorem eP_not_mem_prime [p.IsPrime] : eP Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold fac at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem avoid (hV0 : ∀ (i : Fin 4) (c : ℂ), xv i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = g) (hG : Gen Λ p J Γ p1) (hla : la ∈ Λ.Lam)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (eP Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.blk i).lattice)
    (hx : ∀ i, Λ.xz i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ AvoidedTranslates (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.blk i).lattice := by
  intro i t ht hmem
  unfold eP at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold fac at h2
  split_ifs at h2 with hφ
  · have htL := mem_lattice_of_mem_tset Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.blk i).lattice.add_mem hmem htL
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.xz i (z' i) = Λ.xz i t := by
      have := xz_add_mem Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [xv, ← hx i, e1]

theorem lift (hon : WeierstrassPairSurjective) (hcurv : productCurveIdeal Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.blk i).lattice) ∧ Λ.psi z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.blk i).lattice ∧
      PeriodPair.weierstrassP (Λ.blk i) z = P (Fin.castAdd 4 i) + a2 l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.blk i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (hcurv (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, yv, xv, MvPolynomial.aeval_X, Lat.fc, shiftedWeierstrassCubic, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.blk i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [psi_castAdd]
    simp only [Lat.xz, (hz' i).2.1]
    ring
  · rw [psi_natAdd]
    simp only [Lat.yz, (hz' i).2.2]
    ring

theorem not_mem_add_mem {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem points (hZ1t : Z1t) (hinj : WeierstrassPairInjective) (hon : WeierstrassPairSurjective)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), xv i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = g) (hG : Gen Λ p J Γ p1) (hcurv : productCurveIdeal Λ ≤ p)
    (hla : la ∈ Λ.Lam) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (he' : MvPolynomial.aeval P (eP Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, Adm Λ p J Γ p1 z ∧ Λ.psi (z + γ) = P := by
  obtain ⟨z', hz'L, hψ⟩ := lift Λ p hon hcurv P hP
  have hx : ∀ i, Λ.xz i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, psi_castAdd]
  have hav := avoid Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P he' z' hz'L hx
  have hvV : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (proj_spec h la).2
  have hlaL : ∀ i, la i ∈ (Λ.blk i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ AvoidedTranslates (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have m2 : ∀ i, γ i + p1 i ∈ AvoidedTranslates (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ AvoidedTranslates (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have m4 : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ AvoidedTranslates (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have hfin1 : IsOffLattices Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have hz'Z : z' ∈ FiniteZeroSet Λ p := ⟨hz'L, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have hzv := hZ1t l Λ p z' (la - γ) hz'Z hvV hfin1
  have ez : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : IsOffLattices Λ (z' - γ) := by
    intro i hi
    apply hfin1 i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.blk i).lattice.add_mem hi (hlaL i)
  have hfp : IsOffLattices Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (m2 i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [ez, psi_add_lam Λ _ _ (Λ.Lam.neg_mem hla)]
    exact hzv.2 b hb
  · intro i hi
    apply hav i _ (m3 i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.blk i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.blk i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.blk i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.blk i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.blk i) (p1 i + g i) := by
      simp only [Lat.xz] at heq
      linear_combination -heq
    rcases parity hinj (Λ.blk i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (m4 i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (m3 i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem mem_prime_of_aeval_vanish (hZ1t : Z1t) (hinj : WeierstrassPairInjective) (hon : WeierstrassPairSurjective) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), xv i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = g) (hG : Gen Λ p J Γ p1) (hcurv : productCurveIdeal Λ ≤ p)
    (hla : la ∈ Λ.Lam) (hγ : proj h la = γ) (e : Pol) (he : e ∉ p) (q : Pol)
    (hq : ∀ z, Adm Λ p J Γ p1 z → MvPolynomial.aeval (Λ.psi (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.psi (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * eP Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (eP Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := points Λ p h Γ p1 γ la hZ1t hinj hon hV0 hΓ hG hcurv hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.psi (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (eP_not_mem_prime Λ p Γ p1 γ la)
  · exact h1

theorem dv_sum_smul_apply {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : Pol) (s : Finset (Fin m)) :
    Λ.dv (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.dv (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.directionalDerivation_zero₃]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.directionalDerivation_add₃, Derivation.add_apply, Z.directionalDerivation_smul₂,
      Derivation.smul_apply, ih]

end Points

end

end IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

theorem maxIdealPowLeTranslateIdealSupPow_holds : Z.MaxIdealPowLeTranslateIdealSupPow := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime hcurv hIr he hep _ hm hu hli hΓ hG γ hγΓ k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ hγΓ
  have hV0 := Z1c_holds hinj l Λ p hprime hcurv
  have hc : 1 ≤ c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    subst hc0'
    apply he
    apply hIr
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := mem_prime_of_aeval_vanish Λ p h Γ p1 γ la Z1t_holds hinj hon hV0 hΓ hG hcurv hla hγ e he
  let Slin : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ Adm Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.psi (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.psi (z + γ)) (Λ.dv (u j) b)}
  have hspan : Submodule.span ℂ Slin = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have hv'cS : (∑ j, cc j • u j) ∈ cS J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have hv'V : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz hez => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.psi (z + γ)) (Λ.dv (u j) b)) ∈ Slin :=
        ⟨b, z, hb, hz, hez, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.psi (z + γ)) (Λ.dv (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [hfmap] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [dv_sum_smul_apply, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have hv'0 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ hv'cS hv'V
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc hv'0
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ Slin
  have : Finite B := hBli.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := hBli.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose bb zz hbb hzz hez hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => ExpAt Λ u (zz x + γ) (bb x)
  have hh0 : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [const_ExpAt]
    have := zero_at_shift Λ Z1t_holds p h (zz x) la hla (hzz x).1
      (by rw [hγ]; exact ((hzz x).2.2 γ hγΓ).1) (bb x) (hbb x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : mS m ≤ H ⊔ mS m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := decomp f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have hej : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, hBspan, hspan]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hej
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ mS m ^ 2 := by
      refine mem_seriesMaximalIdeal_sq _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, lin_ExpAt, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := le_sup_pow H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ translateExpIdeal Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : ExpAt Λ u (zz x + γ) (e * bb x ^ c) ∈ translateExpIdeal Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨zz x, e * bb x ^ c, hzz x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (hbb x) c)),
        rfl⟩
    rw [ExpAt_mul_pow] at hmem
    have hu' : IsUnit (ExpAt Λ u (zz x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, const_ExpAt]
      exact Ne.isUnit (hez x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc mS m ^ (4 * c) ≤ (H ⊔ mS m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ mS m ^ k := sup_pow_le H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ mS m ^ k := by
      refine sup_le_sup_right (span_pow_le hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ translateExpIdeal Λ F n p J Γ p1 u γ ⊔ mS m ^ k := sup_le_sup_right hgen _

end IsogenyEstimate.TranscendenceArgument
