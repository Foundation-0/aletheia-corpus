module
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Statements
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.JetCharts
public import AbcConjecture.Preliminaries.WittJets.LocalChart

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Forms.ChartFormFine
open MvPolynomial WittJetsTheory AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.JetChart

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def normVec (i : Fin s) : WittVector p (MvPolynomial (LogVar s m) L) :=
  vec p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def uVec : WittVector p (MvPolynomial (LogVar s m) L) :=
  vec p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def chartPoly (i₀ : Fin s) (e' : ℕ) (et : Fin s → ℕ) (v : Fin s × Fin m) : MvPolynomial (LogVar s m) L :=
  if v.1 = i₀ then (uVec p L * normVec p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (normVec p L v.1 * (normVec p L i₀ ^ e') ^ (p ^ m - et v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def doubleFil (w : σ → ℕ) : Fil (MvPolynomial σ R) where
  F r := weightLe w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ weightLe w (2 * 0)
    rw [mul_zero]
    exact (weightFil (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ weightLe w (2 * (x + y))
    rw [mul_add]
    exact (weightFil (R := R) w).mul ha hb

theorem mem_doubleFil (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (doubleFil (R := R) w).F r ↔ P ∈ weightLe w (2 * r) := Iff.rfl

theorem doubleFil_mono (w : σ → ℕ) : Monotone (doubleFil (R := R) w).F := fun _ _ h =>
  weightFil_mono (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem normVec_inR (i : Fin s) :
    InR (doubleFil (R := L) (logWeight p (s := s) (m := m))) 0 m (normVec p L i) := by
  intro j hj
  rw [mem_doubleFil]
  rcases j with _ | j
  · simp only [normVec, vec, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero]
    exact (weightFil (R := L) _).one
  · simp only [normVec, vec, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine weightFil_mono _ ?_ ((weightFil _).mul
      (fil_pow_mem (weightFil _) (X_mem_weightLe _ (Sum.inr i)) _) (X_mem_weightLe _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [logWeight, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem uVec_isobaric : ComponentsInFiltration (weightFil (R := L) (logWeight p (s := s) (m := m))) 1 m (uVec p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [uVec, vec, WittVector.coeff_mk]
    refine weightFil_mono _ (le_of_eq ?_) (X_mem_weightLe _ _)
    simp [logWeight]
  · simp only [uVec, vec, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine weightFil_mono _ (le_of_eq ?_) (X_mem_weightLe _ _)
    simp [logWeight]

theorem chartPoly_mem [CharP (MvPolynomial (LogVar s m) L) p] (i₀ : Fin s) (e' : ℕ) (et : Fin s → ℕ)
    (v : Fin s × Fin m) :
    chartPoly p L i₀ e' et v ∈ weightLe (logWeight p (s := s) (m := m)) ((3 * wW p v : ℕ) : ℤ) := by
  have hm2 := doubleFil_mono (R := L) (logWeight p (s := s) (m := m))
  have hε : InR (doubleFil (R := L) (logWeight p (s := s) (m := m))) 0 m (normVec p L i₀ ^ e') :=
    InR.pow hm2 (normVec_inR p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hv : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold chartPoly
  split_ifs with h
  · have hεI : ComponentsInFiltration (weightFil (R := L) (logWeight p (s := s) (m := m))) ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (normVec p L i₀ ^ e') := by
      intro j hj
      have h1 := InR.toI hm2 (fun j' hj' => hε j' (hj'.trans hk) :
        InR (doubleFil (R := L) (logWeight p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [mem_doubleFil] at h1
      refine weightFil_mono _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : ComponentsInFiltration (weightFil (R := L) (logWeight p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1) (uVec p L) :=
      fun j hj => uVec_isobaric p L j (hj.trans hk)
    refine weightFil_mono _ ?_ (ComponentsInFiltration.mul hu hεI ((v.2 : ℕ) + 1) le_rfl)
    simp only [wW]
    push_cast
    nlinarith [mul_nonneg hv hq]
  · have h1 := InR.mul hm2 (normVec_inR p L v.1) (InR.pow hm2 hε (p ^ m - et v.1)) ((v.2 : ℕ) + 1) hk
    rw [mem_doubleFil] at h1
    refine weightFil_mono _ ?_ h1
    simp only [wW]
    push_cast
    nlinarith [mul_nonneg hv hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem exists_inv_mod (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpm : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpm.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem weight_coordWeight_le {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (wD p i₀) b ≤ Finsupp.weight (wW p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold wD wW
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem weight_three_mul {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * wW p v) b = 3 * Finsupp.weight (wW p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem map_mem_weightLe {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weightLe w x) : map g P ∈ weightLe w x :=
  (mem_weightLe w).2 fun b hb => (mem_weightLe w).1 h b (support_map_subset g P hb)

theorem coeff_eq_of_truncate {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem truncate_vec {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (vec p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [vec, h0]
  · simp only [vec, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end AbcNumberFields.SharpDiscriminant.Forms.ChartFormFine

open MvPolynomial WittJetsTheory AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.JetChart AbcNumberFields.SharpDiscriminant.Forms.ChartFormFine in
theorem AbcNumberFields.SharpDiscriminant.Forms.chartFormFineOf : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    AbcNumberFields.SharpDiscriminant.Forms.ChartFormFineOf p K := by
  intro p _ K _ _
  unfold AbcNumberFields.SharpDiscriminant.Forms.ChartFormFineOf AbcNumberFields.SharpDiscriminant.Forms.ChartFormFine AbcNumberFields.SharpDiscriminant.Forms.ChartForm
  intro hNP hHom R _ _ s m W V q hqV hqW e i₀ N he hqN
  obtain ⟨hc1, hc2, hc3⟩ := AbcNumberFields.SharpDiscriminant.Aux.chartSubst p K s m R e i₀ q
  have hq'W : WeightedDegreeLe (wW p) W (chartZ p R m e i₀ q) := hc1 W hqW
  have hq'N : WeightedDegreeLe (wD p i₀) (min N W) (chartZ p R m e i₀ q) := fun b hb =>
    le_min (hqN b hb) ((weight_coordWeight_le p i₀ b).trans (hq'W b hb))
  obtain ⟨et, het⟩ : ∃ et : Fin s → ℕ, ∀ i, et i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', he'⟩ := exists_inv_mod p m (e i₀) he
  rw [← het] at he'
  haveI : CharP (MvPolynomial (LogVar s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (LogVar s m) R,
      ∀ v, G v = map (algebraMap K R) (chartPoly p K i₀ e' et v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (chartZ p R m e i₀ q).support, C ((chartZ p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : LogVar s m) ^ (min N W - Finsupp.weight (wD p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hterm : C ((chartZ p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : LogVar s m) ^ (min N W - Finsupp.weight (wD p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((chartZ p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : LogVar s m) ^ (min N W - Finsupp.weight (wD p i₀) b) *
            ∏ v ∈ b.support, chartPoly p K i₀ e' et v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [hterm, coeff_C_mul, coeff_map, mul_comm ((chartZ p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2 V hqV b)
  · rw [← mem_weightLe_iff_wLe]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have hGm : ∀ v, G v ∈ weightLe (logWeight p (s := s) (m := m)) ((3 * wW p v : ℕ) : ℤ) := fun v => by
      rw [hG]
      exact map_mem_weightLe (algebraMap K R) _ (chartPoly_mem p K i₀ e' et v)
    have hprod := prod_mem_weightLe (fun v => 3 * wW p v) (logWeight p (s := s) (m := m)) G hGm b
    have hX := fil_pow_mem (weightFil (R := R) (logWeight p (s := s) (m := m)))
      (X_mem_weightLe (R := R) (logWeight p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (wD p i₀) b)
    have h := (weightFil (R := R) _).mul ((weightFil (R := R) _).mul
      (C_mem_weightLe (logWeight p (s := s) (m := m)) ((chartZ p R m e i₀ q).coeff b)) hX) hprod
    refine weightFil_mono _ ?_ h
    have h2 := hq'W b hb
    have h3 : min N W - Finsupp.weight (wD p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : logWeight p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [logWeight]
    rw [weight_three_mul p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpm : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, et i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpm
      have h2 := Int.emod_nonneg (e i) hpm.ne'
      have h3 : ((et i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (LogVar s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (logVal p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teich_mul_coeff, pow_zero, pow_one, ht1]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [LocalAux.coeff0_pow, hn0, one_pow]
    have hU0 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teich_mul_coeff, pow_zero, pow_one, mul_comm, ha]
    have hz0 : logVal p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [logVal]
    have hTu : WittVector.truncate (m + 1) (WittVector.map φ (uVec p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [uVec, map_vec]
      refine truncate_vec p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [logVal]
      · rw [hφ]; simp [logVal]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (normVec p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [normVec, map_vec]
      refine truncate_vec p _ _ (n i) ?_ fun j => ?_
      · rw [hn0, map_one]
      · rw [hn, teich_mul_coeff, hφ]; simp [logVal]
    have hTchart : ∀ v : Fin s × Fin m, φ (chartPoly p K i₀ e' et v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - et v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold chartPoly
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate p ?_ hk
        simp only [map_mul, map_pow, hTu, hTn]
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (chartPoly p K i₀ e' et v)
        else φ (chartPoly p K i₀ e' et v) := ⟨_, fun _ => rfl⟩
    have hGv : ∀ v, eval₂ f.toRingHom (logVal p u u' t) (G v) = φ (chartPoly p K i₀ e' et v) := fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have hGy : ∀ v, logVal p (m := m) u u' t (Sum.inl (none, 0)) ^ wD p i₀ v * y v =
        eval₂ f.toRingHom (logVal p u u' t) (G v) := fun v => by
      rw [hGv, hz0, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, wD, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, wD, if_neg h, pow_zero, one_mul]
    have hH := hHom R A (Fin s × Fin m) (LogVar s m) f.toRingHom (wD p i₀) (min N W)
      (chartZ p R m e i₀ q) y G (logVal p u u' t) (Sum.inl (none, 0)) hq'N hGy
    rw [hz0] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c) (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (vec p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_vec p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hTchart, if_pos rfl, mul_assoc, teich_mul_coeff]
    have hVi : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (vec p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - et i')) := fun i' hi' => by
      refine truncate_vec p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0, LocalAux.coeff0_pow, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hTchart, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((vec p 1 fun j' => y (i₀, j')) ^ et i *
          (if i = i₀ then 1 else vec p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ et i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((vec p 1 fun j' => y (i₀, j')) ^ et i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ et i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * et i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul, map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ et i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [LocalAux.trunc_pow_mod (hn0 i₀) (e' * et i₀), he', ← LocalAux.trunc_pow_mod (hn0 i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = et i + (p ^ m - et i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1) ((vec p 1 fun j' => y (i₀, j')) ^ et i * vec p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ et i *
                (n i * (n i₀ ^ e') ^ (p ^ m - et i))) := by
              simp only [map_mul, map_pow, hV0, hVi i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ et i * n i *
                (n i₀ ^ e') ^ (et i + (p ^ m - et i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1)) ((WittVector.teichmuller p a * u) ^ et i * n i),
                pow_truncate hε0, mul_one]
    have hN := hNP A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teich_mul_coeff, WittVector.mul_coeff_zero, teich_mul_coeff, LocalAux.coeff0_pow, hU0] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by rw [teich_mul_coeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ et i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeff_eq_of_truncate p hT hk).symm
