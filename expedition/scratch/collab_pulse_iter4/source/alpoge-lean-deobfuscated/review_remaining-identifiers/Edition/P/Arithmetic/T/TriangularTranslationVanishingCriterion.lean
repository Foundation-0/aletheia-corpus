/- Reading edition
Proves a vanishing criterion for polynomials in Witt coordinates whose translates by
bounded natural shifts have only heavy monomials, inducting along a key ordering of
variables with triangular substitution maps.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace TranslatedWittVanishing

private theorem witt_init_coeff_ite {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_tail_coeff_ite {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem add_coeff_eq_add_init_coeff {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with hDataZ
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, hDataZ, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_tail_coeff_ite, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      witt_tail_coeff_ite, witt_tail_coeff_ite]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, witt_init_coeff_ite]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [witt_init_coeff_ite]; simp only [hn, ↓reduceIte]

section PolynomialFields
variable {V K : Type} [Field K]

private theorem coeff_eq_zero_of_supported_not_mem {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (hWitness : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact hWitness (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem coeff_shifted_pow_mul_top {s : Set V} {v : V} (hWitness : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have hCoeffTerm : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeff_eq_zero_of_supported_not_mem hQ hWitness
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl hCoeffTerm, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end PolynomialFields

section MonomialSupport
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem subst_coeff_top_eq_lead {s : Set V} {v : V} (hWitness : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hSigmaX3 : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeff_shifted_pow_mul_top hWitness hSigmaX3 (hf b hb _) (hk b hb) hb']

private theorem map_supported_of_triangular (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end MonomialSupport

section Induction
variable {V K : Type} [Field K]

private theorem weight_add_single (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem eq_zero_of_triangular_weight_bounds (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases hFZero8 : f = 0
    · exact hFZero8
    obtain ⟨b, hNonneg6⟩ := ne_zero_iff.mp hFZero8
    have hbSupp : b ∈ f.support := mem_support_iff.mpr hNonneg6
    exact base f τ (by simpa using hf) (by have := (hb b hbSupp).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, hWitness⟩ := hex
    by_contra hFZero8
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, hWitness]
    set k := f.support.sup (fun b => b v) with hkDef2
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have hSigmaSub : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ hSigmaMem9 => by
      have := hG σ hSigmaMem9 v
      rwa [hWitness] at this
    have hMonoSupp : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans hWitness.symm))
      change key u < N + n
      omega
    have hSigmaPres : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ hSigmaMem9 P hP =>
      map_supported_of_triangular key σ (hG σ hSigmaMem9) (N + n) hP
    have hLeadSupp : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => hMonoSupp b (Finset.mem_filter.mp hb).1 _
    have hCoeffLead : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := subst_coeff_top_eq_lead (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => hMonoSupp b hb c) hk hb'
      simpa using this
    have hSuppZero : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeff_eq_zero_of_supported_not_mem hP hvs h)
    have hLeadNe : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hFZero8
      obtain ⟨bMax, hNonneg6, hSupEq⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := hCoeffLead (bMax.erase v) (Finsupp.erase_same)
      rw [h0, hkDef2, hSupEq, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp hNonneg6) (by simpa using h1)
    have hOmegaEq : ω' v = ω v := hω v (by omega)
    refine hLeadNe (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using hLeadSupp) ?_ ?_)
    · intro b' hb'
      have hAux := hSuppZero _ hLeadSupp b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, hCoeffLead b' hAux]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [weight_add_single, weight_add_single, hOmegaEq] at h1
      constructor
      · omega
      · omega
    · intro σ hSigmaMem9 c hc
      have hσ' := hSigmaPres σ hSigmaMem9 _ hLeadSupp
      have hSigmaAux := hSuppZero _ hσ' c hc
      have h1 := subst_coeff_top_eq_lead hvs σ (hSigmaSub σ hSigmaMem9) (fun b hb c => hSigmaPres σ hSigmaMem9 _ (hMonoSupp b hb c)) hk hSigmaAux
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ hSigmaMem9 _ hC
      rw [weight_add_single] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem natCast_coeff_zero2 {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem add_coeff_mem_subalgebra {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (hDataZ : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, hDataZ i⟩
  have hMapY : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have hMapZ : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← hMapY, ← hMapZ, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def zerothCoordIndex2 (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def wittNatTranslation (a : ι → ℕ) : (CoordPolynomial K fun _ : ι => m + 1) →ₐ[K] CoordPolynomial K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K l)

omit [Fact p.Prime] in
private theorem witt_variables_coeff3 (l : ι) (i : ℕ) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : CoordIndex fun _ : ι => m + 1) else 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem translate_X_eq_coeff (a : ι → ℕ) (u : CoordIndex fun _ : ι => m + 1) :
    wittNatTranslation (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K u.1.1).coeff u.1.2 := by
  simp only [wittNatTranslation, ev]
  exact aeval_X _ _

private theorem translate_X_sub_X_supported_lower (a : ι → ℕ) (u : CoordIndex fun _ : ι => m + 1) :
    wittNatTranslation (p := p) (K := K) a (X u) - X u ∈
      supported K {w : CoordIndex fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := translate_X_eq_coeff (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : CoordIndex fun _ : ι => m + 1 | w.1.2 < j}
  rw [add_coeff_eq_add_init_coeff]
  convert add_coeff_mem_subalgebra (supported K {w : CoordIndex fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)))
    (Z := WittVector.init j (wittVariables p _ K l)) ?_ ?_ j
    using 1
  · rw [witt_variables_coeff3, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (CoordPolynomial K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [witt_init_coeff_ite, witt_variables_coeff3]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : CoordIndex fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem translate_X_initial (a : ι → ℕ) (l : ι) :
    wittNatTranslation (p := p) (K := K) (m := m) a (X (zerothCoordIndex2 l)) = C (a l : K) + X (zerothCoordIndex2 l) := by
  rw [translate_X_eq_coeff]
  change ((a l : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) + wittVariables p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, natCast_coeff_zero2, witt_variables_coeff3,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def variableKey (v : CoordIndex fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem variableKey_injective : Function.Injective (variableKey (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [variableKey] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have hjEq : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst hjEq
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem level_zero_of_key_lt_card {v : CoordIndex fun _ : ι => m + 1}
    (h : variableKey v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [variableKey] at h
  omega

private theorem variableKey_lt_bound (v : CoordIndex fun _ : ι => m + 1) : variableKey v < card ι + card ι * m := by
  have hWitness : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ hWitness
  simp only [variableKey]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem initial_state_injective : Function.Injective (zerothCoordIndex2 (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : CoordIndex fun _ : ι => m + 1 => v.1.1) h
  simpa [zerothCoordIndex2] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_mapDomain_initial_eq_degree (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain zerothCoordIndex2 b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [zerothCoordIndex2, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def boundedPositiveTranslations (B : ℕ) : Set ((CoordPolynomial K fun _ : ι => m + 1) →ₐ[K] CoordPolynomial K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = wittNatTranslation (p := p) a}

private theorem initial_vars_vanishing_base (hWittVanish : ShiftedGridVanishingCriterion) {B d : ℕ} (hBLtP2 : B < p) (hB : 2 * card ι * d < B)
    (f : CoordPolynomial K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | variableKey w < card ι})
    (hτ : p ^ m < 2 * τ)
    (hIndexWeightEq : ∀ b ∈ f.support,
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (hOrdInjective : ∀ σ ∈ boundedPositiveTranslations (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (CoordIndex fun _ : ι => m + 1)) ⊆ Set.range (zerothCoordIndex2 (m := m)) := by
    intro w hw
    have hk : variableKey w < card ι := (mem_supported.mp hf) hw
    have h0 := level_zero_of_key_lt_card hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (zerothCoordIndex2 (m := m))
    (initial_state_injective (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have hCardA : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hBLtP2
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hBLtP2
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine hWittVanish K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (zerothCoordIndex2 (m := m)) b ∈ (rename (zerothCoordIndex2 (m := m)) g).support := by
      rw [support_rename_of_injective (initial_state_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hIndexWeightEq _ hb'
    rw [weight_mapDomain_initial_eq_degree] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [hCardA]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have hIndex : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using hIndex
    have hcomp : (wittNatTranslation (p := p) (K := K) (m := m) a').comp (rename (zerothCoordIndex2 (m := m))) =
        (rename (zerothCoordIndex2 (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, translate_X_initial,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (zerothCoordIndex2 (m := m)) b ∈
        (wittNatTranslation (p := p) (K := K) (m := m) a' (rename (zerothCoordIndex2 (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (initial_state_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := hOrdInjective _ ⟨a', ha', rfl⟩ _ hmem
    rwa [weight_mapDomain_initial_eq_degree] at this

end Main

end TranslatedWittVanishing

open TranslatedWittVanishing in
theorem translated_witt_vanishing : TranslatedWittVanishing := by
  intro hWittVanish p _ m B d K ι _ _ _ f hBLtP2 hB hf hOrdInjective
  classical
  refine eq_zero_of_triangular_weight_bounds (variableKey (ι := ι) (m := m)) variableKey_injective (card ι)
    (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : CoordIndex fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (boundedPositiveTranslations (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v hWitness
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [variableKey, h0, zero_mul, zero_add] at hWitness
      exact absurd hWitness (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (translate_X_sub_X_supported_lower a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change variableKey w < variableKey u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold variableKey
    omega
  · intro g τ hg hτ hIndexWeightEq hg'
    exact initial_vars_vanishing_base hWittVanish hBLtP2 hB g τ hg hτ hIndexWeightEq hg'
  · rw [mem_supported]
    intro w _
    exact variableKey_lt_bound w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact hOrdInjective a ha c hc

end ArithmeticCore.FixedDegree2
