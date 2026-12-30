module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcNumberFields.V Polynomial

namespace BaseCover

section Algebra
variable {S : Type} [CommRing S]

theorem mul_eq_of_denom {d w b t β bf : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * bf) : d * β = bf :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem mul_eq_of_denom_pow {d w b t u Z c P : S} {K j : ℕ} (hjK : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem mul_eq_of_denom_pow' {d w b' bf t u Z c P : S} {K j : ℕ} (hjK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * bf) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * bf) * t * Z = d * w ^ (K - j) * b' * t * c * P) : bf * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination bf * h - (d * b' * bf * t * c * P * w ^ (K - j)) * hq + (d * b' * bf * t * c * P * u ^ j) * hK)

theorem eq_of_denom_pow {d w b t u Z g : S} {K e : ℕ} (heK : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w heK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem mul_inv_of_denom {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem pow_mul_pow_sub_one {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem pow_eq_mul_pow_add {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem sum_mul_pow_eq (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def incl (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def atVar (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (incl γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem evalAt_comp_incl {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (evalAt c x).comp (incl γ σ ν) = evalAt c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [evalAt, incl])
    (fun i => by rcases i with g | l <;> simp [evalAt, incl])

theorem evalAt_atVar {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    evalAt c x (atVar a) = (a.map (evalAt c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [atVar, hom_eval₂, evalAt_comp_incl, eval_map]
  congr 1
  simp [evalAt]

theorem evalRoot_C {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalRoot c x 0 (C a) = evalAt c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def derivAt : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := atVar (derivative 𝒜.W)

def expo : ℕ := 𝒜.W.natDegree + M + 1

def coeffNum (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * atVar (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    atVar 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def tauPoly : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) * X) τ

def tauNum : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((tauPoly 𝒜 τ).natDegree + 1),
    (tauPoly 𝒜 τ).coeff k * (derivAt 𝒜 ^ 𝒜.W.natDegree) ^ ((tauPoly 𝒜 τ).natDegree - k)

theorem evalAt_tauNum {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * evalAt c x (derivAt 𝒜) = 1) :
    evalAt c x (tauNum 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (tauPoly 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => evalAt c x (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * evalAt c x (derivAt 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := map_aeval_int (eval₂RingHom (evalAt c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc evalAt c x (tauNum 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (tauPoly 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((tauPoly 𝒜 τ).natDegree + 1),
          evalAt c x ((tauPoly 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [tauNum, map_sum]
        simp only [map_mul, map_pow]
        exact sum_mul_pow_eq _ _ _ _ hs
    _ = (tauPoly 𝒜 τ).eval₂ (evalAt c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [tauPoly, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def betaProd : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, atVar (𝒜.β f)

def denom : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  incl γ σ ν 𝒜.D * derivAt 𝒜 ^ expo 𝒜 M * betaProd 𝒜 * tauNum 𝒜 τ

def num (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => incl γ σ ν 𝒜.D * derivAt 𝒜 ^ (expo 𝒜 M - (𝒜.W.natDegree - j)) * betaProd 𝒜 * tauNum 𝒜 τ *
      coeffNum 𝒜 j
  | .inr (.inl (some i, j)) => derivAt 𝒜 ^ (expo 𝒜 M - j) * betaProd 𝒜 * tauNum 𝒜 τ *
      atVar (hasseDeriv j (𝒜.z f i)) * (-atVar 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => incl γ σ ν 𝒜.D * derivAt 𝒜 ^ (expo 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, atVar (𝒜.β g)) * tauNum 𝒜 τ *
      atVar (hasseDeriv j (𝒜.β f)) * (-atVar 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => incl γ σ ν 𝒜.D * derivAt 𝒜 ^ expo 𝒜 M * betaProd 𝒜 *
      (derivAt 𝒜 ^ 𝒜.W.natDegree) ^ (tauPoly 𝒜 τ).natDegree

def base : Cover γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := denom 𝒜 M τ
  W := X
  z f w := C (num 𝒜 M τ f w)
  β f := C (derivAt 𝒜 ^ expo 𝒜 M * betaProd 𝒜 * tauNum 𝒜 τ * atVar (𝒜.β f))
  monic := monic_X

theorem isBase : IsBase 𝒜 M τ (base 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (evalAt c x (denom 𝒜 M τ)) := hD
    simp only [denom, map_mul, map_pow] at hD'
    have hdwb := isUnit_of_mul_isUnit_left hD'
    have hdw := isUnit_of_mul_isUnit_left hdwb
    have hb := isUnit_of_mul_isUnit_right hdwb
    have hd := isUnit_of_mul_isUnit_left hdw
    have hw := (isUnit_pow_iff (by unfold expo; omega : expo 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right hdw)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have hev : ∀ a, (a.map (evalAt c (x ∘ Sum.map id some))).eval (x (.inr none)) = evalAt c x (atVar a) :=
      fun a => (evalAt_atVar c x a).symm
    have hχ : ∀ q, evalAt c (x ∘ Sum.map id some) q = evalAt c x (incl γ σ ν q) :=
      fun q => (RingHom.congr_fun (evalAt_comp_incl c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, hev]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (evalAt c x (atVar (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => atVar (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [hev]; exact hbf, fun β hβ => ?_, fun Z hZ => ?_⟩
    · have h : evalAt c x (denom 𝒜 M τ) * β =
          evalRoot c x 0 (C (derivAt 𝒜 ^ expo 𝒜 M * betaProd 𝒜 * tauNum 𝒜 τ * atVar (𝒜.β f))) := hβ
      rw [evalRoot_C] at h
      simp only [denom, map_mul, map_pow] at h
      rw [hχ, hev]
      exact mul_eq_of_denom hD' h
    have h : ∀ w, evalAt c x (denom 𝒜 M τ) * Z w = evalAt c x (num 𝒜 M τ f w) := fun w => by
      have h' : evalAt c x (denom 𝒜 M τ) * Z w = evalRoot c x 0 (C (num 𝒜 M τ f w)) := hZ w
      rwa [evalRoot_C] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = evalAt c x (coeffNum 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [num, denom, map_mul, map_pow] at hj
      exact eq_of_denom_pow (by unfold expo; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hjN := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, hev, coeffNum, map_mul, map_pow, map_neg, map_one]
      exact pow_mul_pow_sub_one (by omega)
    · have hjM := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [num, denom, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, hev, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mul_eq_of_denom_pow (by unfold expo; omega) hD' hu hj
    · have hjM := j.isLt
      have hsplit : evalAt c x (betaProd 𝒜) =
          evalAt c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, atVar (𝒜.β g)) *
            evalAt c x (atVar (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [betaProd, ← Finset.prod_erase_mul Finset.univ (fun g => atVar (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [num, denom, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2 := hD'
      rw [hsplit] at hD2
      simp only [hasseDeriv_map, hev]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mul_eq_of_denom_pow' (by unfold expo; omega) hD2 hu hj
    · have hj := h (.inr (.inr ()))
      simp only [num, denom, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          evalAt c x (tauNum 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (tauPoly 𝒜 τ).natDegree := by
        rw [evalAt_tauNum 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hjN := j.isLt
        rw [hY j, map_mul, map_pow]
        exact pow_eq_mul_pow_add hu (by omega)
      rw [hτ]
      exact mul_inv_of_denom hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show evalAt c x (denom 𝒜 M τ) ≠ 0
    have hw : evalAt c x (derivAt 𝒜) ≠ 0 := by
      rw [derivAt, evalAt_atVar, ← derivative_map]
      exact hW'
    have hWv : evalAt c x (atVar 𝒜.W) = 0 := by
      rw [evalAt_atVar]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * evalAt c x (derivAt 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1 : atVar (derivative 𝒜.W) = derivAt 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, evalAt c x (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hjN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * evalAt c x (derivAt 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [coeffNum, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(evalAt c x (derivAt 𝒜) * evalAt c x (derivAt 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [coeffNum, map_mul, map_pow, hWv, zero_pow h1, mul_zero, zero_mul]
    have ht : evalAt c x (tauNum 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := evalAt_tauNum 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => evalAt c x (coeffNum 𝒜 j * derivAt 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : evalAt c x (betaProd 𝒜) ≠ 0 := by
      rw [betaProd, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [evalAt_atVar]; exact hβ f
    have hd : evalAt c x (incl γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, evalAt_comp_incl]
      exact hD0
    simp only [denom, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end BaseCover

theorem baseExists : BaseExists := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨BaseCover.base 𝒜 M τ, BaseCover.isBase 𝒜 M τ⟩

end AbcNumberFields.V.Cover
