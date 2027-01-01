import Ising.PaperI.Arithmetic.LocalFields.Local

/-!
# The coefficient field of `E` (audit LOp1, l.3178-3183)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3178-3183: "After
an unramified extension of the coefficient field […] pass to the unramified subextension
sharing the same residue field as the given extension". For the field `E` of `lem:local` (a
finite separable extension of `𝕃 = 𝔽₂((w))` with valuation ring `O_E = combRD_OE E` and place
`P`) no extension is needed: `E` already contains a *coefficient field*, the Teichmüller set

`K₀ = {x ∈ E : x^q = x}`, `q = #(O_E/P)` (`combQ2X_we_K`),

a subfield of `E` contained in `O_E` that maps bijectively onto the residue field `O_E/P`
(`combQ2X_we_residue_bijective`). Every residue class has a unique representative in `K₀`
(`combQ2X_we_teich`, `combQ2X_we_teich_unique`).

## Proof
* `q = 2^f`, `f ≥ 1` (the residue field is finite of characteristic two), and `ȳ^q = ȳ`
  in the residue field (`combQ2X_we_residue`). `K₀` is a subfield since `x ↦ x^q` is a ring
  endomorphism in characteristic two.
* `K₀ ⊆ O_E` (roots of the monic `X^q - X`); a nonzero `x ∈ K₀` has `v(x) = 1`
  (`v(x)^q = v(x)` in `ℤᵐ⁰`), so distinct elements of `K₀` stay distinct modulo `P`.
* *Lifting.* For `y ∈ O_E` put `b = y^{q^e}`. Then `b^q - b = (y^q - y)^{q^e}` has valuation
  `≤ exp(-q^e) ≤ exp(-e) = v(w)`, so `b^q - b ∈ w O_E`, while the derivative of `X^q - X` is
  `-1`. Hensel's lemma for `O_E` along `w O_E` (the library's `combRD_locPlace_henselian`)
  gives a root `c` of `X^q - X` with `c ≡ b ≡ y (mod P)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Polynomial IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- The cardinality `q` of the residue field `O_E/P`. -/
def combQ2X_we_q (P : HeightOneSpectrum ↥(combRD_OE E)) : ℕ :=
  Nat.card (↥(combRD_OE E) ⧸ P.asIdeal)

/-- The residue field has `q = 2^f` elements (`f ≥ 1`), and `y^{q^n} ≡ y (mod P)` for every
`y ∈ O_E` and `n`. -/
theorem combQ2X_we_residue (P : HeightOneSpectrum ↥(combRD_OE E)) :
    (∃ f : ℕ, 0 < f ∧ combQ2X_we_q E P = 2 ^ f) ∧
      ∀ (y : ↥(combRD_OE E)) (n : ℕ), y ^ (combQ2X_we_q E P ^ n) - y ∈ P.asIdeal := by
  have : Finite (↥(combRD_OE E) ⧸ P.asIdeal) := combRD_locDiff_finite_residue E P
  have := P.isMaximal
  let _ : Field (↥(combRD_OE E) ⧸ P.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (↥(combRD_OE E) ⧸ P.asIdeal)
  have hq : combQ2X_we_q E P = Fintype.card (↥(combRD_OE E) ⧸ P.asIdeal) :=
    Nat.card_eq_fintype_card
  refine ⟨?_, fun y n ↦ ?_⟩
  · have h2 : (2 : ↥(combRD_OE E) ⧸ P.asIdeal) = 0 := by
      have h : (2 : ↥(combRD_OE E)) = 0 := Subtype.ext (by
        push_cast
        exact combRD_locPlace_two_eq_zero E)
      rw [← map_ofNat (Ideal.Quotient.mk P.asIdeal) 2, h, map_zero]
    have : CharP (↥(combRD_OE E) ⧸ P.asIdeal) 2 :=
      CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨f, -, hf⟩ := FiniteField.card (↥(combRD_OE E) ⧸ P.asIdeal) 2
    exact ⟨f, f.pos, by rw [hq, hf]⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hq, FiniteField.pow_card_pow,
      sub_self]

/-- `q ≥ 2`. -/
theorem combQ2X_we_two_le_q (P : HeightOneSpectrum ↥(combRD_OE E)) : 2 ≤ combQ2X_we_q E P := by
  obtain ⟨⟨f, hf, hq⟩, -⟩ := combQ2X_we_residue E P
  rw [hq]
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ f := Nat.pow_le_pow_right two_pos hf

/-- **The coefficient field** `K₀ = {x ∈ E : x^q = x}` (`q = #(O_E/P)`), the Teichmüller
representatives of the residue field (l.3182, "the unramified subextension sharing the same
residue field"). -/
def combQ2X_we_K (P : HeightOneSpectrum ↥(combRD_OE E)) : Subfield E where
  carrier := {x | x ^ combQ2X_we_q E P = x}
  mul_mem' {a b} ha hb := by
    change a ^ _ = a at ha
    change b ^ _ = b at hb
    change (a * b) ^ _ = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    obtain ⟨⟨f, -, hq⟩, -⟩ := combQ2X_we_residue E P
    have : CharP E 2 := combRD_locDiff_charP E
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change a ^ _ = a at ha
    change b ^ _ = b at hb
    change (a + b) ^ _ = a + b
    rw [hq] at ha hb ⊢
    rw [add_pow_char_pow, ha, hb]
  zero_mem' := by
    change (0 : E) ^ _ = 0
    exact zero_pow (by have := combQ2X_we_two_le_q E P; omega)
  neg_mem' {a} ha := by
    have : CharP E 2 := combRD_locDiff_charP E
    change (-a) ^ _ = -a
    rw [CharTwo.neg_eq]
    exact ha
  inv_mem' a ha := by
    change a ^ _ = a at ha
    change a⁻¹ ^ _ = a⁻¹
    rw [inv_pow, ha]

/-- Membership in the coefficient field: `x ∈ K₀ ↔ x^q = x`. -/
theorem combQ2X_we_mem_K (P : HeightOneSpectrum ↥(combRD_OE E)) (x : E) :
    x ∈ combQ2X_we_K E P ↔ x ^ combQ2X_we_q E P = x := Iff.rfl

/-- `K₀ ⊆ O_E`: elements of `K₀` are roots of the monic polynomial `X^q - X`. -/
theorem combQ2X_we_K_OE (P : HeightOneSpectrum ↥(combRD_OE E)) {x : E}
    (hx : x ∈ combQ2X_we_K E P) : x ∈ combRD_OE E := by
  have h2 := combQ2X_we_two_le_q E P
  rw [mem_integralClosure_iff]
  refine ⟨X ^ combQ2X_we_q E P - X, monic_X_pow_sub ?_, ?_⟩
  · rw [degree_X]
    exact_mod_cast (by omega : 1 < combQ2X_we_q E P)
  · rw [eval₂_sub, eval₂_X_pow, eval₂_X, (combQ2X_we_mem_K E P x).1 hx, sub_self]

/-- A nonzero element of `K₀` has valuation one (`v(x)^q = v(x)` in `ℤᵐ⁰`). -/
theorem combQ2X_we_K_val (P : HeightOneSpectrum ↥(combRD_OE E)) {x : E}
    (hx : x ∈ combQ2X_we_K E P) (hx0 : x ≠ 0) : P.valuation E x = 1 := by
  have h2 := combQ2X_we_two_le_q E P
  have h := congrArg (P.valuation E) ((combQ2X_we_mem_K E P x).1 hx)
  have hv : P.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  rw [map_pow, ← WithZero.exp_log hv, ← WithZero.exp_nsmul, WithZero.exp_inj,
    nsmul_eq_mul] at h
  rw [← WithZero.exp_log hv, ← WithZero.exp_zero, WithZero.exp_inj]
  have h3 : ((combQ2X_we_q E P : ℤ) - 1) * (P.valuation E x).log = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : (2 : ℤ) ≤ combQ2X_we_q E P := by exact_mod_cast h2
    linarith
  · exact h4

/-- The inclusion `ι : K₀ → O_E` of the coefficient field. -/
def combQ2X_we_iota (P : HeightOneSpectrum ↥(combRD_OE E)) :
    ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E) where
  toFun c := ⟨c, combQ2X_we_K_OE E P c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `ι c` is `c` as an element of `E`. -/
theorem combQ2X_we_iota_coe (P : HeightOneSpectrum ↥(combRD_OE E)) (c : ↥(combQ2X_we_K E P)) :
    ((combQ2X_we_iota E P c : ↥(combRD_OE E)) : E) = c := rfl

/-- A nonzero element of `K₀` is a unit of `O_E`: `v(ι c) = 1`. -/
theorem combQ2X_we_iota_val (P : HeightOneSpectrum ↥(combRD_OE E)) {c : ↥(combQ2X_we_K E P)}
    (hc : c ≠ 0) : P.intValuation (combQ2X_we_iota E P c) = 1 := by
  rw [combRD_locDiff_intVal, combQ2X_we_iota_coe]
  exact combQ2X_we_K_val E P c.2 (fun h ↦ hc (Subtype.ext h))

/-- **Teichmüller lifts** (existence): every `y ∈ O_E` is congruent modulo `P` to an element
of the coefficient field `K₀` (Hensel's lemma for `X^q - X` along `w O_E`). -/
theorem combQ2X_we_teich (P : HeightOneSpectrum ↥(combRD_OE E)) (y : ↥(combRD_OE E)) :
    ∃ c : ↥(combQ2X_we_K E P), y - combQ2X_we_iota E P c ∈ P.asIdeal := by
  obtain ⟨⟨f, hf, hq⟩, hres⟩ := combQ2X_we_residue E P
  have h2q := combQ2X_we_two_le_q E P
  set q := combQ2X_we_q E P with hqdef
  set e := combRD_locE E P with hedef
  have : CharP E 2 := combRD_locDiff_charP E
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set I := (IsLocalRing.maximalIdeal 𝕆).map (algebraMap 𝕆 ↥(combRD_OE E)) with hI
  have hH := combRD_locPlace_henselian E
  set w : ↥(combRD_OE E) := algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X with hw
  -- `b^q - b = (y^q - y)^{q^e}` for `b = y^{q^e}` (Frobenius)
  have hfrob : (y ^ (q ^ e)) ^ q - y ^ (q ^ e) = (y ^ q - y) ^ (q ^ e) := by
    apply Subtype.ext
    push_cast
    rw [hq, ← pow_mul 2 f e, sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hvq : P.intValuation (y ^ q - y) ≤ WithZero.exp (-1) := by
    apply combRD_locDiff_le_of_mem E P
    simpa using hres y 1
  have hw0 : w ≠ 0 := by
    intro h
    have := combRD_locDiff_intVal_X E P
    rw [← hw, h, map_zero] at this
    exact (pow_ne_zero _ WithZero.exp_ne_zero) this.symm
  have hle : P.intValuation ((y ^ (q ^ e)) ^ q - y ^ (q ^ e)) ≤ P.intValuation w := by
    rw [hfrob, map_pow, hw, combRD_locDiff_intVal_X]
    calc P.intValuation (y ^ q - y) ^ (q ^ e) ≤ WithZero.exp (-1) ^ (q ^ e) :=
          pow_le_pow_left' hvq _
      _ ≤ WithZero.exp (-1) ^ e := by
          apply pow_le_pow_right_of_le_one' (WithZero.exp_le_one_iff.2 (by norm_num))
          exact (Nat.lt_pow_self (by omega)).le
  obtain ⟨z, hz⟩ := combRD_locDiff_dvd_of_val E P hw0 hle
  have hwI : w ∈ I := Ideal.mem_map_of_mem _ (by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _)
  have hqO : (q : ↥(combRD_OE E)) = 0 := Subtype.ext (by
    push_cast
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_pow hf.ne'])
  obtain ⟨c, hc, hcb⟩ := HenselianRing.is_henselian (I := I) (X ^ q - X)
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < q))) (y ^ (q ^ e))
    (by
      rw [eval_sub, eval_pow, eval_X, hz]
      exact I.mul_mem_right _ hwI)
    (by
      have hd : eval (y ^ (q ^ e)) (derivative (X ^ q - X : (↥(combRD_OE E))[X])) = -1 := by
        rw [derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul, eval_C, hqO,
          zero_mul, eval_one, zero_sub]
      rw [hd]
      exact (isUnit_one (M := ↥(combRD_OE E))).neg.map (Ideal.Quotient.mk I))
  have hcq : c ^ q = c := by
    have := hc.eq_zero
    rw [eval_sub, eval_pow, eval_X, sub_eq_zero] at this
    exact this
  have hcK : (c : E) ∈ combQ2X_we_K E P := by
    rw [combQ2X_we_mem_K]
    exact_mod_cast congrArg Subtype.val hcq
  refine ⟨⟨c, hcK⟩, ?_⟩
  have hIP : I ≤ P.asIdeal := Ideal.map_le_iff_le_comap.2 (combRD_locPlace_under P).ge
  have hc' : combQ2X_we_iota E P ⟨c, hcK⟩ = c := rfl
  rw [hc']
  have h1 : y - c = -(y ^ (q ^ e) - y) - (c - y ^ (q ^ e)) := by ring
  rw [h1]
  exact sub_mem (neg_mem (hres y e)) (hIP hcb)

/-- **Teichmüller lifts** (uniqueness): two elements of `K₀` congruent modulo `P` are equal. -/
theorem combQ2X_we_teich_unique (P : HeightOneSpectrum ↥(combRD_OE E))
    {c c' : ↥(combQ2X_we_K E P)}
    (h : combQ2X_we_iota E P c - combQ2X_we_iota E P c' ∈ P.asIdeal) : c = c' := by
  by_contra hne
  have hne' : c - c' ≠ 0 := sub_ne_zero.2 hne
  have hv := combQ2X_we_iota_val E P hne'
  rw [map_sub] at hv
  have := (P.intValuation_lt_one_iff_mem _).2 h
  rw [hv] at this
  exact lt_irrefl _ this

/-- **`K₀` is a copy of the residue field**: `K₀ → O_E → O_E/P` is bijective (so the
subextension with coefficient field `K₀` shares the residue field of `E`). -/
theorem combQ2X_we_residue_bijective (P : HeightOneSpectrum ↥(combRD_OE E)) :
    Function.Bijective ((Ideal.Quotient.mk P.asIdeal).comp (combQ2X_we_iota E P)) := by
  refine ⟨fun c c' h ↦ combQ2X_we_teich_unique E P ?_, fun z ↦ ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq] at h
    exact h
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := combQ2X_we_teich E P y
    refine ⟨c, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    rw [← neg_sub]
    exact neg_mem hc

/-- Every element of `K₀` is a square in `E` (`c = (c^{q/2})^2`, `q` even). -/
theorem combQ2X_we_K_sq (P : HeightOneSpectrum ↥(combRD_OE E)) {c : E}
    (hc : c ∈ combQ2X_we_K E P) : ∃ d : E, c = d ^ 2 := by
  obtain ⟨⟨f, hf, hq⟩, -⟩ := combQ2X_we_residue E P
  refine ⟨c ^ (2 ^ (f - 1)), ?_⟩
  rw [← pow_mul]
  have he : 2 ^ (f - 1) * 2 = combQ2X_we_q E P := by
    rw [hq, ← pow_succ]
    congr 1
    omega
  rw [he]
  exact ((combQ2X_we_mem_K E P c).1 hc).symm

end

end Ising3D
