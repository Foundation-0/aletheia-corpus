import Ising.PaperI.Arithmetic.LocalFields.WeierstrassTransfer

/-!
# `Q` is the minimal polynomial of `t` over the unramified subextension (audit LOp1, l.3182)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3182-3183: "pass
to the unramified subextension sharing the same residue field as the given extension […] over
this subextension the minimal polynomial `Q(T)` of `t` is Eisenstein."

With the notation of `CombQ2XWeierTransfer.lean` (`Φ : K₀⟦T⟧ ≃ O_E` an expansion homomorphism
at `t`, `Φ(W) = w`, `ψ(g) = Φ(g(W))`), the subextension is

`L₀ = Frac(ψ(K₀⟦w⟧)) ⊆ E` (`combQ2X_we_L0`), an intermediate field of `E/𝔽₂((w))`
(it contains `𝔽₂((w)) = Frac(𝔽₂⟦w⟧)` because `ψ` extends `𝔽₂⟦w⟧ → O_E`), the field
`K₀((w))`: its valuation ring `ψ(K₀⟦w⟧) ≅ K₀⟦w⟧` has uniformiser `w` and residue field
`K₀ ≅ O_E/P`.

Main statement: `combQ2X_we_minpoly`: for a monic `Q ∈ K₀⟦w⟧[T]` of degree `e` with
`Q(t) = 0`, `minpoly L₀ t = Q` (coefficients mapped into `L₀` by `ψ`).

## Proof
`Q` is monic and vanishes at `t`; if a monic `q ∈ L₀[T]` with `q(t) = 0` had degree `< e`,
clearing denominators (`combQ2X_we_clear`; every element of `L₀` is `ψ(a)/ψ(b)`) gives a
nonzero `R ∈ K₀⟦w⟧[T]` of the same degree with `R(t) = 0`, contradicting the minimality
`combQ2X_we_minimal` (independence of `1, t, …, t^{e-1}` over `K₀⟦w⟧`). Mathlib's
`minpoly.unique` concludes.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- The embedding `ψ : K₀⟦w⟧ → E` (the map `combQ2X_we_psi` followed by `O_E ⊆ E`). -/
def combQ2X_we_psiE (P : HeightOneSpectrum ↥(combRD_OE E))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E))
    (W : PowerSeries ↥(combQ2X_we_K E P)) (hW0 : constantCoeff W = 0) :
    PowerSeries ↥(combQ2X_we_K E P) →+* E :=
  (algebraMap ↥(combRD_OE E) E).comp (combQ2X_we_psi E P Φ W hW0)

/-- The subfield `Frac(ψ(K₀⟦w⟧))` of `E`. -/
def combQ2X_we_L0sub (P : HeightOneSpectrum ↥(combRD_OE E))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E))
    (W : PowerSeries ↥(combQ2X_we_K E P)) (hW0 : constantCoeff W = 0) : Subfield E :=
  Subfield.closure (Set.range (combQ2X_we_psiE E P Φ W hW0))

/-- `𝔽₂((w)) ⊆ Frac(ψ(K₀⟦w⟧))`. -/
theorem combQ2X_we_L0_base (P : HeightOneSpectrum ↥(combRD_OE E))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    {W : PowerSeries ↥(combQ2X_we_K E P)} (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww)
    (hW0 : constantCoeff W = 0) (f : 𝕃) :
    algebraMap 𝕃 E f ∈ combQ2X_we_L0sub E P Φ W hW0 := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective 𝕆 f
  have hmem : ∀ g : 𝕆, algebraMap 𝕃 E (algebraMap 𝕆 𝕃 g) ∈ combQ2X_we_L0sub E P Φ W hW0 := by
    intro g
    apply Subfield.subset_closure
    refine ⟨PowerSeries.map (combQ2X_we_prime E P) g, ?_⟩
    rw [combQ2X_we_psiE, RingHom.comp_apply, combQ2X_we_psi_base E P hW0 hW]
    exact IsScalarTower.algebraMap_apply 𝕆 𝕃 E g
  rw [map_div₀]
  exact Subfield.div_mem _ (hmem a) (hmem b)

/-- **The unramified subextension** `L₀ = K₀((w)) = Frac(ψ(K₀⟦w⟧))`, an intermediate field of
`E/𝔽₂((w))`. -/
def combQ2X_we_L0 (P : HeightOneSpectrum ↥(combRD_OE E))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E))
    (W : PowerSeries ↥(combQ2X_we_K E P)) (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww)
    (hW0 : constantCoeff W = 0) : IntermediateField 𝕃 E :=
  (combQ2X_we_L0sub E P Φ W hW0).toIntermediateField (combQ2X_we_L0_base E P hW hW0)

/-- `ψ` as a map `K₀⟦w⟧ → L₀` (the coefficients of `Q` read in `L₀`). -/
def combQ2X_we_psiL (P : HeightOneSpectrum ↥(combRD_OE E))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E))
    (W : PowerSeries ↥(combQ2X_we_K E P)) (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww)
    (hW0 : constantCoeff W = 0) :
    PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combQ2X_we_L0 E P Φ W hW hW0) :=
  (combQ2X_we_psiE E P Φ W hW0).codRestrict (combQ2X_we_L0 E P Φ W hW hW0)
    (fun g ↦ Subfield.subset_closure ⟨g, rfl⟩)

/-- `ψ` into `E` is injective. -/
theorem combQ2X_we_psiE_injective (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (hW0 : constantCoeff W = 0) :
    Function.Injective (combQ2X_we_psiE E P Φ W hW0) :=
  Subtype.val_injective.comp (combQ2X_we_psi_injective E P ht hΦ hW hW0)

/-- `Q(t)` in `E` is the coercion of `Q(t) ∈ O_E`. -/
theorem combQ2X_we_eval_psiE (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    {W : PowerSeries ↥(combQ2X_we_K E P)} (hW0 : constantCoeff W = 0)
    (R : Polynomial (PowerSeries ↥(combQ2X_we_K E P))) :
    R.eval₂ (combQ2X_we_psiE E P Φ W hW0) t =
      ((R.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) : ↥(combRD_OE E)) :
        E) := by
  change _ = algebraMap ↥(combRD_OE E) E _
  rw [Polynomial.hom_eval₂]
  rfl

/-- **Clearing denominators**: for `q ∈ L₀[T]` there are `D ∈ K₀⟦w⟧` with `ψ(D) ≠ 0` and
`R ∈ K₀⟦w⟧[T]` with `R = ψ(D) · q` (coefficients compared in `E`). -/
theorem combQ2X_we_clear (P : HeightOneSpectrum ↥(combRD_OE E))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    {W : PowerSeries ↥(combQ2X_we_K E P)} (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww)
    (hW0 : constantCoeff W = 0) (q : Polynomial ↥(combQ2X_we_L0 E P Φ W hW hW0)) :
    ∃ D : PowerSeries ↥(combQ2X_we_K E P), combQ2X_we_psiE E P Φ W hW0 D ≠ 0 ∧
      ∃ R : Polynomial (PowerSeries ↥(combQ2X_we_K E P)),
        R.map (combQ2X_we_psiE E P Φ W hW0) = Polynomial.C (combQ2X_we_psiE E P Φ W hW0 D) *
          q.map (algebraMap ↥(combQ2X_we_L0 E P Φ W hW hW0) E) := by
  set ψ := combQ2X_we_psiE E P Φ W hW0 with hψ
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D₁, hD₁, R₁, hR₁⟩ := hp
    obtain ⟨D₂, hD₂, R₂, hR₂⟩ := hq
    refine ⟨D₁ * D₂, by rw [map_mul]; exact mul_ne_zero hD₁ hD₂,
      Polynomial.C D₂ * R₁ + Polynomial.C D₁ * R₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, hR₁, hR₂, Polynomial.map_add, map_mul, Polynomial.C_mul]
    ring
  | monomial n c =>
    have hc : (c : E) ∈ Subfield.closure (Set.range ψ) := c.2
    rw [Subfield.mem_closure_iff] at hc
    obtain ⟨y, hy, z, hz, hyz⟩ := hc
    rw [← RingHom.coe_range, Subring.closure_eq] at hy hz
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    by_cases hb : ψ b = 0
    · refine ⟨1, by rw [map_one]; exact one_ne_zero, 0, ?_⟩
      have hc0 : (c : E) = 0 := by rw [← hyz, hb, div_zero]
      rw [Polynomial.map_zero, Polynomial.map_monomial]
      change 0 = _ * Polynomial.monomial n (c : E)
      rw [hc0, Polynomial.monomial_zero_right, mul_zero]
    · refine ⟨b, hb, Polynomial.monomial n a, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.C_mul_monomial]
      change _ = Polynomial.monomial n (ψ b * (c : E))
      rw [← hyz, mul_div_cancel₀ _ hb]

/-- **`Q` is the minimal polynomial of `t` over the unramified subextension** (l.3182): for a
monic `Q ∈ K₀⟦w⟧[T]` of degree `e` with `Q(t) = 0`, `minpoly L₀ t = Q` (coefficients mapped
into `L₀ = K₀((w))` by `ψ`). -/
theorem combQ2X_we_minpoly (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (hW0 : constantCoeff W = 0)
    (Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P))) (hQm : Q.Monic)
    (hQd : Q.natDegree = combRD_locE E P)
    (hQt : Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0) :
    minpoly (combQ2X_we_L0 E P Φ W hW hW0) t = Q.map (combQ2X_we_psiL E P Φ W hW hW0) := by
  have he := combQ2X_we_e_pos E P
  have hord := combQ2X_we_W_order E P ht hΦ hW
  set ψ := combQ2X_we_psiE E P Φ W hW0 with hψ
  set L := combQ2X_we_L0 E P Φ W hW hW0
  have hcomp : (algebraMap L E).comp (combQ2X_we_psiL E P Φ W hW hW0) = ψ := by
    ext g
    rfl
  have hinj := combQ2X_we_psiE_injective E P ht hΦ hW hW0
  have hLinj : Function.Injective (combQ2X_we_psiL E P Φ W hW hW0) := by
    intro a b h
    apply hinj
    have := congrArg (algebraMap L E) h
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hcomp] at this
  have hdeg : (Q.map (combQ2X_we_psiL E P Φ W hW hW0)).degree = combRD_locE E P := by
    rw [Polynomial.degree_map_eq_of_injective hLinj, Polynomial.degree_eq_natDegree hQm.ne_zero,
      hQd]
  symm
  refine minpoly.unique L t (hQm.map _) ?_ fun q hqm hqt ↦ ?_
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, combQ2X_we_eval_psiE E P ht hW0,
      hQt]
    rfl
  · rw [hdeg]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨D, hD, R, hR⟩ := combQ2X_we_clear E P hW hW0 q
    have hRdeg : R.degree = q.degree := by
      rw [← Polynomial.degree_map_eq_of_injective hinj, hR, Polynomial.degree_C_mul hD,
        Polynomial.degree_map_eq_of_injective (algebraMap L E).injective]
    have hRt : R.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 := by
      apply Subtype.val_injective
      rw [← combQ2X_we_eval_psiE E P ht hW0, ← Polynomial.eval_map, hR, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def, hqt, mul_zero]
      rfl
    have hR0 := combQ2X_we_minimal he hord R (hRdeg ▸ hlt)
      ((combQ2X_we_eval_zero_iff E P ht hΦ hW0 R).1 hRt)
    rw [hR0, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero,
      Polynomial.map_eq_zero_iff (algebraMap L E).injective] at hR
    rcases hR with h | h
    · exact hD h
    · exact hqm.ne_zero h

end

end Ising3D
