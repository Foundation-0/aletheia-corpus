import Ising.Shared.Criticality.PlusStates.Pressure
import Ising.Shared.Criticality.MagnetizationGerm.Poly

/-!
# Low-temperature germ of the magnetization, part 6: the plus magnetization as a ratio

The plus-boundary magnetization `adcsPlusMag β M` of `cube M` is the ratio of the two integer
polynomials `magGermZp M`, `magGermZ M` at `u = e^{-4β}` (`magGerm_adcsPlusMag_eq`).

The plus state is the nearest-neighbour model on `cube M` in the boundary field
`β · adcsNExt (cube M) x`. This field is the one exerted by plus spins on the shell
`cube (M + 1) \ cube M` (`magGerm_sum_link_shell`), so for a set `S ⊆ cube M` of minus spins
the energy is, up to a constant, the free-boundary energy of `S` in `cube (M + 1)`
(`magGerm_energy_split`, `magGerm_energy_eq`), i.e. `β (|bonds| - 2 |∂S|)`
(`peierls_boltzmann_eq`); the weight is a constant times `(e^{-2β})^{|∂S|}`
(`magGerm_weight_eq`).
-/

open Finset
open scoped Polynomial

namespace Ising3D

/-- **Freezing the spins outside a sub-region.** For `Λ ⊆ Λ'` and a configuration `S ⊆ Λ` (all
the spins of `Λ' \ Λ` are `+`), the zero-field energy on `Λ'` is the energy on `Λ` in the field
exerted by the plus spins of `Λ' \ Λ`, plus the constant interaction energy of `Λ' \ Λ`. -/
theorem magGerm_energy_split {V : Type*} [DecidableEq V] {Λ Λ' : Finset V} (hsub : Λ ⊆ Λ')
    (J : V → V → ℝ) {S : Finset V} (hS : S ⊆ Λ) :
    siteField_energy Λ' J 0 S =
      siteField_energy Λ J (fun x ↦ ∑ y ∈ Λ' \ Λ, siteField_link J y x) S +
        ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ' \ Λ, J x y := by
  have hsp : ∀ y ∈ Λ' \ Λ, spin S y = 1 := fun y hy ↦
    siteField_spin_of_notMem fun h ↦ (Finset.mem_sdiff.1 hy).2 (hS h)
  have hinner : ∀ x, ∑ y ∈ Λ', J x y * (spin S x * spin S y) =
      ∑ y ∈ Λ' \ Λ, J x y * spin S x + ∑ y ∈ Λ, J x y * (spin S x * spin S y) := by
    intro x
    rw [← Finset.sum_sdiff hsub]
    congr 1
    exact Finset.sum_congr rfl fun y hy ↦ by rw [hsp y hy, mul_one]
  have hfield : ∑ x ∈ Λ, (∑ y ∈ Λ' \ Λ, siteField_link J y x) * spin S x =
      ∑ x ∈ Λ, ∑ y ∈ Λ' \ Λ, J x y * spin S x +
        ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ, J x y * spin S y := by
    rw [Finset.sum_comm (s := Λ' \ Λ) (t := Λ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [siteField_link]
    ring
  have h1 : ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ' \ Λ, J x y * spin S x =
      ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ' \ Λ, J x y :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsp x hx, mul_one]
  have h2 : ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ, J x y * (spin S x * spin S y) =
      ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ, J x y * spin S y :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsp x hx, one_mul]
  unfold siteField_energy
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hinner]
  rw [← Finset.sum_sdiff hsub, Finset.sum_add_distrib, Finset.sum_add_distrib, hfield, h1, h2]
  ring

/-- The boundary field of the plus state of `cube M` is the field exerted by plus spins on
the shell `cube (M + 1) \ cube M`: every neighbour of a site of `cube M` lies in
`cube (M + 1)`. -/
theorem magGerm_sum_link_shell (β : ℝ) {M : ℕ} {x : Site} (hx : x ∈ cube M) :
    ∑ y ∈ cube (M + 1) \ cube M, siteField_link (siteField_latticeCoupling β) y x =
      adcsPlusField β (cube M) x := by
  have hiff : ∀ y : Site,
      ((∃ d : Fin 3, x = y + unitVec d) ∨ ∃ d : Fin 3, y = x + unitVec d) ↔
        y ∈ bubbleNbrs x := by
    intro y
    rw [mem_bubbleNbrs]
    constructor
    · rintro (⟨d, h⟩ | ⟨d, h⟩)
      · exact ⟨d, Or.inr (by rw [h]; abel)⟩
      · exact ⟨d, Or.inl h⟩
    · rintro ⟨d, h | h⟩
      · exact Or.inr ⟨d, h⟩
      · exact Or.inl ⟨d, by rw [h]; abel⟩
  have hfilter : (cube (M + 1) \ cube M).filter (fun y ↦ y ∈ bubbleNbrs x) =
      bubbleNbrs x \ cube M := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨bubbleNbrs_subset_cube hx h.1, h.2⟩, h.1⟩⟩
  simp only [siteField_link_latticeCoupling, hiff]
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, adcsPlusField, adcsNExt,
    mul_comm]

/-- For a configuration `S ⊆ cube M`, the free-boundary energy in `cube (M + 1)` is the energy
of the plus state of `cube M` plus a constant. -/
theorem magGerm_energy_eq (β : ℝ) (M : ℕ) {S : Finset Site} (hS : S ⊆ cube M) :
    siteField_energy (cube (M + 1)) (siteField_latticeCoupling β) 0 S =
      siteField_energy (cube M) (siteField_latticeCoupling β) (adcsPlusField β (cube M)) S +
        ∑ x ∈ cube (M + 1) \ cube M, ∑ y ∈ cube (M + 1) \ cube M,
          siteField_latticeCoupling β x y := by
  rw [magGerm_energy_split (cube_subset_cube (Nat.le_succ M)) _ hS,
    siteField_energy_congr (cube M) _ (fun x hx ↦ magGerm_sum_link_shell β hx) S]

/-- **Weights of the plus state.** There is a constant `C > 0` such that the weight of every
configuration `S ⊆ cube M` in the plus state of `cube M` is `C (e^{-2β})^{|∂S|}`, where `∂S` is
the edge boundary of `S` inside `cube (M + 1)`. -/
theorem magGerm_weight_eq (β : ℝ) (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ S ⊆ cube M,
    siteField_weight (cube M) (siteField_latticeCoupling β) (adcsPlusField β (cube M)) S =
      C * Real.exp (-2 * β) ^ (peierlsCut (cube (M + 1)) S).card := by
  refine ⟨Real.exp (β * (bonds (cube (M + 1))).card -
    ∑ x ∈ cube (M + 1) \ cube M, ∑ y ∈ cube (M + 1) \ cube M,
      siteField_latticeCoupling β x y), Real.exp_pos _, fun S hS ↦ ?_⟩
  have h1 := siteField_latticeCoupling_weight (cube (M + 1)) β S
  rw [peierls_boltzmann_eq, siteField_weight, magGerm_energy_eq β M hS] at h1
  have h2 := Real.exp_injective h1
  have h3 : siteField_energy (cube M) (siteField_latticeCoupling β)
      (adcsPlusField β (cube M)) S =
      β * ((bonds (cube (M + 1))).card - 2 * (peierlsCut (cube (M + 1)) S).card) -
        ∑ x ∈ cube (M + 1) \ cube M, ∑ y ∈ cube (M + 1) \ cube M,
          siteField_latticeCoupling β x y := by
    linarith
  rw [siteField_weight, h3, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

/-- **The plus magnetization is a ratio of integer polynomials in `u = e^{-4β}`.** For every
real `β`, `adcsPlusMag β M = Zp_M(e^{-4β}) / Z_M(e^{-4β})` with `Z_M = magGermZ M` and
`Zp_M = magGermZp M`. -/
theorem magGerm_adcsPlusMag_eq (β : ℝ) (M : ℕ) :
    adcsPlusMag β M = ((magGermZp M).map (Int.castRingHom ℝ)).eval (Real.exp (-4 * β)) /
      ((magGermZ M).map (Int.castRingHom ℝ)).eval (Real.exp (-4 * β)) := by
  obtain ⟨C, hC, hw⟩ := magGerm_weight_eq β M
  have hexp : Real.exp (-4 * β) = Real.exp (-2 * β) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hnum : ∑ S ∈ (cube M).powerset, spin S 0 *
      siteField_weight (cube M) (siteField_latticeCoupling β) (adcsPlusField β (cube M)) S =
      C * ∑ S ∈ (cube M).powerset, (if (0 : Site) ∈ S then -1 else 1) *
        Real.exp (-2 * β) ^ (peierlsCut (cube (M + 1)) S).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hw S (Finset.mem_powerset.1 hS), spin]
    ring
  have hden : ∑ S ∈ (cube M).powerset,
      siteField_weight (cube M) (siteField_latticeCoupling β) (adcsPlusField β (cube M)) S =
      C * ∑ S ∈ (cube M).powerset,
        Real.exp (-2 * β) ^ (peierlsCut (cube (M + 1)) S).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ hw S (Finset.mem_powerset.1 hS)
  rw [hexp, magGermZ_eval_sq, magGermZp_eval_sq, adcsPlusMag_eq_siteField, siteField_mag,
    siteField_gibbs, siteField_sum, siteField_partition, hnum, hden, mul_div_mul_left _ _ hC.ne']

end Ising3D
