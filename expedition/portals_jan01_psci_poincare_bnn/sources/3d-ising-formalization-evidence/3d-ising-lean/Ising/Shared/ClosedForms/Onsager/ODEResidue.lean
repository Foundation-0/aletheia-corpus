import Ising.Shared.ClosedForms.Onsager.ODEDefs
import Ising.Shared.ClosedForms.Onsager.Residue
import Ising.Shared.ClosedForms.Onsager.Parity

/-!
# Onsager-type closed forms: residue, shift and parity steps for one Euler operator

The three transfers of `OnsagerResidue.lean` and `OnsagerParity.lean`, restricted to operator
monomials in the single Euler operator `δ_j`; each keeps the restricted form.

* Residue step: if a nonzero `Σ c_{α,k,γ} t^α δ_j^k ∂_z^γ` annihilates `h`, take `β` minimal
  among the `γ` that occur; the angle coefficient at `-𝟙 - β` leaves the nonzero equation
  `Σ_{α,k} c_{α,k,β} t^α δ_j^k Res(h) = 0`.
* Shift: an equation for `δ_j F` is one for `F` (`k ↦ k + 1`).
* Parity: since `δ_t (F(t²)) = 2 (δ_w F)(t²)`, an equation `Σ c_{α,k} t^α δ_j^k F(t²) = 0`
  splits by the parity class of `α`; one class is nonzero and gives an equation for `F`.
-/

namespace Ising3D

/-- **Residue step for one Euler operator.** If a nonzero combination of operator monomials
`t^α δ_j^k ∂_z^γ` annihilates `h`, then the residue of `h` in the angles satisfies a nonzero
ordinary linear differential equation in `δ_j` with polynomial coefficients. -/
theorem onsager_ode_residue {n m : ℕ} (j : Fin n) {h : onsager_Ser n m}
    {c : ((Fin n →₀ ℕ) × ℕ) × (Fin m →₀ ℕ) →₀ ℂ} (hc : c ≠ 0)
    (hch : onsager_ode_opApply j c h = 0) : onsager_ode_Annihilated j (onsager_residue h) := by
  classical
  obtain ⟨β, hβS, hβmin⟩ := (c.support.image Prod.snd).exists_minimal
    ((Finsupp.support_nonempty_iff.mpr hc).image _)
  set βZ : Fin m →₀ ℤ := Finsupp.mapRange (fun k : ℕ ↦ (k : ℤ)) Nat.cast_zero β with hβZ
  set d : Fin m →₀ ℤ := onsager_negOne m - βZ with hd
  have hdl : ∀ l, d l = -1 - (β l : ℤ) := fun l ↦ by
    simp [hd, hβZ, onsager_negOne]
  set K : ℂ := ∏ l, ∏ i ∈ Finset.range (β l), ((d l + 1 + i : ℤ) : ℂ) with hK
  have hK0 : K ≠ 0 := by
    rw [hK, Finset.prod_ne_zero_iff]
    intro l _
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hdl l, Int.cast_ne_zero]
    omega
  have hres : onsager_res_angleCoeff (d + βZ) h = onsager_residue h := by
    rw [hd, sub_add_cancel]
    rfl
  have hterm : ∀ p ∈ c.support,
      onsager_res_angleCoeff d (c p • onsager_op p.1.1 (Finsupp.single j p.1.2) p.2 h) =
        if p.2 = β then
          K • (c p • onsager_eulerMono p.1.1 (Finsupp.single j p.1.2) (onsager_residue h))
        else 0 := by
    intro p hp
    rw [map_smul, onsager_res_angleCoeff_op]
    split_ifs with hpβ
    · rw [hpβ, ← hβZ, hres, smul_comm]
    · have hz : (∏ l, ∏ i ∈ Finset.range (p.2 l), ((d l + 1 + i : ℤ) : ℂ)) = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, β l < p.2 l := by
          by_contra hcon
          push Not at hcon
          exact hpβ (le_antisymm (fun l ↦ hcon l)
            (hβmin (Finset.mem_image_of_mem _ hp) (fun l ↦ hcon l)))
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hl)
        rw [hdl l]
        push_cast
        ring
      rw [hz, zero_smul, smul_zero]
  have h0 := congrArg (onsager_res_angleCoeff (n := n) d) hch
  rw [map_zero, onsager_ode_opApply, map_finsuppSum, Finsupp.sum,
    Finset.sum_congr rfl hterm] at h0
  have hinj : Set.InjOn (fun q : (Fin n →₀ ℕ) × ℕ ↦ (q, β))
      ((fun q : (Fin n →₀ ℕ) × ℕ ↦ (q, β)) ⁻¹' ↑c.support) :=
    fun _ _ _ _ hq ↦ (Prod.mk.inj hq).1
  rw [← Finset.sum_preimage (fun q ↦ (q, β)) c.support hinj] at h0
  swap
  · intro x _ hx
    have : x.2 ≠ β := fun hx2 ↦ hx ⟨x.1, by rw [← hx2]⟩
    simp [this]
  refine ⟨Finsupp.comapDomain (fun q ↦ (q, β)) c hinj, ?_, ?_⟩
  · obtain ⟨p, hp, hpβ⟩ := Finset.mem_image.mp hβS
    intro h0'
    have := congrArg (· p.1) h0'
    simp only [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply, ← hpβ] at this
    exact (Finsupp.mem_support_iff.mp hp) this
  · simp only [↓reduceIte, ← Finset.smul_sum] at h0
    rw [Finsupp.sum]
    simpa [hK0] using h0

/-- **Shift for one Euler operator.** An ordinary equation in `δ_j` for `δ_j F` gives one
for `F`. -/
theorem onsager_ode_of_euler {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (j : Fin n)
    (h : onsager_ode_Annihilated j (onsager_euler j F)) : onsager_ode_Annihilated j F := by
  obtain ⟨c, hc, hcF⟩ := h
  have hinj : Function.Injective (fun p : (Fin n →₀ ℕ) × ℕ ↦ (p.1, p.2 + 1)) := by
    intro p q hpq
    simp only [Prod.mk.injEq, add_left_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  refine ⟨c.mapDomain _, fun h0 ↦ hc (Finsupp.mapDomain_injective hinj
    (h0.trans Finsupp.mapDomain_zero.symm)), ?_⟩
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  refine Eq.trans (Finsupp.sum_congr fun p _ ↦ ?_) hcF
  rw [onsager_eulerMono, onsager_eulerMono, onsager_euler, onsager_par_eulerPow_eulerPow,
    ← Finsupp.single_add]

/-- **Parity split for one Euler operator.** An ordinary equation in `δ_j` for the squared
series `F(t²)` gives one for `F`, using `δ_t (F(t²)) = 2 (δ_w F)(t²)`. -/
theorem onsager_ode_of_sq {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (j : Fin n)
    (h : onsager_ode_Annihilated j (onsager_sq F)) : onsager_ode_Annihilated j F := by
  classical
  obtain ⟨c, hc, hcF⟩ := h
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hc
  set ε : Fin n →₀ ℕ := Finsupp.mapRange (· % 2) (Nat.zero_mod 2) q₀.1 with hε
  set f : (Fin n →₀ ℕ) × ℕ → (Fin n →₀ ℕ) × ℕ := fun p ↦ (2 • p.1 + ε, p.2) with hf
  have hfinj : Function.Injective f := by
    intro p q hpq
    simp only [hf, Prod.mk.injEq, add_left_inj] at hpq
    refine Prod.ext ?_ hpq.2
    ext i
    have := congrArg (· i) hpq.1
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    omega
  have hinj : Set.InjOn f (f ⁻¹' ↑c.support) := hfinj.injOn
  set w : (Fin n →₀ ℕ) × ℕ → ℂ :=
    fun p ↦ (∏ i, (2 : ℂ) ^ (Finsupp.single j p.2) i) * c (f p) with hw
  have hws : ∀ p, w p ≠ 0 → p ∈ c.support.preimage f hinj := by
    intro p hp
    rw [Finset.mem_preimage, Finsupp.mem_support_iff]
    exact right_ne_zero_of_mul hp
  refine ⟨Finsupp.onFinset _ w hws, ?_, ?_⟩
  · set p₀ : (Fin n →₀ ℕ) × ℕ := (Finsupp.mapRange (· / 2) (Nat.zero_div 2) q₀.1, q₀.2)
      with hp₀
    have hfp₀ : f p₀ = q₀ := by
      refine Prod.ext ?_ rfl
      ext i
      simp only [hf, hp₀, hε, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.mapRange_apply]
      omega
    intro h0
    have := congrArg (· p₀) h0
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply, hw, hfp₀,
      mul_eq_zero] at this
    rcases this with h2 | h2
    · exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ two_ne_zero) h2
    · exact (Finsupp.mem_support_iff.mp hq₀) h2
  · rw [Finsupp.onFinset_sum _ (fun _ ↦ by simp)]
    ext e
    have h0 := congrArg (MvPowerSeries.coeff (2 • e + ε)) hcF
    rw [Finsupp.sum, map_sum, map_zero] at h0
    rw [← Finset.sum_preimage f c.support hinj] at h0
    swap
    · intro x _ hx
      obtain ⟨i, hi⟩ : ∃ i, x.1 i % 2 ≠ (2 • e + ε) i % 2 := by
        by_contra hcon
        push Not at hcon
        apply hx
        refine ⟨(Finsupp.mapRange (· / 2) (Nat.zero_div 2) x.1, x.2), Prod.ext ?_ rfl⟩
        ext i
        have := hcon i
        simp only [hf, hε, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Finsupp.mapRange_apply] at this ⊢
        omega
      rw [MvPowerSeries.coeff_smul, onsager_par_coeff_eulerMono_sq_eq_zero F _ _ _ i hi,
        mul_zero]
    rw [map_sum, map_zero, ← h0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hf, hw, MvPowerSeries.coeff_smul, onsager_par_coeff_eulerMono_sq]
    ring

end Ising3D
