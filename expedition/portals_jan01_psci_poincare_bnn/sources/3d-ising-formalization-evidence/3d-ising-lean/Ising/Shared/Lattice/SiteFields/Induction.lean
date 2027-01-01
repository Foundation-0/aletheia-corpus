import Ising.Shared.Lattice.SiteFields.FKG
import Ising.Shared.Lattice.SiteFields.Single
import Ising.Shared.Lattice.SiteFields.KeyLemma

/-!
# The Ding–Song–Sun induction

Proof of Theorem 1.1 of Ding–Song–Sun (PTRF 2023) for finite fields: for nonnegative couplings,
`g : V → ℝ` and `h ≥ 0` on `Vs`,
`⟨σ_o⟩_{g+h} - ⟨σ_o⟩_{g-h} ≤ ⟨σ_o⟩_h - ⟨σ_o⟩_{-h}`.

The induction is on `(|Vs|, #{x ∈ Vs | 0 < h x})` as in the paper (§2):

* `dss_base_case`: `h` vanishes on `Vs` off `o` (their case `V₊ ⊆ {o}`); the magnetisation at
  `o` is a Möbius function of `tanh (h o)` and the claim is `dss_base_real`.
* `dss_step`: some `v ≠ o` has `h v > 0`. `IH1` is the claim on `Vs` for `h` with the value at
  `v` reset to `0` (one fewer positive field; the field of `g` at `v` is arbitrary, which plays
  the role of the common value `H`), `IH2` the claim on `Vs.erase v` for `h + J_v` (the spin at
  `v` frozen to `±`, their field `±∞` at `v`). The step is `dss_step_real`.

Only finite fields occur: conditioning on `σ_v = ±` is vertex removal.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- **Base case** of the Ding–Song–Sun induction: the field `h` vanishes on `Vs` off `o`. -/
theorem dss_base_case (Vs : Finset V) (J : V → V → ℝ) (g h : V → ℝ) {o : V} (ho : o ∈ Vs)
    (hoff : ∀ x ∈ Vs, x ≠ o → h x = 0) (hho : 0 ≤ h o) :
    siteField_mag Vs J (g + h) o - siteField_mag Vs J (g - h) o ≤
      siteField_mag Vs J h o - siteField_mag Vs J (-h) o := by
  have e1 := siteField_mag_self_shift Vs J (g := g) (g' := g + h) (η := h o) ho
    (fun x hx hxo ↦ by simp [hoff x hx hxo]) (by simp)
  have e2 := siteField_mag_self_shift Vs J (g := g) (g' := g - h) (η := -h o) ho
    (fun x hx hxo ↦ by simp [hoff x hx hxo]) (by simp [sub_eq_add_neg])
  have e3 := siteField_mag_self_shift Vs J (g := 0) (g' := h) (η := h o) ho
    (fun x hx hxo ↦ by simp [hoff x hx hxo]) (by simp)
  rw [siteField_mag_zero Vs J ho] at e3
  rw [e1, e2, siteField_mag_neg Vs J h ho, e3, Real.tanh_neg]
  have key := dss_base_real (siteField_neg_one_lt_mag Vs J g ho) (siteField_mag_lt_one Vs J g ho)
    (dss_tanh_nonneg hho) (Real.tanh_lt_one (h o))
  simp only [zero_add, zero_mul, add_zero, div_one, mul_neg, ← sub_eq_add_neg]
  exact key

/-- **Induction step** of Ding–Song–Sun, (2.6)–(2.17): a vertex `v ≠ o` is split off. `IH1` is
the inequality on `Vs` with `h v` reset to `0` (for all fields and targets), `IH2` the
inequality on `Vs.erase v` with `h + J_v`. -/
theorem dss_step (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (g h : V → ℝ)
    {o v : V} (ho : o ∈ Vs) (hv : v ∈ Vs) (hov : o ≠ v) (hhv : 0 ≤ h v)
    (IH1 : ∀ (g' : V → ℝ) (o' : V), o' ∈ Vs →
      siteField_mag Vs J (g' + Function.update h v 0) o' -
          siteField_mag Vs J (g' - Function.update h v 0) o' ≤
        siteField_mag Vs J (Function.update h v 0) o' -
          siteField_mag Vs J (-Function.update h v 0) o')
    (IH2 : siteField_mag (Vs.erase v) J (g + (h + siteField_link J v)) o -
          siteField_mag (Vs.erase v) J (g - (h + siteField_link J v)) o ≤
        siteField_mag (Vs.erase v) J (h + siteField_link J v) o -
          siteField_mag (Vs.erase v) J (-(h + siteField_link J v)) o) :
    siteField_mag Vs J (g + h) o - siteField_mag Vs J (g - h) o ≤
      siteField_mag Vs J h o - siteField_mag Vs J (-h) o := by
  obtain ⟨h0, hh0⟩ : ∃ h0 : V → ℝ, h0 = Function.update h v 0 := ⟨_, rfl⟩
  rw [← hh0] at IH1
  have h0v : h0 v = 0 := by rw [hh0, Function.update_self]
  have h0x : ∀ x, x ≠ v → h0 x = h x := fun x hx ↦ by rw [hh0, Function.update_of_ne hx]
  have hoU : o ∈ Vs.erase v := Finset.mem_erase.2 ⟨hov, ho⟩
  -- the three decompositions (2.12), for the fields `g + h`, `g - h` and `h`
  have eP := siteField_mag_shift Vs J (g := g + h0) (g' := g + h) (η := h v) hv hov
    (fun x _ hx ↦ by simp [h0x x hx]) (by simp [h0v])
  have eM := siteField_mag_shift Vs J (g := g - h0) (g' := g - h) (η := -h v) hv hov
    (fun x _ hx ↦ by simp [h0x x hx]) (by simp [h0v, sub_eq_add_neg])
  have eZ := siteField_mag_shift Vs J (g := h0) (g' := h) (η := h v) hv hov
    (fun x _ hx ↦ (h0x x hx).symm) (by simp [h0v])
  have eZ0 := siteField_mag_decomp Vs J h0 hv hov
  -- the second induction hypothesis, in terms of the conditional magnetisations
  have c1 : siteField_mag (Vs.erase v) J (g + (h + siteField_link J v)) o =
      siteField_mag (Vs.erase v) J (g + h0 + siteField_link J v) o :=
    siteField_mag_congr _ J (fun x hx ↦ by
      simp [h0x x (Finset.ne_of_mem_erase hx), add_assoc]) o
  have c2 : siteField_mag (Vs.erase v) J (g - (h + siteField_link J v)) o =
      siteField_mag (Vs.erase v) J (g - h0 - siteField_link J v) o :=
    siteField_mag_congr _ J (fun x hx ↦ by
      simp [h0x x (Finset.ne_of_mem_erase hx), sub_sub]) o
  have c3 : siteField_mag (Vs.erase v) J (h + siteField_link J v) o =
      siteField_mag (Vs.erase v) J (h0 + siteField_link J v) o :=
    siteField_mag_congr _ J (fun x hx ↦ by simp [h0x x (Finset.ne_of_mem_erase hx)]) o
  rw [siteField_mag_neg _ J _ hoU, c1, c2, c3] at IH2
  -- FKG: the conditional magnetisations are ordered
  have hcp := siteField_mag_sub_link_le (Vs.erase v) J hJ (g + h0) v o
  have hcm := siteField_mag_sub_link_le (Vs.erase v) J hJ (g - h0) v o
  -- the first induction hypothesis at the vertex `v`: (2.21)
  have hab := IH1 g v hv
  rw [siteField_mag_neg Vs J h0 hv] at hab
  rw [eP, eM, eZ, siteField_mag_neg Vs J h ho, eZ, Real.tanh_neg]
  have key := dss_step_real (a := siteField_mag Vs J (g + h0) v)
    (b := siteField_mag Vs J (g - h0) v) (c := Real.tanh (h v))
    (t := siteField_mag Vs J h0 v)
    (Ap := (siteField_mag (Vs.erase v) J (g + h0 + siteField_link J v) o +
      siteField_mag (Vs.erase v) J (g + h0 - siteField_link J v) o) / 2)
    (Am := (siteField_mag (Vs.erase v) J (g - h0 + siteField_link J v) o +
      siteField_mag (Vs.erase v) J (g - h0 - siteField_link J v) o) / 2)
    (A0 := (siteField_mag (Vs.erase v) J (h0 + siteField_link J v) o +
      siteField_mag (Vs.erase v) J (h0 - siteField_link J v) o) / 2)
    (cp := (siteField_mag (Vs.erase v) J (g + h0 + siteField_link J v) o -
      siteField_mag (Vs.erase v) J (g + h0 - siteField_link J v) o) / 2)
    (cm := (siteField_mag (Vs.erase v) J (g - h0 + siteField_link J v) o -
      siteField_mag (Vs.erase v) J (g - h0 - siteField_link J v) o) / 2)
    (c0 := (siteField_mag (Vs.erase v) J (h0 + siteField_link J v) o -
      siteField_mag (Vs.erase v) J (h0 - siteField_link J v) o) / 2)
    (siteField_neg_one_lt_mag Vs J _ hv) (siteField_mag_lt_one Vs J _ hv)
    (siteField_neg_one_lt_mag Vs J _ hv) (siteField_mag_lt_one Vs J _ hv)
    (dss_tanh_nonneg hhv) (Real.tanh_lt_one _) (siteField_neg_one_lt_mag Vs J _ hv)
    (by linarith) (by linarith) (by linarith) ?_ (by linarith)
  · simp only [mul_neg, ← sub_eq_add_neg]
    linarith
  · -- the first induction hypothesis with the field at `v` shifted by `H = artanh d`
    intro d hd hd'
    have hH : Real.tanh (Real.artanh d) = d := Real.tanh_artanh ⟨hd, hd'⟩
    have i1 := IH1 (Function.update g v (g v + Real.artanh d)) o ho
    have ePH := siteField_mag_shift Vs J (g := g + h0)
      (g' := Function.update g v (g v + Real.artanh d) + h0) (η := Real.artanh d) hv hov
      (fun x _ hx ↦ by simp [Function.update_of_ne hx]) (by simp [h0v])
    have eMH := siteField_mag_shift Vs J (g := g - h0)
      (g' := Function.update g v (g v + Real.artanh d) - h0) (η := Real.artanh d) hv hov
      (fun x _ hx ↦ by simp [Function.update_of_ne hx]) (by simp [h0v])
    rw [ePH, eMH, siteField_mag_neg Vs J h0 ho, eZ0, hH] at i1
    linarith

/-- The Ding–Song–Sun inequality by induction on the number `n` of vertices and the number `m`
of vertices with positive field `h`. -/
theorem dss_induction (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    ∀ (n m : ℕ) (Vs : Finset V) (g h : V → ℝ) (o : V), Vs.card = n →
      (Vs.filter fun x ↦ 0 < h x).card = m → (∀ x ∈ Vs, 0 ≤ h x) → o ∈ Vs →
      siteField_mag Vs J (g + h) o - siteField_mag Vs J (g - h) o ≤
        siteField_mag Vs J h o - siteField_mag Vs J (-h) o := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IHm =>
      intro Vs g h o hn hm hh ho
      by_cases hex : ∃ v ∈ Vs, v ≠ o ∧ 0 < h v
      · obtain ⟨v, hv, hvo, hhv⟩ := hex
        refine dss_step Vs J hJ g h ho hv (Ne.symm hvo) hhv.le ?_ ?_
        · intro g' o' ho'
          refine IHm _ ?_ Vs g' (Function.update h v 0) o' hn rfl (fun x hx ↦ ?_) ho'
          · rw [← hm]
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2
              ⟨v, Finset.mem_filter.2 ⟨hv, hhv⟩, fun hmem ↦ ?_⟩)
            · rw [Finset.mem_filter] at hx ⊢
              have hxv : x ≠ v := fun hxv ↦ by
                rw [hxv, Function.update_self] at hx
                exact lt_irrefl _ hx.2
              rw [Function.update_of_ne hxv] at hx
              exact hx
            · rw [Finset.mem_filter, Function.update_self] at hmem
              exact lt_irrefl _ hmem.2
          · by_cases hxv : x = v
            · rw [hxv, Function.update_self]
            · rw [Function.update_of_ne hxv]
              exact hh x hx
        · refine IHn _ ?_ _ (Vs.erase v) g (h + siteField_link J v) o rfl rfl (fun x hx ↦ ?_)
            (Finset.mem_erase.2 ⟨Ne.symm hvo, ho⟩)
          · rw [← hn]
            exact Finset.card_erase_lt_of_mem hv
          · exact add_nonneg (hh x (Finset.mem_of_mem_erase hx)) (siteField_link_nonneg hJ v x)
      · push Not at hex
        exact dss_base_case Vs J g h ho
          (fun x hx hxo ↦ le_antisymm (hex x hx hxo) (hh x hx)) (hh o ho)

end

end Ising3D
