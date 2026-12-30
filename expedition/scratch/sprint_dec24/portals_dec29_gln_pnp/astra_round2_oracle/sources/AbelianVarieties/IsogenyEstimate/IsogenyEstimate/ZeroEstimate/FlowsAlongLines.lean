import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Curves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z Filter Topology

noncomputable section

theorem lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem one_lt_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem compl_preconnected (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank one_lt_rank).isPreconnected

theorem compl_open (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem hasDerivAt_wp (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((compl_open L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem wp_not_const (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have hord := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun hwL => hw ⟨hwL, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at hord
  revert hord
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem hasDerivAt_derivWeierstrassP₂ (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := compl_open L
  have hdd : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have hkey : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (hdd u hu).pow 2
      have h2 := hasDerivAt_wp L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have hhc : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (hasDerivAt_wp L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have hh0 : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra hne
    have hev : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(hhc u hu).eventually_ne hne, hUo.mem_nhds hu] with x hx hxU
      have := hkey x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (compl_preconnected L) hu hev
    apply wp_not_const L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (compl_preconnected L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := hdd w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (hh0 w hw)
  rwa [e] at this

theorem eval_derivative_latticeCubic (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (shiftedWeierstrassCubic L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [shiftedWeierstrassCubic, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem hasDerivAt_psi {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : IsOffLattices Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.psi (z + s • v) k)
      (MvPolynomial.aeval (Λ.psi (z + t • v)) (Λ.dv v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.blk i).lattice := by simpa using ht i
    have hin : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((hasDerivAt_wp _ hi).comp t hin).sub_const (a2 l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = xv i := rfl
    rw [e, directionalDerivation_abscissa, show (fun s : ℂ => Λ.psi (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.xz i (z i + s * v i) from funext fun s => by rw [psi_x]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, yv, MvPolynomial.aeval_X, psi_y, Lat.yz, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.blk i).lattice := by simpa using ht i
    have hin : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((hasDerivAt_derivWeierstrassP₂ _ hi).comp t hin).div_const 2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = yv i := rfl
    rw [e, dv_yv_eq_smul_aeval_derivative, show (fun s : ℂ => Λ.psi (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.yz i (z i + s * v i) from funext fun s => by rw [psi_y]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply, xv, MvPolynomial.aeval_X, psi_x,
      Lat.xz, Lat.fc, Polynomial.coe_aeval_eq_eval, eval_derivative_latticeCubic, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem hasDerivAt_eval {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : IsOffLattices Λ (z + t • v))
    (b : Pol) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.psi (z + s • v)) b)
      (MvPolynomial.aeval (Λ.psi (z + t • v)) (Λ.dv v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.dv v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := hasDerivAt_psi Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def evalAlongLine {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (b : Pol) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.psi (z + s • v)) b

theorem line_open {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | IsOffLattices Λ (z + s • v)} := by
  have e : {s : ℂ | IsOffLattices Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.blk i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [IsOffLattices]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (compl_open (Λ.blk i)).preimage (by fun_prop)

theorem line_preconnected {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (hz : IsOffLattices Λ z) :
    IsPreconnected {s : ℂ | IsOffLattices Λ (z + s • v)} := by
  have hs : {s : ℂ | IsOffLattices Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.blk i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ IsOffLattices Λ (z + s • v) := hs
    simp only [IsOffLattices, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases hvi : v i = 0
    · exact absurd (by simpa [hvi] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self hvi, mul_one]
  have hc := (Set.countable_iUnion fun i => (lattice_countable (Λ.blk i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank one_lt_rank).isPreconnected

theorem evalAlongLine_deriv {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (b : Pol) (s : ℂ)
    (hs : s ∈ {s : ℂ | IsOffLattices Λ (z + s • v)}) :
    HasDerivAt (evalAlongLine Λ z v b) (evalAlongLine Λ z v (Λ.dv v b) s) s :=
  hasDerivAt_eval Λ z v s hs b

theorem evalAlongLine_iter {l : ℂ} (Λ : Lat l) (z v : Fin 4 → ℂ) (b : Pol) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (evalAlongLine Λ z v b)) (evalAlongLine Λ z v ((Λ.dv v)^[n] b))
      {s : ℂ | IsOffLattices Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv n (evalAlongLine Λ z v b) =ᶠ[𝓝 s] evalAlongLine Λ z v ((Λ.dv v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((line_open Λ z v).mem_nhds hs) ih
    rw [hev.deriv_eq]
    exact (evalAlongLine_deriv Λ z v _ s hs).deriv

theorem iter_mem {l : ℂ} (Λ : Lat l) (p : Ideal Pol) (v : Fin 4 → ℂ) (hv : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.dv v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact hv _ (ih b hb)

theorem xz_infinite {l : ℂ} (Λ : Lat l) (i : Fin 4) :
    (Λ.xz i '' ((Λ.blk i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.xz i) ((Λ.blk i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((hasDerivAt_wp (Λ.blk i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (compl_preconnected (Λ.blk i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply wp_not_const (Λ.blk i) (PeriodPair.weierstrassP (Λ.blk i) ((Λ.blk i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.blk i).ω₁ / 2, (Λ.blk i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [Lat.xz] using h

end

end IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain IsogenyEstimate.TranscendenceArgument.Z Filter Topology

theorem Z1f_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1f := by
  intro l Λ z v t b ht
  exact hasDerivAt_eval Λ z v t ht b

theorem Z1t_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1t := by
  intro l Λ p z v hz hv hzv
  refine ⟨hzv, fun b hb => ?_⟩
  have hUo := line_open Λ z v
  have hUc := line_preconnected Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | IsOffLattices Λ (z + s • v)} := by
    show IsOffLattices Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | IsOffLattices Λ (z + s • v)} := by
    show IsOffLattices Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact hzv
  have han : AnalyticOnNhd ℂ (evalAlongLine Λ z v b) {s : ℂ | IsOffLattices Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (evalAlongLine_deriv Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have hev : evalAlongLine Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (evalAlongLine Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [evalAlongLine_iter Λ z v b i h0]
      have := hz.2 _ (iter_mem Λ p v hv i b hb)
      simpa [evalAlongLine] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 hev h1
  simpa [evalAlongLine] using h

theorem Z1v_holds : IsogenyEstimate.TranscendenceArgument.Z.Z1v := by
  intro l Λ p F hF hFp hne htop
  obtain ⟨z0, hz0⟩ := hne
  have hall : ∀ w : Fin 4 → ℂ, IsOffLattices Λ w → MvPolynomial.eval (fun i => Λ.xz i (w i)) F = 0 := by
    intro w hw
    have hv : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := Z1t_holds l Λ p z0 (w - z0) hz0 hv (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ hFp
    rw [abscissaPolynomialInclusion, MvPolynomial.aeval_rename,
      show (Λ.psi w ∘ Fin.castAdd 4) = fun i => Λ.xz i (w i) from funext fun i => psi_x Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (xz_infinite Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.xz i (w i) from funext fun i => (hwx i).symm]
  exact hall w hw

end IsogenyEstimate.TranscendenceArgument
