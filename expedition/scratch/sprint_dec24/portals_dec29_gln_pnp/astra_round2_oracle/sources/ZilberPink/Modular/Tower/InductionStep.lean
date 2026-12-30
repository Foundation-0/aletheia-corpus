import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.TowerExtension

noncomputable section

open Filter Topology

def concatParameters {ℓ : ℕ} (π πf : Par ℓ) : Par ℓ where
  r := π.r + πf.r
  p := π.p + πf.p
  lam := fun m => Fin.append (π.lam m) (πf.lam m)
  c := fun m => Fin.append (π.c m) (πf.c m)
  κ := Fin.append π.κ πf.κ
  c_ne := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.c_ne m i
    | right i => simpa using πf.c_ne m i
  lam_tendsto := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.lam_tendsto i)
    | right i => simpa using (tendsto_pi_nhds.1 πf.lam_tendsto i)

theorem lam_cat {ℓ : ℕ} (π πf : Par ℓ) (m : ℕ) :
    (concatParameters π πf).lam m = Fin.append (π.lam m) (πf.lam m) := rfl

theorem nu_cat {ℓ : ℕ} (π πf : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (concatParameters π πf).nu m E = Fin.append (π.nu m E) (πf.nu m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [Par.nu, concatParameters]
  | right i => simp [Par.nu, concatParameters]

def fstBlockProj (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndBlockProj (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pr1 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨fstBlockProj r1 r2 p1 p2 N, (fstBlockProj r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def pr2 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨sndBlockProj r1 r2 p1 p2 N, (sndBlockProj r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem pr1_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    pr1 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem pr2_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    pr2 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem pr1_arg_concatParameters {N ℓ : ℕ} (π πf : Par ℓ) (m : ℕ) (y : X N ℓ) :
    pr1 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (πf.lam m) i
  · funext i
    show (concatParameters π πf).nu m y.2 (Fin.castAdd πf.p i) = π.nu m y.2 i
    rw [nu_cat]
    exact Fin.append_left _ _ i

theorem pr2_arg_concatParameters {N ℓ : ℕ} (π πf : Par ℓ) (m : ℕ) (y : X N ℓ) :
    pr2 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m y) = πf.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (πf.lam m) i
  · funext i
    show (concatParameters π πf).nu m y.2 (Fin.natAdd π.p i) = πf.nu m y.2 i
    rw [nu_cat]
    exact Fin.append_right _ _ i

theorem adm_cat {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (π πf : Par ℓ) (h1 : Adm T π S)
    (h2 : Adm T πf S) : Adm T (concatParameters π πf) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 hm2 x hx
  have a := hm1 x hx
  have b := hm2 x hx
  rw [nu_cat]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem tower_cat {N ℓ s : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (π πf : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : IsTower T S s π A P) (hAf : Adm T πf S) :
    IsTower T S s (concatParameters π πf) A (fun j w => P j (pr1 π.r πf.r π.p πf.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, adm_cat T S π πf hA hAf, fun j => ?_⟩
  obtain ⟨han, hdep, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (pr1 π.r πf.r π.p πf.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((pr1 π.r πf.r π.p πf.p N).analyticAt 0)
  · have ht : Tendsto (pr1 π.r πf.r π.p πf.p N) (𝓝 0) (𝓝 0) := by
      simpa using (pr1 π.r πf.r π.p πf.p N).continuous.tendsto 0
    refine (ht.eventually hdep).mono fun w hw => ?_
    simp only [pr1_apply] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have harg := pr1_arg_concatParameters (N := N) π πf m x
    refine ⟨by beta_reduce; rw [harg]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra hnd'
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt hnd']; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (pr1 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m x)) := harg ▸ hd.hasFDerivAt
    have hh := (hg.comp ((concatParameters π πf).arg m x) (pr1 π.r πf.r π.p πf.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have hv := congrArg (fun L => L ((0, 0, A.symm (ej N j)) : (concatParameters π πf).W N)) hh
    exact hv.symm.trans h0

theorem base_sub {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : Seq N ℓ} (h : Base T S) (hs : IsSubsequenceOfSets S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, on_sub h hs⟩

theorem tower_sub {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : Seq N ℓ} {π : Par ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsTower T S s π A P) (hs : IsSubsequenceOfSets S' S) : IsTower T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => on_sub (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, on_sub (h3 j).2.2.2 hs⟩⟩

theorem continuous_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have hnu : Continuous fun E : Fin ℓ → ℂ => π.nu m E := by
    refine continuous_pi fun j => ?_
    simp only [Par.nu, ee]
    fun_prop
  exact continuous_const.prodMk ((hnu.comp continuous_snd).prodMk continuous_fst)

theorem on_eventually_of_eventually_nhds_zero {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ) (π : Par ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : Adm T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hBη⟩ := hB
  have h1 : ∀ᶠ m in Hy, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.lam_tendsto ε hε
  have h2 : ∀ᶠ m in Hy, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in Hy, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, hBη, hA 1] with m hm1 hm2 hm3 hm4 hm5 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [Par.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((hm5 x hx).trans_lt hm3) ((hm4 x hx).trans_lt hm2))
  exact Filter.mem_of_superset ((continuous_arg π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem key {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (hid : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (hgc : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have hGd : ∀ y, G d y = 1 := fun y => by simp [G]
  have hGc : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using hgc ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, hGd, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have hGd' : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [hGd] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, hGd'⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact hGd' (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have hfreq : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((hid.and hz).mono fun y h12 hne => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hne)
  have hHc : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (hGc (e + k)).mul (hFc.pow k)
  have hHx : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have hGe : G e x = 0 := by
    by_contra hne
    have hev : ∀ᶠ y in 𝓝 x, H y ≠ 0 := hHc.eventually_ne (by rw [hHx]; exact hne)
    obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have hed' : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, hGd] at hGe
      exact one_ne_zero hGe
  have hG : G e = g ⟨e, hed'⟩ := by
    funext y
    simp [G, hed']
  refine ⟨⟨e, hed'⟩, ?_, ?_⟩
  · rw [← hG]; exact hGe
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem pigeonhole_fin_big_subsequence {α : Type} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : SeqOf α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : Big T S) (hQ : EventuallyForAllInSeq S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : SeqOf α, IsSubsequenceOfSets S' S ∧ Big T S' ∧ EventuallyForAllInSeq S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, hSη⟩ := hS
  let Si : Fin d → SeqOf α := fun i m => (S m).filter (fun x => Q m x i)
  have hT1 : ∀ᶠ m in Hy, 1 ≤ T m := hT.eventually_ge_atTop 1
  have hTd : ∀ᶠ m in Hy, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in Hy, ∃ i, (S m).card ≤ d * (Si i m).card := by
    filter_upwards [hQ, hSη, hT1] with m hm hmη hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le hmη
    have hne : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => Si i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (Si i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (Si i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ hle2
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in Hy, (S m).card ≤ d * (Si i m).card := by
    by_contra hcon
    have hcon' : ∀ i, ¬ ∀ᶠ m in Hy, (S m).card ≤ d * (Si i m).card := fun i h => hcon ⟨i, h⟩
    have hall : ∀ᶠ m in Hy, ∀ i, ¬ ((S m).card ≤ d * (Si i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (hcon' i)
    obtain ⟨m, hm1, hm2⟩ := (hcov.and hall).exists
    obtain ⟨i, hi⟩ := hm1
    exact hm2 i hi
  refine ⟨i, Si i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, hSη, hT1, hTd] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h1' : ((S m).card : ℝ) ≤ d * (Si i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (Si i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (Si i m).card := h1'
      _ ≤ T m ^ (η / 2) * (Si i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem towerExtensionImplication_holds : ZilberPinkModular.F.TowerExtensionImplication := by
  intro _hF2 _hF4span hTowerGermIntegrality hyp225 hSeams _hSeams' N ℓ s T hT S π A P f hBig hBase hTow hf hOn
  obtain ⟨πf, Φf, hAf, hΦf, γ, hγ, hRep⟩ := hf
  have hTow' := tower_cat T S π πf A P hTow hAf
  have hAc : Adm T (concatParameters π πf) S := hTow'.2.1
  have hΦ' : AnalyticAt ℂ (fun w : (concatParameters π πf).W N => Φf (pr2 π.r πf.r π.p πf.p N w)) 0 := by
    have h0 : AnalyticAt ℂ Φf (pr2 π.r πf.r π.p πf.p N 0) := by rw [map_zero]; exact hΦf
    exact h0.comp ((pr2 π.r πf.r π.p πf.p N).analyticAt 0)
  obtain ⟨d, c, hc, hid⟩ := hTowerGermIntegrality _ _ _ _ A _
    ⟨hTow'.1, fun j => ⟨(hTow'.2.2 j).1, (hTow'.2.2 j).2.1, (hTow'.2.2 j).2.2.1⟩⟩ _ hΦ'
  have hpt : EventuallyForAllInSeq S (fun m x => ∃ i : Fin d, c i ((concatParameters π πf).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((concatParameters π πf).arg m y) ≠ 0) := by
    have e1 := on_eventually_of_eventually_nhds_zero T hT S (concatParameters π πf) _ hBase hAc hid
    have e2 := on_eventually_of_eventually_nhds_zero T hT S (concatParameters π πf)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (concatParameters π πf).W N => Φf (pr2 π.r πf.r π.p πf.p N w)) w) hBase hAc
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        hΦ'.eventually_analyticAt)
    filter_upwards [e1, e2, hRep, hOn] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨hanc, hanΦ⟩ := (h2 x hx).self_of_nhds
    have hca := (continuous_arg (N := N) (concatParameters π πf) m).continuousAt (x := x)
    refine key x (TowerCommonZeros π P m) d (fun i y => c i ((concatParameters π πf).arg m y))
      (fun y => Φf (pr2 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy hyZ
      have hyZ' : ∀ j, P j (π.arg m y) = 0 := hyZ
      exact hy fun j => by
        show P j (pr1 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m y)) = 0
        rw [pr1_arg_concatParameters]
        exact hyZ' j
    · have hrep' : ∀ᶠ y in 𝓝[TowerCommonZeros π P m] x,
          f m y = γ m * Φf (pr2 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, pr2_arg_concatParameters]
      exact hfr.mp (hrep'.mono fun y hy hne h0 => hne (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show Φf (pr2 π.r πf.r π.p πf.p N ((concatParameters π πf).arg m x)) = 0
      rw [pr2_arg_concatParameters]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact hanΦ.continuousAt.comp hca
    · exact fun i => (hanc i).continuousAt.comp hca
  obtain ⟨i, S', hsub, hbig', hon'⟩ := pigeonhole_fin_big_subsequence T hT S d _ hBig hpt
  obtain ⟨S'', hsub'', hbig'', hres⟩ := hyp225 hSeams N ℓ s T hT S' (concatParameters π πf) A _ (c i) hbig'
    (base_sub hBase hsub) (tower_sub hTow' hsub) (hc i).1 (hc i).2 hon'
  exact ⟨S'', fun m => (hsub'' m).trans (hsub m), hbig'', hres⟩

end

end ZilberPinkModular.F.TowerExtension
