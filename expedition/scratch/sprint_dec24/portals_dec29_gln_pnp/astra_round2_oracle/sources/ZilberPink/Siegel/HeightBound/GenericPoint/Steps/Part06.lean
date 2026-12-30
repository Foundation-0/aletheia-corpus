import ZilberPink.Siegel.HeightBound.GenericPoint.Branch
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem exists_pow_bound_polynomials (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem two_pow_mul_three_le_exp_and_sq_add_le_exp (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem shortMonodromyOfParts_holds : ShortMonodromyOfParts := by
  classical
  intro j2 _ c2b stp zl short eq1 ch mon1 br near ind bp db2 fam g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := exists_pow_bound_polynomials c₁ C c₀
  obtain ⟨_, -, E1⟩ := eq1 g
  obtain ⟨_, -, E2⟩ := eq1 (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX hsz hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, n2⟩ := hc X hX
  have hF := fam g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hne, hD, ho, hfin, hnon, hcard, hsep, hrat⟩ :=
    bp d h X hX hsz (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hne a (mem_ball_self hε) I I_mem_Hc₂
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hY1 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hok, hc0, hR, hk, hline, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hY1))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (c2b _ _ e _ S Γ hS hcon.nonempty _ hb)
    (zl _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hY3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hVk : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hVX : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hVY : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hVk hVX hVY n1
  generalize X ^ c = W at n1 n2 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hVW2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (two_pow_mul_three_le_exp_and_sq_add_le_exp k 0 V hVk (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hv⟩ := db2 g
  have han : ∀ j (D : Set (SymmetricCoordinateSpace (g + g))), AnalyticOnNhd ℂ (prV j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = doublingVector fun j => prV j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hv v).1]
  have hm : ∀ p ∈ S, ∀ j, prV j p.2.1 ∈ HS g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, prV j (actV γ.1 p.2.1) = actV (ρ j γ) (prV j p.2.1) := fun p hp γ j => by
    have := ((hv _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hv _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (prV j p.2.1)) (sym (prV j q.2.1)) := fun p hp q hq κ hκ =>
    ((hv _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨ξ₀, h₀⟩ := hline 0 (mem_ball_self hok.1)
  obtain ⟨ε', hε', hnear⟩ := near _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hney := hne y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : ray r y I ∈ ball (ray r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hthr, hbr⟩ := br _ d e _ S Γ X r y hS hH hO hney
  obtain ⟨T₀, hT₀, hTS, hTall⟩ := hO (ray r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, Branch S r y β ∧ β I = actF γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3⟩ := hnear _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hthr I I_mem_Hc₂ _ (hS.stable γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hok).1 a' hst).2.1
    rw [hc0, e0] at e2
    have e4 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3).2.2.2.1 γ
    rw [← sym_vectorAction_eq_act j2 γ _ (hH _ hq'), ← sym_vectorAction_eq_act j2 γ _ (hH _ hq)] at e4
    have e5 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.stable γ hγ _ hq'))).2 _ h2k e2).2.2.1 3 _ zero_le_three e4
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.stable γ hγ _ hq))).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hβI hβE using h1
  have h2 := fun i => (hbr _ (hβ i)).2
  choose per T hT hp0 hpX hper using h2
  have hM := fun i j => mon1 g (per i) (fun u => prV j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhd_branch_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (prV j (a₀.β 0)) ∈ siegel g := hm _ h₀
  have hsa : ∀ v ∈ HS g, ∀ δ : Sp g, act δ.1 (sym v) ∈ siegel g := fun v hv δ => by
    rw [← sym_vectorAction_eq_act j2 δ v hv]
    exact ((j2 g).2.2.2 δ v hv).2.1
  have hok' : (a₀.map (prV false)).ok :=
    (((ch _ 0 a₀ hok).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, per, fun i => ⟨T i, hT i⟩, _, a₀.map (prV false), fun j => sym (prV j (a₀.β 0)),
    ⟨hind, hr, hney, hT₀, hβ, fun β' hβ' => ?_, hthr, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hok', hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hmQ hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_Hc₂
    obtain ⟨δ, hδ, hmem⟩ := hTall _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hbr _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hβI, Equiv.symm_apply_apply, ← fibreAction_mul j2 _ _ _ (hH _ hq), actF_inv_actF₂ j2 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hok).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hok').1 _ s1).1).2.1 ((a₀.map (prV false)).map (actV (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hline t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (stp _ Unit Adj (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((stp _ Unit Adj (fun _ _ => True) k 1 _ _ (a₀.map (prV false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (actV δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hok).1 _ hδ).2.1
    rw [hc0] at e2
    have e3 : Eqv (2 ^ k) (sym (prV j (a₀.β 0))) (sym (prV j (actV δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.stable δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_vectorAction_eq_act j2 _ _ (hm _ h₀ j)] at e3
    exact (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h2k e3).2.1 _
      (le_trans (by linarith) (hk3.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hline ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (hrat m Q hQ hmQ)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hrat 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_vectorAction_eq_act j2 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 n2)
  · have hI := (hβ i).2 I I_mem_Hc₂
    have e1 : Eqv (Real.exp V) (sym (prV j (a₀.β 0))) (sym (prV j (β i I).1)) := hE _ h₀ _ hI _ (hβE i) j
    have hsI : sym (prV j (β i I).1) ∈ siegel g := hm _ hI j
    have hp := (two_pow_mul_three_le_exp_and_sq_add_le_exp k (per i) V hVk (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ per i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((E1 _ (hs₀ j)).2.2.2 _ hsI).2 _ hV1 e1
    have hVV : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((E1 _ hsI).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3 := (((E1 _ hsI).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have e4 := (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3
      exact (((E1 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hVV hV1) e4).2.1 _ hVW
    · have e2 := (((E1 _ hsI).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((per i : ℝ) - 2)]) hp)
      exact (((E1 _ (hs₀ j)).2.2.2 _ hb.1).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hVW2

end SiegelZilberPink.SiegelHeightBound
