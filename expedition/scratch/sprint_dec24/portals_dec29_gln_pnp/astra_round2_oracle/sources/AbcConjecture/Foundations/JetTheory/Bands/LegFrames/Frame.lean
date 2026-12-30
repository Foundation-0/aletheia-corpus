module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Legs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LegFrames
open HCone Hadamard Member MemberOrder
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}

theorem exists_move_pair {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hd : φ d ≠ 0) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ coact g (eStar p 0) = φ := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem mem_of_legs (Y : Member a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.fil (finitarySwap p 1 l) (Y.leg s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (indMean fun l => a.fil (finitarySwap p 1 (l + n + 1)) (Y.leg s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have half := hc.mem_of_tendsto hz (.of_forall fun k =>
      indMean_mem (geodesicConvex_of_box hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ half
  exact ⟨lim _ _ (Y.tendsto_legs n).1, lim _ _ (Y.tendsto_legs n).2⟩

theorem smul_mem_inner_nonneg (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ ip z u}, c • z ∈ {z | 0 ≤ ip z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, coneInner_smul_left]
  exact mul_nonneg c.2 hz
theorem box_mem_inner_nonneg (u : M.F) : ∀ z ∈ {z | 0 ≤ ip z u}, ∀ w ∈ {z | 0 ≤ ip z u}, z ⊞₂ w ∈ {z | 0 ≤ ip z u} :=
  fun _ hz _ hw => box_mem (closedConvex_setOf_inner_nonneg u).2 (smul_mem_inner_nonneg u) hz hw

theorem inner_act_leg_eq_zero (X : Member a) (g : FinitaryGL p) {u : M.F}
    (h : ∀ s t, s ≠ t → ip u (X.F (g.1 (vecAt s))) + ip u (X.H (coact g (formAt t))) = 0) (s) :
    ip u (a.fil g (X.leg s)) = 0 := by
  have pair : ∀ s t, s ≠ t → ip u (a.fil g (X.leg s)) + ip u (a.fil g (X.leg t)) = 0 := fun s t hst => by
    refine le_antisymm (Fil.Opp.ip_add_ip_nonpos ((opp_mapFiltration_iff _ _).2 (X.leg_opp hst)) u) ?_
    rw [fil_leg, fil_leg, coneInner_smul_right, coneInner_smul_right, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, coneInner_box_superadditive u (X.F (g.1 (vecAt s))) (X.H (coact g (formAt s))),
      coneInner_box_superadditive u (X.F (g.1 (vecAt t))) (X.H (coact g (formAt t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := exists_two_other s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem exists_far (g : FinitaryGL p) {n : ℕ} (hn : ∀ i < n, coact g (eStar p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, coact (g * finitarySwap p 1 l) (formAt s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (FinitaryGL.coact_eStar g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, coact (g * finitarySwap p 1 l) (eStar p j) = coact g (eStar p (Equiv.swap 1 l j)) := fun j => by
    rw [← coact_finitaryPerm_dualBasis _ (swap_fin 1 l)]
    rfl
  have h₀ : coact (g * finitarySwap p 1 l) (eStar p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : coact (g * finitarySwap p 1 l) (eStar p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), eStar_e, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • coact (g * finitarySwap p 1 l) (eStar p 0) (e p i) - coact (g * finitarySwap p 1 l) (eStar p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : EquivariantHom a b)
theorem fil_injective : Function.Injective i.fil := (isometry_mapFiltration₃ _ _).injective
theorem fil_mem_range {z : N.F} (h : z ∈ Set.range i.fil) (g : FinitaryGL p) : b.fil g z ∈ Set.range i.fil := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.fil_act g x⟩
theorem isClosed_range : IsClosed (Set.range i.fil) := (isometry_mapFiltration₃ _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_range (c : ℝ≥0) : ∀ z ∈ Set.range i.fil, c • z ∈ Set.range i.fil := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mapFiltration_smul₃ _ _ c x⟩
theorem box_mem_range : ∀ z ∈ Set.range i.fil, ∀ w ∈ Set.range i.fil, z ⊞₂ w ∈ Set.range i.fil := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, mapFiltration_box₂ _ _ x y⟩
variable {Y : Member b} (hf : Y.f 0 ∈ Set.range i.fil) (hh : Y.h 0 ∈ Set.range i.fil)
include hf in
theorem F_mem_range {v : Vec p} (hv : v ≠ 0) : Y.F v ∈ Set.range i.fil := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hv
  obtain ⟨g, hg, -⟩ := exists_move_pair (d := v) (finForm_eStar j) hj
  rw [← Y.F_smul _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.F_g g _ (e_ne_zero 0)]
  exact fil_mem_range i hf g
include hh in
theorem H_mem_range {φ : Form p} (hφ : FinForm p φ) : Y.H φ ∈ Set.range i.fil := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_move_pair (d := v) hφ hv
  rw [← hg, ← Y.H_g g _ (finForm_eStar 0)]
  exact fil_mem_range i hh g
include hf hh in
theorem isMember_invFun :
    IsMember a (fun v => Function.invFun i.fil (Y.F v)) fun φ => Function.invFun i.fil (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.fil (Function.invFun i.fil (Y.F v)) = Y.F v := fun hv =>
    Function.invFun_eq (F_mem_range i hf hv)
  have H : ∀ {φ}, FinForm p φ → i.fil (Function.invFun i.fil (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (H_mem_range i hh hφ)
  have ip_eq : ∀ x y, ip x y = ip (i.fil x) (i.fil y) := fun x y => (inner_mapFiltration₂ _ _ x y).symm
  have box : ∀ x y, i.fil (x ⊞₂ y) = i.fil x ⊞₂ i.fil y := mapFiltration_box₂ _ _
  have F₀ := F (e_ne_zero 0)
  have F₁ := F (e_ne_zero 1)
  have H₀ := H (finForm_eStar 0)
  have H₁ := H (finForm_eStar 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := vecAt_one (p := p) ▸ vecAt_ne_zero _
  have H₀₁ : FinForm p (eStar p 0 + eStar p 1) := by simpa [toForm_add] using finForm_toForm F₀₁
  refine ⟨fun g d hd => fil_injective i ?_, fun g φ hφ => fil_injective i ?_, fun c d hc => by rw [Y.F_smul c d hc],
    fun c φ hc => by rw [Y.H_smul c φ hc], ?_, ?_, ?_, ?_, ?_, fil_injective i ?_, fil_injective i ?_⟩
  · rw [i.fil_act, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.F_g g d hd]
  · rw [i.fil_act, H hφ, H (hφ.coact g), Y.H_g g φ hφ]
  · exact (mean_mapFiltration₂ _ (i.lg Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (opp_mapFiltration_iff _ (i.lg Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.opp :)
  · rw [ip_eq, F₀, F₁, Y.inner_F_F_eq_zero]
  · rw [ip_eq, F₀, H₁, Y.inner_F_H_eq_zero]
  · rw [ip_eq, H₀, H₁, Y.inner_H_H_eq_zero]
  · rw [box, box, F F₀₁, F₀, F₁, Y.flatF]
  · rw [box, box, H H₀₁, H₀, H₁, Y.flatH]
end Descent
theorem exists_mapEquivariant_eqv (i : EquivariantHom a b) {Y : Member b} (h : ∀ s, Y.leg s ∈ Set.range i.fil) :
    ∃ Z : Member a, (Z.mapH i).Eqv Y := by
  obtain ⟨hf, hh⟩ := mem_of_legs Y (isClosed_range i) (smul_mem_range i) (box_mem_range i) 0
    fun l _ s => fil_mem_range i (h s) _
  exact ⟨(isMember_invFun i hf hh).member, Function.invFun_eq hf, Function.invFun_eq hh⟩

end AbcFoundations.JetTheory.LegFrames
