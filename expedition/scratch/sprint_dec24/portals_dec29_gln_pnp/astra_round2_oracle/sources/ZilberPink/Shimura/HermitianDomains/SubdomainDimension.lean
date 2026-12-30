import ZilberPink.Shimura.HermitianDomains.RationalSubspaceSpans
import ZilberPink.Shimura.Counting.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
open Complex Filter Topology
variable {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y b : CoordVector D.n ℝ}

variable (D y) in
def xiLinearMap : CoordVector D.n ℝ →ₗ[ℝ] CoordVector D.n ℂ where
  toFun := Lie.xi D.L y
  map_add' a b := funext fun i => by simp [Lie.xi, Lie.br, cc, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.xi, Lie.br, cc, mulVec_smul]; ring
theorem xi_re₂ (b : CoordVector D.n ℝ) (i) : (Lie.xi D.L y b i).re = b i := by
  simp [Lie.xi, cc]
theorem xi_injective : Function.Injective (Lie.xi D.L y) :=
  fun a b e => funext fun i => by rw [← xi_re₂ (y := y) a, e, xi_re₂]
theorem adComplex_mulVec_add_I_smul (u v : CoordVector D.n ℝ) : D.aC y *ᵥ (cc u + I • cc v) = cc (ad D.L ℝ y *ᵥ u) + I • cc (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, LieLatticeDatum.aC, ad_cc, ← cc_mul, ← cc_mul]
theorem pm_mulVec_xi_eq_self (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.xi D.L y b = Lie.xi D.L y b := by
  rw [LieLatticeDatum.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.xi, Lie.br, adComplex_mulVec_add_I_smul, adComplex_mulVec_add_I_smul, ad_ad_eq_neg_of_mem_cartanComplement h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [cc]; ring) (by simp [cc]; ring)
theorem exists_near_sub_mem_iff (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) (ch : N.ChartAndRealFlows) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨k1, -, -, -, -, -, k2⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • xiLinearMap D y b := by
    rw [LieLatticeDatum.co, show D.pm y *ᵥ cc y = 0 by rw [LieLatticeDatum.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      LieLatticeDatum.aC, ad_self, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • xiLinearMap D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (xiLinearMap D y) t b ▸ pm_mulVec_xi_eq_self h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, x2⟩, x3⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := k1.surjOn ((co D y h).1.ge x2)
  obtain rfl := xi_injective ((((co D y h).2.2 c c1).1.symm.trans x3).trans (map_smul (xiLinearMap D y) t b).symm)
  exact ⟨_, x1, x2, fun W w w' => ((k2 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem killingForm_cartanInvolution_neg (h : y ∈ D.X) {w : CoordVector D.n ℝ} (w0 : w ≠ 0) :
    w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos w0
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem md_le_md_of_Nor (h : D.Nor U y) (a : x ∈ D.X) : D.md U x ≤ D.md U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨bracket_mem_of_mem_realSpan h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := killingForm_cartanInvolution_neg h.1 z0
  have h2 := killingForm_cartanInvolution_neg a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [ad_ad_eq_neg_of_mem_cartanComplement a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem Nor_of_mem_ws₂ (h : D.Nor U y) (a : x ∈ D.ws U y) : D.Nor U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, ad_add, add_mulVec]
  exact add_mem (subalgebra_realSpan h.2.1 _ a.2 _ (ratCast_mem_realSpan_of_mem c)) (h.2.2 z c)⟩
theorem ws_subset_ws_of_realSpan_inf_le (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) {V : RationalSubspace₃ D.n} (h : D.Nor U y) (h' : D.Nor V y) (l : rs U ⊓ D.pp y ≤ rs V) :
    D.ws U y ⊆ D.ws V y := by
  intro x a
  obtain ⟨b, b1, b2⟩ := coord hc co h.1 a.1
  exact ⟨a.1, (b2 _ (subalgebra_realSpan h'.2.1) (bracket_mem_of_mem_realSpan h'.2.2)).2 (l ⟨(b2 _ (subalgebra_realSpan h.2.1) (bracket_mem_of_mem_realSpan h.2.2)).1 a.2, b1⟩)⟩

theorem subdomain_dimension_of_domainChartAgreement (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) (ch : N.ChartAndRealFlows) : F.L9 := by
  refine fun D U y h => ⟨fun x a => ⟨Nor_of_mem_ws₂ h a, (md_le_md_of_Nor h a.1).antisymm (md_le_md_of_Nor (Nor_of_mem_ws₂ h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 o1 o2 f k s => ?_⟩
  · have l : rs U ⊓ D.pp y ≤ rs V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, x2⟩ := exists_near_sub_mem_iff hc co ch h.1 univ_mem a.2
      exact ⟨(x2 _ (subalgebra_realSpan h'.2.1) (bracket_mem_of_mem_realSpan h'.2.2)).1 (s ⟨x1, (x2 _ (subalgebra_realSpan h.2.1) (bracket_mem_of_mem_realSpan h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (ws_subset_ws_of_realSpan_inf_le hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_realSpan_inf_cartanComplement h, finrank_realSpan_inf_cartanComplement h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z k1 k2 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.Nor (V S) y ∧ S = D.ws (V S) y := fun S a c =>
    have m := (k2 S a).le c
    ⟨Nor_of_mem_ws₂ (k1 S a) m, (k2 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((rs (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((k2 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((k2 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (rs (V S)).comap (rs U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, x3⟩, x1, x2⟩ := exists_near_sub_mem_iff hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (o1.mem_nhds o2) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (x2 _ (subalgebra_realSpan h.2.1) (bracket_mem_of_mem_realSpan h.2.2)).2 b.2.1⟩
      obtain ⟨n1, n2⟩ := n S a (x3 S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, x3 S a c⟩),
        (x2 _ (subalgebra_realSpan n1.2.1) (bracket_mem_of_mem_realSpan n1.2.2)).1 (n2.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (ws_subset_ws_of_realSpan_inf_le hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end ShimuraZilberPink.L
