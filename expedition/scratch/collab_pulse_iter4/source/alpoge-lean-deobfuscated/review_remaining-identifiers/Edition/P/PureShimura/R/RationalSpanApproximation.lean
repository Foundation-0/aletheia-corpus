/- Reading edition
Proves that real spans of rational subspaces are approximated by positive multiples of
integer vectors, building adapted dual coordinates through successive filtration steps and
assembling them into a projective approximation statement.
-/

import P.PureShimura.E.ExponentialAndLocalTransitivityInputs

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura2.N.RationalApproximation2
open Filter Topology
variable {n : ℕ}

def frameZeroSet (z : Vec2 n ℤ) : Vec2 n ℝ := countable_algebraicClosure_rat (matrixCentralizer z)
theorem mem_real_span_iff_rho_add_central {U : RationalSubspace n} {x : Vec2 n ℚ} (h : x ∈ U) : countable_algebraicClosure_rat x ∈ project2 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem realSpan_le_iff {U U' : RationalSubspace n} (h : U ≤ U') : project2 U ≤ project2 U' := Submodule.span_mono (Set.image_mono h)
theorem cast_add3 (x y : Vec2 n ℚ) : countable_algebraicClosure_rat (x + y) = countable_algebraicClosure_rat x + countable_algebraicClosure_rat y := funext fun _ => Rat.cast_add _ _
theorem ratCast_smul (t : ℚ) (x : Vec2 n ℚ) : countable_algebraicClosure_rat (t • x) = (t : ℝ) • countable_algebraicClosure_rat x := funext fun _ => Rat.cast_mul _ _

theorem exists_rational_ray_near {U : RationalSubspace n} {x : Vec2 n ℝ} (h : x ∈ project2 U) {O : Set (Vec2 n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, matrixCentralizer z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • frameZeroSet z ∈ O := by
  have : x ∈ closure (countable_algebraicClosure_rat '' (U : Set (Vec2 n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, cast_add3 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, ratCast_smul p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : matrixCentralizer (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, matrixCentralizer]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [frameZeroSet, e, ratCast_smul, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem mem_of_sup_span_of_ker {W : Submodule ℝ (Vec2 n ℝ)} {z u : Vec2 n ℝ} {φ : Vec2 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem exists_functional_sep {W : Submodule ℝ (Vec2 n ℝ)} {x : Vec2 n ℝ} (h : x ∉ W) : ∃ φ : Vec2 n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem controlled_approx_of_same_point (S x : Vec2 n ℝ) {O : Set (Vec2 n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem positive_halfspace_mem_nhds (φ : Vec2 n ℝ →ₗ[ℝ] ℝ) {x : Vec2 n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure ExpansionTermIndex {ι : Type} [Fintype ι] (W W' : Submodule ℝ (Vec2 n ℝ)) (N : ι → Vec2 n ℤ) (c : ι → Vec2 n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (frameZeroSet (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (frameZeroSet (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • frameZeroSet (N j) ∈ W
def prob {ι : Type} [Fintype ι] (N : ι → Vec2 n ℤ) (c : ι → Vec2 n ℝ →ₗ[ℝ] ℝ) : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (frameZeroSet (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (Vec2 n ℝ)} {N : ι → Vec2 n ℤ} {c : ι → Vec2 n ℝ →ₗ[ℝ] ℝ}
theorem baseChangeMap_apply (v : Vec2 n ℝ) : prob N c v = v - ∑ j, c j v • frameZeroSet (N j) := by simp [prob, LinearMap.sum_apply]
theorem ExpansionTermIndex.perm_apply_eq_of_fixes_torsion (h : ExpansionTermIndex W₁ W' N c) {v} (hWitness : v ∈ W₁) : prob N c v = v := by simp [baseChangeMap_apply, h.low _ v hWitness]
theorem ExpansionTermIndex.trans4 {N₀ : κ → Vec2 n ℤ} {c₀ : κ → Vec2 n ℝ →ₗ[ℝ] ℝ} (h₀ : ExpansionTermIndex W W₁ N₀ c₀) (h : ExpansionTermIndex W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, frameZeroSet (N₀ j) ∈ W₁) : ExpansionTermIndex W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ prob N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.perm_apply_eq_of_fixes_torsion (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.perm_apply_eq_of_fixes_torsion (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, baseChangeMap_apply, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v hWitness => (congrArg (c₀ j) (h.perm_apply_eq_of_fixes_torsion (le hWitness))).trans (h₀.low j v hWitness), fun j v hWitness => h.low j v (le hWitness)⟩
  rem v hWitness := by
    have := h₀.rem _ (h.rem v hWitness)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, baseChangeMap_apply] using this
theorem expansion_of_single {z : Vec2 n ℤ} {x : Vec2 n ℝ} {φ : Vec2 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (frameZeroSet z) ≠ 0) (x0 : φ x ≠ 0)
    (m : frameZeroSet z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : ExpansionTermIndex W W' (fun _ : Unit => z) fun _ => (φ (frameZeroSet z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v hWitness := mul_eq_zero_of_right _ (h v hWitness)
  rem v hWitness := mem_of_sup_span_of_ker h x0 (le (sub_mem hWitness (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem exists_expansion_in_nhds (V' : RationalSubspace n) (V : RationalSubspace n) : V ≤ V' → ∀ S ∈ project2 V', S ∉ project2 V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → Vec2 n ℤ) (c : _), ExpansionTermIndex (project2 V) (project2 V') N c ∧ ∀ j, matrixCentralizer (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • frameZeroSet (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : Vec2 n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : project2 V' ≤ project2 V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := exists_functional_sep s2
    obtain ⟨z, hOneLeZ2, s, s0, dvd_of_hat_eq_zero, hSpec47⟩ := exists_rational_ray_near s1 (inter_mem o (positive_halfspace_mem_nhds φ (a ▸ one_pos)))
    have := sg φ s0 hSpec47
    exact ⟨Unit, _, _, _, expansion_of_single b this.ne' (a ▸ one_ne_zero) (mem_real_span_iff_rho_add_central hOneLeZ2) h, fun _ =>
      ⟨hOneLeZ2, ⟨s, s0, dvd_of_hat_eq_zero⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, hXNotMem⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := exists_functional_sep hXNotMem
  have b1 : ∀ w ∈ project2 V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have b2 : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, hShiftMem⟩ := controlled_approx_of_same_point S x o
  obtain ⟨z, hOneLeZ2, s, s0, dvd_of_hat_eq_zero, hSpec47⟩ := exists_rational_ray_near (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem hShiftMem (positive_halfspace_mem_nhds φ (by
    rwa [map_add, b2, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 hSpec47
  obtain ⟨ε, ε0, hNhds2⟩ := controlled_approx_of_same_point S (-frameZeroSet z) o
  have m0 : matrixCentralizer z ∈ V ⊔ Submodule.span ℚ {matrixCentralizer z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : frameZeroSet z ∈ project2 (V ⊔ Submodule.span ℚ {matrixCentralizer z}) := mem_real_span_iff_rho_add_central m0
  have up : project2 (V ⊔ Submodule.span ℚ {matrixCentralizer z}) ≤ project2 V ⊔ Submodule.span ℝ {frameZeroSet z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [cast_add3, ratCast_smul]
    exact Submodule.add_mem_sup (mem_real_span_iff_rho_add_central hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have hSNotMemSupSpan : S ∉ project2 (V ⊔ Submodule.span ℚ {matrixCentralizer z}) := fun y => s2 (mem_of_sup_span_of_ker b1 p.ne' (up y) b2)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (b1 _ (mem_real_span_iff_rho_add_central (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 hOneLeZ2)) (S + ε • -frameZeroSet z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (mem_real_span_iff_rho_add_central hOneLeZ2))))
    (fun y => hSNotMemSupSpan ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem hNhds2 (positive_halfspace_mem_nhds (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, b2, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (expansion_of_single b1 p.ne' p.ne' m up).trans4 B (realSpan_le_iff le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨hOneLeZ2, ⟨s, s0, dvd_of_hat_eq_zero⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [baseChangeMap_apply, map_sub, b2, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => hSNotMemSupSpan ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem cone2 : ProjectiveThetaImageInvariance := by
  intro n r V S O hO v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → Vec2 n ℤ) (k : ι → ℕ) (c : _), ExpansionTermIndex ⊥ (project2 (V r)) N c ∧
      ∀ j, k j < r ∧ matrixCentralizer (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • frameZeroSet (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ project2 (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v hWitness => (sub_eq_zero.1 (B.rem v hWitness)).trans (e.sum_comp fun j => c j v • frameZeroSet (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • frameZeroSet (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v hWitness => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ hWitness
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := exists_expansion_in_nhds _ _ (hO r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.trans4 B' bot_le fun j => mem_real_span_iff_rho_add_central (hO (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨b1, b2, hIndexCond, hIndexRel, hIndexSpec⟩ := H j
    exact ⟨b1.trans r.lt_succ_self, b2, hIndexCond, hIndexRel.trans_eq (congrArg (c j) (B'.perm_apply_eq_of_fixes_torsion (realSpan_le_iff (hO b1) (h _ (by omega)).1))).symm,
      fun v hWitness => (congrArg (c j) (B'.perm_apply_eq_of_fixes_torsion (realSpan_le_iff (hO b1.le) hWitness))).trans (hIndexSpec v hWitness)⟩

end PureShimura2.N.RationalApproximation2
