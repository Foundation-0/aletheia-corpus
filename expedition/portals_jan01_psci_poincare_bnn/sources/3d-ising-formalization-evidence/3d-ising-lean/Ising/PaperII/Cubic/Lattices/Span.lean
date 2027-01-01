import Ising.PaperII.Cubic.Lattices.Translate

/-!
# Spans and parity of connected even multiplicities (stage AB, Lemma 2.3)

`manuscript/cubic_ising_ams.tex`, Lemma 2.3 (`lem:span`, tex 225-246).

For an edge multiplicity `ν` of `𝕃_d`, a direction `i` and `a ∈ ℤ`, `cubAB_cross ν i a` is the
multiplicity crossing the cut `{v : v_i ≤ a}`: every crossing edge has direction `i` and lower end
at coordinate `a`. Then
* `α_i(ν) = Σ_{min v_i ≤ a < max v_i} cross(a)` (`cubAB_alpha_eq_sum_cross`);
* if `ν` is even, every `cross(a)` is even (`cubAB_even_cross`): sum the incident multiplicities
  over the support vertices with `v_i ≤ a`;
* if `ν` is connected, `cross(a) > 0` for `min v_i ≤ a < max v_i` (`cubAB_cross_pos`);
* hence `s_i(ν) ≤ α_i(ν)` for connected `ν`, and `α_i(ν) ≥ 2 s_i(ν)`, `α_i(ν)` even and
  `|ν| ≥ 2 Σ_i s_i(ν)` for connected even `ν`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The multiplicity `Σ ν_b` of the bonds `b = (v, i)` with `v_i = a`: the edges crossing the
cut between `{v : v_i ≤ a}` and `{v : v_i > a}`. -/
def cubAB_cross {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) (a : ℤ) : ℕ :=
  ∑ b ∈ ν.support.filter (fun b ↦ b.2 = i ∧ b.1 i = a), ν b

/-- The `i`-th coordinate of the upper end `v + e_j` of a bond is `v_i + [i = j]`. -/
theorem cubAB_sp_upper_apply {d : ℕ} (v : Fin d → ℤ) (i j : Fin d) :
    (v + cubAB_unit d j) i = v i + if i = j then 1 else 0 := by
  simp [cubAB_unit_apply]

/-- The two ends `v` and `v + e_j` of a bond are distinct. -/
theorem cubAB_sp_ends_ne {d : ℕ} (b : cubAB_Bond d) : b.1 ≠ b.1 + cubAB_unit d b.2 := by
  intro h
  have h' := congrFun h b.2
  simp [cubAB_unit_apply] at h'

/-- The incident multiplicity of `ν` at `v` is `Σ_{b ∈ supp ν, v ∈ {b_1, b_1 + e_{b_2}}} ν_b`. -/
theorem cubAB_sp_mult_deg {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (v : Fin d → ℤ) :
    cubAA_multDeg (cubAB_toEdge ν) v =
      ∑ b ∈ ν.support, if v ∈ cubAB_edge b then ν b else 0 := by
  rw [cubAA_multDeg_eq_sum, cubAB_toEdge, Finsupp.sum_mapDomain_index]
  · rfl
  · intro e
    simp
  · intro e m₁ m₂
    split_ifs <;> simp

/-- The directional degree as a sum over the bonds of direction `i`. -/
theorem cubAB_alpha_apply {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    cubAB_alpha ν i = ∑ b ∈ ν.support.filter (fun b ↦ b.2 = i), ν b := by
  rw [cubAB_alpha, Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [Finsupp.single_apply]

/-- `α_i(ν)` is the sum of the crossing multiplicities of the cuts `min v_i ≤ a < max v_i`. -/
theorem cubAB_alpha_eq_sum_cross {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    cubAB_alpha ν i = ∑ a ∈ Finset.Ico (cubAB_lo ν i) (cubAB_hi ν i), cubAB_cross ν i a := by
  rw [cubAB_alpha_apply, ← Finset.sum_fiberwise_of_maps_to (g := fun b ↦ b.1 i)
    (t := Finset.Ico (cubAB_lo ν i) (cubAB_hi ν i))]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [cubAB_cross, Finset.filter_filter]
  · intro b hb
    rw [Finset.mem_filter] at hb
    have h1 : b.1 ∈ cubAB_verts ν := cubAB_mem_verts.2 ⟨b, hb.1, Or.inl rfl⟩
    have h2 : b.1 + cubAB_unit d b.2 ∈ cubAB_verts ν := cubAB_mem_verts.2 ⟨b, hb.1, Or.inr rfl⟩
    have l1 := cubAB_lo_le h1 i
    have l2 := cubAB_le_hi h2 i
    rw [cubAB_sp_upper_apply, hb.2] at l2
    simp only [↓reduceIte] at l2
    rw [Finset.mem_Ico]
    omega

/-- For a bond `b` of the support, the incident multiplicities summed over the support vertices
`v` with `v_i ≤ a` count `ν_b` once for each end of `b` in the half-space `v_i ≤ a`. -/
theorem cubAB_sp_inner {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {b : cubAB_Bond d} (hb : b ∈ ν.support)
    (i : Fin d) (a : ℤ) :
    ∑ v ∈ (cubAB_verts ν).filter (fun v ↦ v i ≤ a), (if v ∈ cubAB_edge b then ν b else 0) =
      (if b.1 i ≤ a then ν b else 0) + (if (b.1 + cubAB_unit d b.2) i ≤ a then ν b else 0) := by
  have hne := cubAB_sp_ends_ne b
  have h1 : ∀ v, (if v ∈ cubAB_edge b then ν b else 0) =
      (if v = b.1 then ν b else 0) + (if v = b.1 + cubAB_unit d b.2 then ν b else 0) := by
    intro v
    simp only [cubAB_edge, Sym2.mem_iff]
    by_cases h₁ : v = b.1
    · subst h₁
      simp [hne]
    · have h₁' : (v = b.1) = False := eq_false h₁
      by_cases h₂ : v = b.1 + cubAB_unit d b.2
      · have h₂' : (v = b.1 + cubAB_unit d b.2) = True := eq_true h₂
        simp only [h₁', h₂', or_true, ↓reduceIte, zero_add]
      · have h₂' : (v = b.1 + cubAB_unit d b.2) = False := eq_false h₂
        simp only [h₁', h₂', or_self, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  have hv1 : b.1 ∈ cubAB_verts ν := cubAB_mem_verts.2 ⟨b, hb, Or.inl rfl⟩
  have hv2 : b.1 + cubAB_unit d b.2 ∈ cubAB_verts ν := cubAB_mem_verts.2 ⟨b, hb, Or.inr rfl⟩
  simp only [Finset.mem_filter, hv1, hv2, true_and]

/-- For an even multiplicity every cut is crossed an even number of times. -/
theorem cubAB_even_cross {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (he : cubAB_IsEven ν) (i : Fin d)
    (a : ℤ) : Even (cubAB_cross ν i a) := by
  have hsum : Even (∑ v ∈ (cubAB_verts ν).filter (fun v ↦ v i ≤ a),
      cubAA_multDeg (cubAB_toEdge ν) v) := Finset.even_sum _ fun v _ ↦ he v
  simp only [cubAB_sp_mult_deg] at hsum
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b hb ↦ cubAB_sp_inner hb i a,
    ← Finset.sum_filter_add_sum_filter_not ν.support (fun b ↦ b.2 = i ∧ b.1 i = a)] at hsum
  have hc : ∑ b ∈ ν.support.filter (fun b ↦ b.2 = i ∧ b.1 i = a),
      ((if b.1 i ≤ a then ν b else 0) + (if (b.1 + cubAB_unit d b.2) i ≤ a then ν b else 0)) =
      cubAB_cross ν i a := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨-, hb2, hb1⟩ := Finset.mem_filter.1 hb
    rw [cubAB_sp_upper_apply, hb2, hb1]
    simp
  have hn : Even (∑ b ∈ ν.support.filter (fun b ↦ ¬ (b.2 = i ∧ b.1 i = a)),
      ((if b.1 i ≤ a then ν b else 0) + (if (b.1 + cubAB_unit d b.2) i ≤ a then ν b else 0))) := by
    refine Finset.even_sum _ fun b hb ↦ ?_
    obtain ⟨-, hb⟩ := Finset.mem_filter.1 hb
    have hiff : (b.1 + cubAB_unit d b.2) i ≤ a ↔ b.1 i ≤ a := by
      rw [cubAB_sp_upper_apply]
      by_cases hj : i = b.2
      · have : b.1 i ≠ a := fun h ↦ hb ⟨hj.symm, h⟩
        simp only [← hj, ↓reduceIte]
        omega
      · simp only [hj, ↓reduceIte, add_zero]
    by_cases hl : b.1 i ≤ a
    · simp only [hl, hiff.2 hl, ↓reduceIte]
      exact ⟨ν b, rfl⟩
    · simp only [hl, mt hiff.1 hl, ↓reduceIte]
      exact ⟨0, rfl⟩
  rw [hc] at hsum
  exact (Nat.even_add.1 hsum).2 hn

/-- For a connected multiplicity every cut `min v_i ≤ a < max v_i` is crossed. -/
theorem cubAB_cross_pos {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hc : cubAB_IsConn ν) {i : Fin d}
    {a : ℤ} (h₁ : cubAB_lo ν i ≤ a) (h₂ : a < cubAB_hi ν i) : 0 < cubAB_cross ν i a := by
  have hne : (cubAB_verts ν).Nonempty := by
    by_contra h
    simp only [cubAB_lo, cubAB_hi, h, ↓reduceDIte] at h₁ h₂
    omega
  have hν : ν ≠ 0 := cubAB_verts_nonempty_iff.1 hne
  obtain ⟨u, hu, hui⟩ := cubAB_exists_lo hν i
  obtain ⟨w, hw, hwi⟩ := cubAB_exists_hi hν i
  rw [cubAB_verts_eq] at hu hw
  obtain ⟨p⟩ := hc u hu w hw
  obtain ⟨x, -, hx, hy⟩ := p.exists_boundary_dart {y | y i ≤ a}
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega)
  simp only [Set.mem_ofPred_eq, not_le] at hx hy
  have hadj := x.adj
  rw [SimpleGraph.fromEdgeSet_adj] at hadj
  have hmem : s(x.fst, x.snd) ∈ (ν.mapDomain cubAB_edge).support := hadj.1
  rw [Finsupp.mapDomain_support_of_injective (cubAB_edge_injective d), Finset.mem_image] at hmem
  obtain ⟨b, hb, hbe⟩ := hmem
  rcases Sym2.eq_iff.1 hbe with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have h3 := congrFun e2 i
    rw [cubAB_sp_upper_apply, e1] at h3
    have hj : i = b.2 := by
      by_contra hj
      simp only [hj, ↓reduceIte, add_zero] at h3
      omega
    have hba : b.1 i = a := by
      simp only [hj, ↓reduceIte] at h3
      rw [e1]
      rw [← hj] at h3
      omega
    have hmem : b ∈ ν.support.filter (fun b ↦ b.2 = i ∧ b.1 i = a) :=
      Finset.mem_filter.2 ⟨hb, hj.symm, hba⟩
    have hpos : 0 < ν b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hb)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  · have h3 := congrFun e2 i
    rw [cubAB_sp_upper_apply, e1] at h3
    split_ifs at h3 <;> omega

/-- For a connected multiplicity, `s_i(ν) ≤ α_i(ν)`. -/
theorem cubAB_span_le_alpha {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hc : cubAB_IsConn ν) (i : Fin d) :
    cubAB_span ν i ≤ cubAB_alpha ν i := by
  rw [cubAB_alpha_eq_sum_cross]
  calc cubAB_span ν i = ∑ _a ∈ Finset.Ico (cubAB_lo ν i) (cubAB_hi ν i), 1 := by
        rw [Finset.sum_const, Int.card_Ico, smul_eq_mul, mul_one, cubAB_span]
    _ ≤ _ := Finset.sum_le_sum fun a ha ↦
        cubAB_cross_pos hc (Finset.mem_Ico.1 ha).1 (Finset.mem_Ico.1 ha).2

/-- Every directional degree of an even multiplicity is even. -/
theorem cubAB_even_alpha {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (he : cubAB_IsEven ν) (i : Fin d) :
    Even (cubAB_alpha ν i) := by
  rw [cubAB_alpha_eq_sum_cross]
  exact Finset.even_sum _ fun a _ ↦ cubAB_even_cross he i a

/-- For a connected even multiplicity, `α_i(ν) ≥ 2 s_i(ν)`. -/
theorem cubAB_two_mul_span_le_alpha {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hc : cubAB_IsConn ν)
    (he : cubAB_IsEven ν) (i : Fin d) : 2 * cubAB_span ν i ≤ cubAB_alpha ν i := by
  rw [cubAB_alpha_eq_sum_cross]
  calc 2 * cubAB_span ν i = ∑ _a ∈ Finset.Ico (cubAB_lo ν i) (cubAB_hi ν i), 2 := by
        rw [Finset.sum_const, Int.card_Ico, smul_eq_mul, mul_comm, cubAB_span]
    _ ≤ _ := Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨r, hr⟩ := cubAB_even_cross he i a
        have := cubAB_cross_pos hc (Finset.mem_Ico.1 ha).1 (Finset.mem_Ico.1 ha).2
        omega

/-- For a connected even multiplicity, `|ν| ≥ 2 Σ_i s_i(ν)`. -/
theorem cubAB_two_mul_sum_span_le_degree {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hc : cubAB_IsConn ν)
    (he : cubAB_IsEven ν) : 2 * ∑ i, cubAB_span ν i ≤ ν.degree := by
  rw [← cubAB_degree_alpha, Finsupp.degree_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ cubAB_two_mul_span_le_alpha hc he i

end

end Ising3D
