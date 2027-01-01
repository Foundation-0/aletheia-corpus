import Ising.Shared.Lattice.CurrentResponse.Edge

/-!
# Random-current responses: four-source channels (stage U6, P2-PLAQUETTE-CROSSING (P2)-(P6))

For four distinct terminals `v₀, ..., v₃`, every component of the trace of a pair of currents
with sources `({v₀, v₁, v₂, v₃}, ∅)` contains an even number of terminals, so the terminals are
partitioned in exactly one of the patterns `01|23`, `03|12`, `02|13` or all connected
(`curResp_four_classify`). Switching each pair into the sourceless current gives the channel
identities in their general form, without any symmetry of the terminals:

* `curResp_channels` (locked): `c₀₁₂₃ = X₀₁ + X₀₃ + Y + Z`, `c₀₁c₂₃ = X₀₁ + Z`,
  `c₀₃c₁₂ = X₀₃ + Z`, `c₀₂c₁₃ = Y + Z`;
* `curResp_crossing_defect` (locked): `c₀₁₂₃ - c₀₁c₂₃ - c₀₃c₁₂ + c₀₂c₁₃ = 2Y`, and the
  all-connected amplitude of the pair `(01, 23)` of two-source currents is `Z` (P5).
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

open Classical in
/-- **The four-terminal classification.** If every component of `G` contains an even number of
the four distinct terminals, the terminals are partitioned in exactly one of the patterns
`01|23`, `03|12`, `02|13`, all connected, and `v₂ ↔ v₃` (resp. `v₁ ↔ v₂`, `v₁ ↔ v₃`) holds
exactly in the patterns `01|23` (resp. `03|12`, `02|13`) and all connected. -/
theorem curResp_four_classify (G : SimpleGraph V) (v : Fin 4 → V) (hv : Function.Injective v)
    (h : ∀ x, Even #{w ∈ ({v 0, v 1, v 2, v 3} : Finset V) | G.Reachable x w}) :
    (curResp_split (v 0) (v 1) (v 2) (v 3) G ∨ curResp_split (v 0) (v 3) (v 1) (v 2) G ∨
      curResp_split (v 0) (v 2) (v 1) (v 3) G ∨ curResp_allConn v G) ∧
    (G.Reachable (v 2) (v 3) ↔
      curResp_split (v 0) (v 1) (v 2) (v 3) G ∨ curResp_allConn v G) ∧
    (G.Reachable (v 1) (v 2) ↔
      curResp_split (v 0) (v 3) (v 1) (v 2) G ∨ curResp_allConn v G) ∧
    (G.Reachable (v 1) (v 3) ↔
      curResp_split (v 0) (v 2) (v 1) (v 3) G ∨ curResp_allConn v G) := by
  have hd : [v 0, v 1, v 2, v 3].Nodup := by
    simp [hv.eq_iff]
  have h0 := h (v 0)
  have h1 := h (v 1)
  have h2 := h (v 2)
  have h3 := h (v 3)
  rw [SwitchingAux.card_filter_four _ hd, Nat.even_iff] at h0 h1 h2 h3
  unfold curResp_split curResp_allConn
  simp only [← SimpleGraph.ConnectedComponent.eq] at h0 h1 h2 h3 ⊢
  generalize G.connectedComponentMk (v 0) = c₀ at h0 h1 h2 h3 ⊢
  generalize G.connectedComponentMk (v 1) = c₁ at h0 h1 h2 h3 ⊢
  generalize G.connectedComponentMk (v 2) = c₂ at h0 h1 h2 h3 ⊢
  generalize G.connectedComponentMk (v 3) = c₃ at h0 h1 h2 h3 ⊢
  by_cases e01 : c₀ = c₁ <;> by_cases e02 : c₀ = c₂ <;> by_cases e03 : c₀ = c₃ <;>
    by_cases e12 : c₁ = c₂ <;> by_cases e13 : c₁ = c₃ <;> by_cases e23 : c₂ = c₃ <;>
    simp_all [eq_comm]

omit [DecidableEq V] in
/-- The four pattern events are pairwise exclusive. -/
theorem curResp_four_disjoint (G : SimpleGraph V) (v : Fin 4 → V) :
    ¬ (curResp_split (v 0) (v 1) (v 2) (v 3) G ∧ (curResp_split (v 0) (v 3) (v 1) (v 2) G ∨
      curResp_split (v 0) (v 2) (v 1) (v 3) G ∨ curResp_allConn v G)) ∧
    ¬ (curResp_split (v 0) (v 3) (v 1) (v 2) G ∧ (curResp_split (v 0) (v 2) (v 1) (v 3) G ∨
      curResp_allConn v G)) ∧
    ¬ (curResp_split (v 0) (v 2) (v 1) (v 3) G ∧ curResp_allConn v G) ∧
    ¬ (curResp_split (v 0) (v 1) (v 2) (v 3) G ∧ curResp_allConn v G) ∧
    ¬ (curResp_split (v 0) (v 3) (v 1) (v 2) G ∧ curResp_allConn v G) := by
  unfold curResp_split curResp_allConn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h01, -, h02⟩, ⟨-, -, h01'⟩ | ⟨-, -, h01'⟩ | ⟨-, h02', -⟩⟩
    · exact h01' h01
    · exact h01' h01
    · exact h02 h02'
  · rintro ⟨⟨h03, -, h01⟩, ⟨h02, h13, -⟩ | ⟨h01', -, -⟩⟩
    · exact h01 (h03.trans h13.symm)
    · exact h01 h01'
  · rintro ⟨⟨-, -, h01⟩, h01', -, -⟩
    exact h01 h01'
  · rintro ⟨⟨-, -, h02⟩, -, h02', -⟩
    exact h02 h02'
  · rintro ⟨⟨-, -, h01⟩, h01', -, -⟩
    exact h01 h01'

open Classical in
/-- The traces of pairs of currents with sources `({v₀, v₁, v₂, v₃}, ∅)` satisfy the parity
hypothesis of the classification. -/
theorem curResp_four_even (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : Fin 4 → V)
    (n₁ n₂ : E → ℕ) (h₁ : currentSources E n₁ = {v 0, v 1, v 2, v 3})
    (h₂ : currentSources E n₂ = ∅) (x : V) :
    Even (({v 0, v 1, v 2, v 3} : Finset V).filter
      fun w ↦ (currentGraph E (n₁ + n₂)).Reachable x w).card := by
  classical
  have hsrc : currentSources E (n₁ + n₂) = ↑({v 0, v 1, v 2, v 3} : Finset V) := by
    rw [currentSources_add, h₁, h₂]
    simp
  convert even_card_sources_reachable E hE (n₁ + n₂) _ hsrc x

omit [DecidableEq V] in
/-- `{x, y} Δ {z, w} = {v₀, v₁, v₂, v₃}` for the three pairings of four distinct terminals. -/
theorem curResp_pair_symmDiff (v : Fin 4 → V) (hv : Function.Injective v) :
    symmDiff ({v 0, v 1} : Set V) {v 2, v 3} = {v 0, v 1, v 2, v 3} ∧
      symmDiff ({v 0, v 3} : Set V) {v 1, v 2} = {v 0, v 1, v 2, v 3} ∧
      symmDiff ({v 0, v 2} : Set V) {v 1, v 3} = {v 0, v 1, v 2, v 3} := by
  have h : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := fun i j hij h ↦ hij (hv h)
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext x
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> aesop
    · rintro (rfl | rfl | rfl | rfl) <;> simp_all [eq_comm]

/-- `⟨σ_x σ_y⟩ ⟨σ_z σ_w⟩ = W^{xyzw, ∅}[z ↔ w] / Z_∅²` for two disjoint pairs of terminals. -/
theorem curResp_pair_product (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {x y z w : V}
    (hxy : x ≠ y) (hzw : z ≠ w) (hx : x ∈ Vs) (hy : y ∈ Vs) (hz : z ∈ Vs) (hw : w ∈ Vs)
    (Q : Set V) (hQ : symmDiff ({x, y} : Set V) {z, w} = Q) :
    curResp_corr Vs E J {x, y} * curResp_corr Vs E J {z, w} =
      doubleCurrentWeight E J Q ∅ (fun G ↦ G.Reachable z w) / currentSum E J ∅ ^ 2 := by
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e h ↦ (hE e h).1
  have _ := hxy
  rw [curResp_corr_eq Vs E J hE hJ _ (curResp_pair_subset hx hy),
    curResp_corr_eq Vs E J hE hJ _ (curResp_pair_subset hz hw), Finset.coe_pair,
    Finset.coe_pair]
  have hsw := doubleCurrentWeight_switch E J hE' hJ {x, y} z w hzw fun _ ↦ True
  rw [doubleCurrentWeight_true E J hJ, hQ] at hsw
  simp only [true_and] at hsw
  rw [div_mul_div_comm, hsw, sq]

/-- **Four-source channels (P2), (P3).** For four distinct terminals `v₀, ..., v₃` of `Vs`:
`c₀₁₂₃ = X₀₁ + X₀₃ + Y + Z` and `c₀₁c₂₃ = X₀₁ + Z`, `c₀₃c₁₂ = X₀₃ + Z`, `c₀₂c₁₃ = Y + Z`, where
`X₀₁ = chan(01|23)`, `X₀₃ = chan(03|12)`, `Y = chan(02|13)`, `Z = chan(all connected)`. -/
theorem curResp_channels (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) (v : Fin 4 → V)
    (hv : Function.Injective v) (hVs : ∀ i, v i ∈ Vs) :
    curResp_corr Vs E J {v 0, v 1, v 2, v 3} =
        curResp_chan E J v (curResp_split (v 0) (v 1) (v 2) (v 3)) +
          curResp_chan E J v (curResp_split (v 0) (v 3) (v 1) (v 2)) +
          curResp_chan E J v (curResp_split (v 0) (v 2) (v 1) (v 3)) +
          curResp_chan E J v (curResp_allConn v) ∧
      curResp_corr Vs E J {v 0, v 1} * curResp_corr Vs E J {v 2, v 3} =
        curResp_chan E J v (curResp_split (v 0) (v 1) (v 2) (v 3)) +
          curResp_chan E J v (curResp_allConn v) ∧
      curResp_corr Vs E J {v 0, v 3} * curResp_corr Vs E J {v 1, v 2} =
        curResp_chan E J v (curResp_split (v 0) (v 3) (v 1) (v 2)) +
          curResp_chan E J v (curResp_allConn v) ∧
      curResp_corr Vs E J {v 0, v 2} * curResp_corr Vs E J {v 1, v 3} =
        curResp_chan E J v (curResp_split (v 0) (v 2) (v 1) (v 3)) +
          curResp_chan E J v (curResp_allConn v) := by
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e h ↦ (hE e h).1
  have hne : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := fun i j hij h ↦ hij (hv h)
  obtain ⟨hQ1, hQ2, hQ3⟩ := curResp_pair_symmDiff v hv
  set Q : Set V := {v 0, v 1, v 2, v 3} with hQ
  have hcl : ∀ n₁ n₂ : E → ℕ, currentSources E n₁ = Q → currentSources E n₂ = ∅ → _ :=
    fun n₁ n₂ h₁ h₂ ↦ curResp_four_classify (currentGraph E (n₁ + n₂)) v hv
      (curResp_four_even E hE' v n₁ n₂ h₁ h₂)
  have hdj := fun G ↦ curResp_four_disjoint (V := V) G v
  -- the four-way split of `True`
  have s1 := SwitchingAux.weight_add E J hJ Q ∅ (fun _ ↦ True)
    (curResp_split (v 0) (v 1) (v 2) (v 3))
    (fun G ↦ curResp_split (v 0) (v 3) (v 1) (v 2) G ∨ curResp_split (v 0) (v 2) (v 1) (v 3) G ∨
      curResp_allConn v G)
    fun n₁ n₂ h₁ h₂ ↦ ⟨by simpa using (hcl n₁ n₂ h₁ h₂).1, (hdj _).1⟩
  have s2 := SwitchingAux.weight_add E J hJ Q ∅
    (fun G ↦ curResp_split (v 0) (v 3) (v 1) (v 2) G ∨ curResp_split (v 0) (v 2) (v 1) (v 3) G ∨
      curResp_allConn v G)
    (curResp_split (v 0) (v 3) (v 1) (v 2))
    (fun G ↦ curResp_split (v 0) (v 2) (v 1) (v 3) G ∨ curResp_allConn v G)
    fun _ _ _ _ ↦ ⟨Iff.rfl, (hdj _).2.1⟩
  have s3 := SwitchingAux.weight_add E J hJ Q ∅
    (fun G ↦ curResp_split (v 0) (v 2) (v 1) (v 3) G ∨ curResp_allConn v G)
    (curResp_split (v 0) (v 2) (v 1) (v 3)) (curResp_allConn v)
    fun _ _ _ _ ↦ ⟨Iff.rfl, (hdj _).2.2.1⟩
  -- the three pair products
  have p1 := SwitchingAux.weight_add E J hJ Q ∅ (fun G ↦ G.Reachable (v 2) (v 3))
    (curResp_split (v 0) (v 1) (v 2) (v 3)) (curResp_allConn v)
    fun n₁ n₂ h₁ h₂ ↦ ⟨(hcl n₁ n₂ h₁ h₂).2.1, (hdj _).2.2.2.1⟩
  have p2 := SwitchingAux.weight_add E J hJ Q ∅ (fun G ↦ G.Reachable (v 1) (v 2))
    (curResp_split (v 0) (v 3) (v 1) (v 2)) (curResp_allConn v)
    fun n₁ n₂ h₁ h₂ ↦ ⟨(hcl n₁ n₂ h₁ h₂).2.2.1, (hdj _).2.2.2.2⟩
  have p3 := SwitchingAux.weight_add E J hJ Q ∅ (fun G ↦ G.Reachable (v 1) (v 3))
    (curResp_split (v 0) (v 2) (v 1) (v 3)) (curResp_allConn v)
    fun n₁ n₂ h₁ h₂ ↦ ⟨(hcl n₁ n₂ h₁ h₂).2.2.2, (hdj _).2.2.1⟩
  have hc4 : curResp_corr Vs E J {v 0, v 1, v 2, v 3} =
      doubleCurrentWeight E J Q ∅ (fun _ ↦ True) / currentSum E J ∅ ^ 2 := by
    have hsub : ({v 0, v 1, v 2, v 3} : Finset V) ⊆ Vs := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hVs _
    rw [curResp_corr_eq Vs E J hE hJ _ hsub, doubleCurrentWeight_true E J hJ]
    have hZ := (currentSum_empty_pos E J hJ).ne'
    have hco : ((({v 0, v 1, v 2, v 3} : Finset V)) : Set V) = Q := by
      rw [hQ]
      simp
    rw [hco]
    field_simp
  unfold curResp_chan
  rw [← hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc4, s1, s2, s3]
    ring
  · rw [curResp_pair_product Vs E J hE hJ (hne 0 1 (by decide)) (hne 2 3 (by decide))
      (hVs 0) (hVs 1) (hVs 2) (hVs 3) Q hQ1, p1]
    ring
  · rw [curResp_pair_product Vs E J hE hJ (hne 0 3 (by decide)) (hne 1 2 (by decide))
      (hVs 0) (hVs 3) (hVs 1) (hVs 2) Q hQ2, p2]
    ring
  · rw [curResp_pair_product Vs E J hE hJ (hne 0 2 (by decide)) (hne 1 3 (by decide))
      (hVs 0) (hVs 2) (hVs 1) (hVs 3) Q hQ3, p3]
    ring

/-- **The crossing defect (P4), symmetry-free form.**
`c₀₁₂₃ - c₀₁c₂₃ - c₀₃c₁₂ + c₀₂c₁₃ = 2 chan(02|13)`; and the all-connected amplitude of a pair of
two-source currents equals `Z` (P5). -/
theorem curResp_crossing_defect (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) (v : Fin 4 → V)
    (hv : Function.Injective v) (hVs : ∀ i, v i ∈ Vs) :
    curResp_corr Vs E J {v 0, v 1, v 2, v 3} -
        curResp_corr Vs E J {v 0, v 1} * curResp_corr Vs E J {v 2, v 3} -
        curResp_corr Vs E J {v 0, v 3} * curResp_corr Vs E J {v 1, v 2} +
        curResp_corr Vs E J {v 0, v 2} * curResp_corr Vs E J {v 1, v 3} =
        2 * curResp_chan E J v (curResp_split (v 0) (v 2) (v 1) (v 3)) ∧
      doubleCurrentWeight E J {v 0, v 1} {v 2, v 3} (curResp_allConn v) /
          currentSum E J ∅ ^ 2 = curResp_chan E J v (curResp_allConn v) := by
  obtain ⟨h1, h2, h3, h4⟩ := curResp_channels Vs E J hE hJ v hv hVs
  refine ⟨by rw [h1, h2, h3, h4]; ring, ?_⟩
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e h ↦ (hE e h).1
  have h23 : v 2 ≠ v 3 := fun h ↦ absurd (hv h) (by decide)
  have hsw := doubleCurrentWeight_switch E J hE' hJ {v 0, v 1} (v 2) (v 3) h23
    (curResp_allConn v)
  rw [(curResp_pair_symmDiff v hv).1] at hsw
  unfold curResp_chan
  rw [hsw]
  congr 2
  funext G
  apply propext
  constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, h.2.1.symm.trans h.2.2⟩

end

end Ising3D
