import Ising.Shared.Criticality.Peierls.Cohomology
import Ising.Shared.Analyticity.Polymers.PolymerAnimal

/-!
# Peierls argument, part 3: a connected edge boundary separating two sites of an axis

`peierlsGraph` is the proximity graph on bonds (two distinct bonds are adjacent when their base
points differ by at most `1` in every coordinate); distinct bonds of a common plaquette are
adjacent, and every bond has at most `81` neighbours.

* `peierls_exists_component`: in any graph, a finite vertex set `D` has, through each of its
  points, a connected subset closed under adjacency inside `D`.
* `peierlsPlaqEven_of_closed`: such a closed subset of a plaquette-even bond set is
  plaquette-even, hence an edge boundary in a cube.
* `peierls_exists_separating_cut`: if a configuration `S` of the cube takes different values at
  `0` and at `k e₀`, there is a set `A` of sites, separating `0` from `k e₀`, whose edge boundary
  is connected and consists of disagreeing bonds of `S`. (Peel off the components that do not
  separate, by flipping them.)
* `peierls_exists_mem_local`: an edge boundary of size `ℓ` separating `0` from `k e₀` contains
  one of at most `2 ℓ` explicit bonds (`peierlsLocal`): if it avoids the two vertical segments
  of length `ℓ` above `0` and above `k e₀`, it meets `ℓ + 1` disjoint horizontal lines.
-/

namespace Ising3D

/-! ### The proximity graph on bonds -/

/-- The proximity graph on bonds: two distinct bonds are adjacent when their base points differ
by at most `1` in every coordinate. -/
def peierlsGraph : SimpleGraph (Site × Fin 3) :=
  SimpleGraph.fromRel fun b b' ↦ ∀ i, b.1 i - b'.1 i ≤ 1 ∧ b'.1 i - b.1 i ≤ 1

/-- Adjacency in the proximity graph. -/
theorem peierlsGraph_adj {b b' : Site × Fin 3} :
    peierlsGraph.Adj b b' ↔ b ≠ b' ∧ ∀ i, b.1 i - b'.1 i ≤ 1 ∧ b'.1 i - b.1 i ≤ 1 := by
  rw [peierlsGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, h1⟩
    · exact ⟨h, fun i ↦ (h1 i).symm⟩
  · exact fun h ↦ ⟨h.1, Or.inl h.2⟩

/-- A bond has at most `81` neighbours in the proximity graph. -/
theorem peierlsGraph_degree_le (v : Site × Fin 3) (B : Finset (Site × Fin 3))
    (hB : ∀ u ∈ B, peierlsGraph.Adj v u) : B.card ≤ 81 := by
  have hsub : B ⊆ (Fintype.piFinset fun i ↦ Finset.Icc (v.1 i - 1) (v.1 i + 1)) ×ˢ
      (Finset.univ : Finset (Fin 3)) := by
    intro u hu
    have h := (peierlsGraph_adj.1 (hB u hu)).2
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
      and_true]
    intro i
    have := h i
    omega
  have h3 : ∀ i : Fin 3, (Finset.Icc (v.1 i - 1) (v.1 i + 1)).card = 3 := by
    intro i
    rw [Int.card_Icc]
    omega
  have hcard : ((Fintype.piFinset fun i ↦ Finset.Icc (v.1 i - 1) (v.1 i + 1)) ×ˢ
      (Finset.univ : Finset (Fin 3))).card = 81 := by
    simp [Finset.card_product, Fintype.card_piFinset, h3]
  exact (Finset.card_le_card hsub).trans hcard.le

/-- The coordinates of a unit vector are `0` or `1`. -/
theorem peierls_unitVec_bounds (d i : Fin 3) : 0 ≤ unitVec d i ∧ unitVec d i ≤ 1 := by
  simp only [unitVec, Pi.single_apply]
  split_ifs <;> omega

/-- Two bonds of a common plaquette are equal or adjacent in the proximity graph. -/
theorem peierlsGraph_adj_of_plaquette (y : Site) (d d' : Fin 3) :
    ∀ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)),
      ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), b = b' ∨ peierlsGraph.Adj b b' := by
  intro b hb b' hb'
  by_cases hne : b = b'
  · exact Or.inl hne
  refine Or.inr (peierlsGraph_adj.2 ⟨hne, fun i ↦ ?_⟩)
  have h1 := peierls_unitVec_bounds d i
  have h2 := peierls_unitVec_bounds d' i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb'
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply] <;> omega

/-! ### Closed connected pieces -/

/-- In any graph, a finite vertex set `D` has, through each of its points, a connected subset
which is closed under adjacency inside `D` (a connected component of the induced graph). -/
theorem peierls_exists_component {V : Type*} (G : SimpleGraph V) (D : Finset V) {b : V}
    (hb : b ∈ D) :
    ∃ C : Finset V, b ∈ C ∧ C ⊆ D ∧ (G.induce (C : Set V)).Connected ∧
      ∀ c ∈ C, ∀ d ∈ D, G.Adj c d → d ∈ C := by
  classical
  have hsingle : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦ by
    have : Nonempty ↥({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  have hne : (D.powerset.filter fun C : Finset V ↦
      b ∈ C ∧ (G.induce (C : Set V)).Connected).Nonempty := by
    refine ⟨{b}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hb),
      Finset.mem_singleton_self b, ?_⟩⟩
    rw [Finset.coe_singleton]
    exact hsingle b
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hCD, hbC, hconn⟩ := Finset.mem_filter.1 hC
  rw [Finset.mem_powerset] at hCD
  refine ⟨C, hbC, hCD, hconn, fun c hc d hd hadj ↦ ?_⟩
  by_contra hdC
  have hmem : insert d C ∈ D.powerset.filter fun C : Finset V ↦
      b ∈ C ∧ (G.induce (C : Set V)).Connected := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hd hCD),
      Finset.mem_insert_of_mem hbC, ?_⟩
    have h := SimpleGraph.connected_induce_union hconn.preconnected (hsingle d).preconnected
      (Finset.mem_coe.2 hc) (Set.mem_singleton d) hadj
    rwa [Finset.coe_insert, ← Set.union_singleton]
  have hle := hmax _ hmem
  rw [Finset.card_insert_of_notMem hdC] at hle
  omega

/-- A subset of a plaquette-even bond set which is closed under adjacency inside it is
plaquette-even. -/
theorem peierlsPlaqEven_of_closed {Λ : Finset Site} {D C : Finset (Site × Fin 3)}
    (hD : peierlsPlaqEven Λ D) (hCD : C ⊆ D)
    (hclosed : ∀ c ∈ C, ∀ d ∈ D, peierlsGraph.Adj c d → d ∈ C) : peierlsPlaqEven Λ C := by
  intro y d d' hdd' h0 h1 h2 h3
  have hD' := hD y d d' hdd' h0 h1 h2 h3
  have hadj := peierlsGraph_adj_of_plaquette y d d'
  by_cases hex : ∃ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
      Finset (Site × Fin 3)), b ∈ C
  · obtain ⟨b, hb, hbC⟩ := hex
    have heq : ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), peierlsInd C b' = peierlsInd D b' := by
      intro b' hb'
      by_cases hb'D : b' ∈ D
      · have hb'C : b' ∈ C := by
          rcases hadj b hb b' hb' with rfl | h
          · exact hbC
          · exact hclosed b hbC b' hb'D h
        simp [peierlsInd, hb'C, hb'D]
      · have hb'C : b' ∉ C := fun h ↦ hb'D (hCD h)
        simp [peierlsInd, hb'C, hb'D]
    rw [heq _ (by simp), heq _ (by simp), heq _ (by simp), heq _ (by simp)]
    exact hD'
  · push Not at hex
    rw [peierlsInd_of_notMem (hex _ (by simp)), peierlsInd_of_notMem (hex _ (by simp)),
      peierlsInd_of_notMem (hex _ (by simp)), peierlsInd_of_notMem (hex _ (by simp))]
    simp

/-! ### Straight lines -/

/-- Along a straight line of `Λ` none of whose bonds lies in the edge boundary of `A`, membership
in `A` is constant. -/
theorem peierls_mem_iff_of_line {Λ A : Finset Site} (q : Site) (d : Fin 3) (m : ℕ)
    (hΛ : ∀ t ≤ m, q + t • unitVec d ∈ Λ)
    (hF : ∀ t < m, (q + t • unitVec d, d) ∉ peierlsCut Λ A) :
    (q ∈ A ↔ q + m • unitVec d ∈ A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun t ht ↦ hΛ t (by omega)) (fun t ht ↦ hF t (by omega))
    have hend : q + m • unitVec d + unitVec d ∈ Λ := by
      have := hΛ (m + 1) le_rfl
      rwa [succ_nsmul, ← add_assoc] at this
    have hb : (q + m • unitVec d, d) ∈ bonds Λ := mem_bonds_iff.2 ⟨hΛ m (by omega), hend⟩
    have hn := hF m (by omega)
    rw [mem_peierlsCut] at hn
    simp only [hb, true_and, not_not] at hn
    rw [succ_nsmul, ← add_assoc]
    exact ih'.trans hn

/-- A straight line of `Λ` whose ends are separated by `A` contains a bond of the edge boundary
of `A`. -/
theorem peierls_exists_cut_bond_of_line {Λ A : Finset Site} (q : Site) (d : Fin 3) (m : ℕ)
    (hΛ : ∀ t ≤ m, q + t • unitVec d ∈ Λ) (hsep : ¬ (q ∈ A ↔ q + m • unitVec d ∈ A)) :
    ∃ t < m, (q + t • unitVec d, d) ∈ peierlsCut Λ A := by
  by_contra h
  push Not at h
  exact hsep (peierls_mem_iff_of_line q d m hΛ h)

/-- The sites `a e₀ + b e₂` with `a, b ≤ n` lie in the centred cube of radius `n`. -/
theorem peierls_axis_mem_cube {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (a • unitVec 0 + b • unitVec 2 : Site) ∈ cube n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp [unitVec] <;> omega

/-! ### A connected separating edge boundary -/

/-- **Existence of a separating contour.** If the configuration `S` of the cube takes different
values at `0` and at `k e₀`, there is a set `A` of sites of the cube, separating `0` from `k e₀`,
whose edge boundary is connected in the proximity graph and consists of disagreeing bonds of
`S`. -/
theorem peierls_exists_separating_cut {n k : ℕ} (hk : k ≤ n) (m : ℕ) :
    ∀ S : Finset Site, S ⊆ cube n → (peierlsCut (cube n) S).card ≤ m →
      ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S) →
      ∃ A ⊆ cube n, peierlsCut (cube n) A ⊆ peierlsCut (cube n) S ∧
        ¬ ((0 : Site) ∈ A ↔ k • unitVec 0 ∈ A) ∧
        (peierlsGraph.induce
          ((peierlsCut (cube n) A : Finset (Site × Fin 3)) : Set (Site × Fin 3))).Connected := by
  have hseg : ∀ t ≤ k, (0 : Site) + t • unitVec 0 ∈ cube n := fun t ht ↦ by
    simpa using peierls_axis_mem_cube (n := n) (a := t) (b := 0) (by omega) (by omega)
  have hnonempty : ∀ S : Finset Site, ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S) →
      ∃ b, b ∈ peierlsCut (cube n) S := fun S hsep ↦ by
    obtain ⟨t, -, hb⟩ := peierls_exists_cut_bond_of_line (Λ := cube n) (A := S) 0 0 k hseg
      (by simpa using hsep)
    exact ⟨_, hb⟩
  induction m with
  | zero =>
    intro S _ hcard hsep
    obtain ⟨b, hb⟩ := hnonempty S hsep
    have := Finset.card_pos.2 ⟨b, hb⟩
    omega
  | succ m ih =>
    intro S hS hcard hsep
    obtain ⟨b, hb⟩ := hnonempty S hsep
    obtain ⟨C, hbC, hCD, hconn, hclosed⟩ :=
      peierls_exists_component peierlsGraph (peierlsCut (cube n) S) hb
    have heven : peierlsPlaqEven (cube n) C :=
      peierlsPlaqEven_of_closed (peierlsPlaqEven_cut _ S) hCD hclosed
    obtain ⟨A₁, hA₁, hcut⟩ := peierls_exists_cut_of_plaqEven n C
      (hCD.trans (peierlsCut_subset_bonds _ _)) heven
    have hsub : peierlsCut (cube n) A₁ ⊆ peierlsCut (cube n) S := hcut ▸ hCD
    by_cases hsep₁ : ((0 : Site) ∈ A₁ ↔ k • unitVec 0 ∈ A₁)
    · have hcut' := peierlsCut_symmDiff_of_subset hsub
      have hcard' : (peierlsCut (cube n) (symmDiff S A₁)).card ≤ m := by
        have hpos : 0 < (peierlsCut (cube n) A₁).card :=
          Finset.card_pos.2 ⟨b, hcut ▸ hbC⟩
        rw [hcut', Finset.card_sdiff_of_subset hsub]
        omega
      have hsep' : ¬ ((0 : Site) ∈ symmDiff S A₁ ↔ k • unitVec 0 ∈ symmDiff S A₁) := by
        simp only [Finset.mem_symmDiff]
        tauto
      obtain ⟨A, hA, hAS, hsepA, hconnA⟩ := ih (symmDiff S A₁)
        (Finset.symmDiff_subset_union.trans (Finset.union_subset hS hA₁)) hcard' hsep'
      exact ⟨A, hA, hAS.trans (hcut' ▸ Finset.sdiff_subset), hsepA, hconnA⟩
    · exact ⟨A₁, hA₁, hsub, hsep₁, hcut ▸ hconn⟩

/-! ### Localisation -/

/-- The bonds one of which every edge boundary of size `ℓ` separating `0` from `k e₀` in the cube
of radius `n` must contain: the two vertical segments of length `ℓ` above `0` and above `k e₀`
if `ℓ ≤ n`, the segment from `0` to `k e₀` otherwise. -/
def peierlsLocal (n k ℓ : ℕ) : Finset (Site × Fin 3) :=
  if ℓ ≤ n then
    (Finset.range ℓ).image (fun j ↦ ((j • unitVec 2 : Site), (2 : Fin 3))) ∪
      (Finset.range ℓ).image (fun j ↦ ((k • unitVec 0 + j • unitVec 2 : Site), (2 : Fin 3)))
  else (Finset.range k).image fun i ↦ ((i • unitVec 0 : Site), (0 : Fin 3))

/-- There are at most `2 ℓ` candidate bonds. -/
theorem card_peierlsLocal_le {n k : ℕ} (hk : k ≤ n) (ℓ : ℕ) :
    (peierlsLocal n k ℓ).card ≤ 2 * ℓ := by
  unfold peierlsLocal
  split_ifs with h
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.range ℓ)
      (f := fun j ↦ ((j • unitVec 2 : Site), (2 : Fin 3)))
    have h2 := Finset.card_image_le (s := Finset.range ℓ)
      (f := fun j ↦ ((k • unitVec 0 + j • unitVec 2 : Site), (2 : Fin 3)))
    rw [Finset.card_range] at h1 h2
    omega
  · have h1 := Finset.card_image_le (s := Finset.range k)
      (f := fun i ↦ ((i • unitVec 0 : Site), (0 : Fin 3)))
    rw [Finset.card_range] at h1
    omega

/-- **Localisation.** An edge boundary in the cube separating `0` from `k e₀` contains one of the
candidate bonds for its size. -/
theorem peierls_exists_mem_local {n k : ℕ} (hk : k ≤ n) {A : Finset Site}
    (hsep : ¬ ((0 : Site) ∈ A ↔ k • unitVec 0 ∈ A)) :
    ∃ b ∈ peierlsLocal n k (peierlsCut (cube n) A).card, b ∈ peierlsCut (cube n) A := by
  set ℓ := (peierlsCut (cube n) A).card with hℓdef
  unfold peierlsLocal
  by_cases hℓ : ℓ ≤ n
  · simp only [hℓ, ↓reduceIte]
    by_contra hno
    push Not at hno
    -- membership in `A` is constant along the two vertical segments
    have hv0 : ∀ j ≤ ℓ, ((0 : Site) ∈ A ↔ j • unitVec 2 ∈ A) := fun j hj ↦ by
      have h := peierls_mem_iff_of_line (Λ := cube n) (A := A) 0 2 j
        (fun t ht ↦ by
          simpa using peierls_axis_mem_cube (n := n) (a := 0) (b := t) (by omega) (by omega))
        (fun t ht ↦ by
          rw [zero_add]
          exact hno _ (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨t, Finset.mem_range.2 (by omega), rfl⟩)))
      rwa [zero_add] at h
    have hvx : ∀ j ≤ ℓ, (k • unitVec 0 ∈ A ↔ k • unitVec 0 + j • unitVec 2 ∈ A) :=
      fun j hj ↦ peierls_mem_iff_of_line (Λ := cube n) (A := A) (k • unitVec 0) 2 j
        (fun t ht ↦ peierls_axis_mem_cube hk (by omega))
        (fun t ht ↦ hno _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨t, Finset.mem_range.2 (by omega), rfl⟩)))
    -- hence each of the `ℓ + 1` horizontal lines contains a bond of the edge boundary
    have hline : ∀ j ≤ ℓ, ∃ i < k,
        ((j • unitVec 2 + i • unitVec 0 : Site), (0 : Fin 3)) ∈ peierlsCut (cube n) A :=
      fun j hj ↦ peierls_exists_cut_bond_of_line (j • unitVec 2) 0 k
        (fun t ht ↦ by
          rw [add_comm]
          exact peierls_axis_mem_cube (by omega) (by omega))
        (by
          rw [add_comm, ← hv0 j hj, ← hvx j hj]
          exact hsep)
    choose! g _ hg using hline
    have hcard : ℓ + 1 ≤ (peierlsCut (cube n) A).card := by
      calc ℓ + 1 = (Finset.range (ℓ + 1)).card := (Finset.card_range _).symm
        _ ≤ (peierlsCut (cube n) A).card := by
          refine Finset.card_le_card_of_injOn
            (fun j ↦ ((j • unitVec 2 + g j • unitVec 0 : Site), (0 : Fin 3)))
            (fun j hj ↦ hg j (by
              have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
              omega)) ?_
          intro j _ j' _ h
          have h2 := congrArg (fun b : Site × Fin 3 ↦ b.1 2) h
          simpa [unitVec] using h2
    omega
  · simp only [hℓ, ↓reduceIte]
    obtain ⟨t, ht, hb⟩ := peierls_exists_cut_bond_of_line (Λ := cube n) (A := A) 0 0 k
      (fun t ht ↦ by
        simpa using peierls_axis_mem_cube (n := n) (a := t) (b := 0) (by omega) (by omega))
      (by simpa using hsep)
    refine ⟨_, Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩, ?_⟩
    simpa using hb

end Ising3D
