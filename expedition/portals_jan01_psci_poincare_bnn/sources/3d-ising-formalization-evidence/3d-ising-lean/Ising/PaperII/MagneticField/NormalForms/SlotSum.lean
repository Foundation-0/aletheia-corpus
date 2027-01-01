import Ising.PaperII.MagneticField.NormalForms.Slot
import Ising.PaperII.MagneticField.NormalForms.Enum
import Ising.PaperII.MagneticField.NormalForms.AlgMul

/-!
# Stage ExAM: the corrected sums as slot sums

The part of weight `w` of the Newton-corrected matching sums of stage ExAL on the decorated
torus of size `L = 2n + 5` (`exAM_ser p L o w`, without or with a distinguished edge) is the
value of the explicit family of slot sums `exAM_fam p o w` (`exAM_fam_val`, tex l.4087 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`).

* The master-list theorems of `ExAMEnum` rewrite the corrected sum as a sum over the number
  `m` of distinct required edges and over the master lists `exAM_mdata` of the decorated torus
  (`exAM_sm_ser_master`).
* The master lists with `m` slots are in bijection with the pairs of a valid skeleton
  `(τ, i₀, U, S, T)` and a cell configuration `x ∈ {0, …, 2n+4}^{6m}` of the fibre of the affine
  slot relation; the index data `(i₀, U, S, T)` is carried over unchanged
  (`exAM_sm_mdata_sum`).
* For such a configuration, `α_{|U|} (-2)^{|S| + |T|} J_list` expands through the Pfaffian of
  the submatrix of `A_L⁻¹` into the sum over the perfect matchings `π` of the endpoint
  positions of the summands of the slot sums `exAM_Yterm p σ π` (`exAM_sm_Jlist_expand`).
* The value of a slot sum `exAM_Yterm p σ π` is the finite sum over the box
  `{0, …, 2n+4}^{6m}` (`exAM_sm_ssVal_Yterm`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Values of lists of slot sums -/

/-- The value of the list `s.toList.map f` is the sum over `s` of the values of `f`. -/
theorem exAM_sm_famVal_toList {p : ℕ} {α : Type*} (s : Finset α) (f : α → exAM_SS p) (n : ℕ) :
    exAM_famVal (s.toList.map f) n = ∑ a ∈ s, exAM_ssVal (f a) n := by
  rw [exAM_famVal, List.map_map]
  exact sum_map_toList s _

/-- The value of the family of the corrected sum of weight `w`, as a sum over the number
`m < 2w + 2` of slots, the valid skeletons with `m` slots and the perfect matchings of the `2m`
endpoint positions. -/
theorem exAM_sm_famVal_fam (p n : ℕ) (o : Option (Fin 2)) (w : ℕ) :
    exAM_famVal (exAM_fam p o w) n = ∑ m ∈ range (2 * w + 2),
      ∑ σ ∈ univ.filter (exAM_skelOK o w m), ∑ π ∈ evenDetMatchings (Fin (2 * m)),
        exAM_ssVal (exAM_Yterm p ⟨m, σ⟩ π) n := by
  rw [exAM_fam, exAM_famVal_flatMap]
  simp only [exAM_sm_famVal_toList]
  rw [sum_map_toList, exAM_skels, sum_sigma]

/-- The value of the slot sum `exAM_Yterm p (m, σ) π` is the finite sum of its summands over
the configurations `x ∈ {0, …, 2n+4}^{6m}` of the fibre of the slot relation. -/
theorem exAM_sm_ssVal_Yterm (p n m : ℕ) (σ : exAM_Skel m) (π : Finset (Sym2 (Fin (2 * m)))) :
    exAM_ssVal (exAM_Yterm p ⟨m, σ⟩ π) n =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin (m * 6) ↦ range (2 * n + 5)).filter
          (fun x ↦ cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x)),
        exAM_ssTerm (exAM_Yterm p ⟨m, σ⟩ π) n x := by
  rw [exAM_ssVal]
  exact cubAN_finsum_eq_box _ _ _ fun x hx i ↦ by
    have := (exAM_slotRel_WF m σ.1 σ.2.2.2.2 n x hx).1 i
    omega

/-! ### The corrected sums as sums over master lists -/

/-- The field edges are edges of the decorated torus. -/
theorem exAM_sm_fieldSet_subset (L : ℕ) [NeZero L] : exAL_fieldSet L ⊆ exAL_edges L :=
  subset_union_right

/-- The edges that can be distinguished by an Euler derivative are edges of the decorated
torus. -/
theorem exAM_sm_dslot_subset (L : ℕ) [NeZero L] (i : Fin 2) : exAL_dslot L i ⊆ exAL_edges L := by
  unfold exAL_dslot
  split_ifs
  · exact subset_union_right.trans subset_union_left
  · exact subset_union_right

/-- **The corrected sums over master lists.** The part of weight `w` of the corrected sum on the
torus of size `L = 2n + 5` is the sum over `m < 2w + 2` and over the master lists `(e, i₀, U,
S, T)` with `m` slots of `α_{|U|} (-2)^{|S| + |T|} J_list(e)`; the set of distinguished edges is
absent for `o = none` and is `exAL_dslot L i` for `o = some i`. -/
theorem exAM_sm_ser_master (p n : ℕ) (o : Option (Fin 2)) (w : ℕ) :
    exAM_ser p (2 * n + 5) o w = ∑ m ∈ range (2 * w + 2),
      ∑ d ∈ exAM_mdata (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
          (o.map (exAL_dslot (2 * n + 5))) (exAL_fieldSet (2 * n + 5)) w m,
        MvPowerSeries.C (exAL_alpha p d.2.2.1.card) *
            (-2) ^ (d.2.2.2.1.card + d.2.2.2.2.card) *
          cubAJ_Jlist (exAL_Ap p (2 * n + 5)) m d.1 := by
  cases o with
  | none =>
    exact exAM_master_sum_none (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
      (exAL_fieldSet (2 * n + 5)) (exAM_sm_fieldSet_subset _) (exAL_Ap p (2 * n + 5))
      (fun j d ↦ MvPowerSeries.C (exAL_alpha p j) * (-2) ^ d) w
  | some i =>
    exact exAM_master_sum_some (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
      (exAL_dslot (2 * n + 5) i) (exAM_sm_dslot_subset _ i)
      (exAL_fieldSet (2 * n + 5)) (exAM_sm_fieldSet_subset _) (exAL_Ap p (2 * n + 5))
      (fun j d ↦ MvPowerSeries.C (exAL_alpha p j) * (-2) ^ d) w

/-! ### Slots and vertices -/

/-- Endpoint `b` of a slot is a vertex of its edge. -/
theorem exAM_sm_endVtx_mem (n : ℕ) (τ : exAM_ST) (c : Fin 6 → ℕ) (b : Fin 2) :
    exAM_endVtx n τ c b ∈ exAM_slotEdge n τ c := by
  fin_cases b
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

/-- Every vertex of the edge of a slot is one of its two endpoints. -/
theorem exAM_sm_mem_slotEdge {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ}
    {v : exAL_Vtx (2 * n + 5)} (h : v ∈ exAM_slotEdge n τ c) :
    ∃ b, exAM_endVtx n τ c b = v := by
  rcases Sym2.mem_iff.mp h with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- The coordinates of a configuration are the coordinates of the cells of its slots. -/
theorem exAM_sm_eq_of_cells {m : ℕ} {x x₂ : Fin (m * 6) → ℕ}
    (h : ∀ a, exAM_cells m x a = exAM_cells m x₂ a) : x = x₂ := by
  funext i
  have := congrFun (h (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  simp only [exAM_cells, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

/-- The cells of the configuration `x_{(a,i)} = c_a(i)` built from cells `c_a` are the `c_a`. -/
theorem exAM_sm_cells_mk {m : ℕ} (c : Fin m → Fin 6 → ℕ) (a : Fin m) :
    exAM_cells m (fun i ↦ c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) a = c a := by
  funext i
  simp [exAM_cells]

/-- A two-element index set containing `i < j` is `{i, j}`. -/
theorem exAM_sm_pair_eq {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 2) {i j : Fin m}
    (hi : i ∈ t) (hj : j ∈ t) (hij : i < j) : ({i, j} : Finset (Fin m)) = t := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hi
    · rw [mem_singleton.mp hl]
      exact hj
  · rw [card_pair hij.ne, ht]

/-! ### The bijection of the master lists with slot configurations -/

/-- A valid skeleton `(τ, i₀, U, S, T)` and a configuration `x` of the fibre of the slot
relation give the master list `((slot edges), i₀, U, S, T)`. -/
theorem exAM_sm_mem_mdata {n w m : ℕ} {o : Option (Fin 2)} {σ : exAM_Skel m}
    (hσ : exAM_skelOK o w m σ) {x : Fin (m * 6) → ℕ}
    (hx : cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x)) :
    ((fun a ↦ exAM_slotEdge n (σ.1 a) (exAM_cells m x a)), σ.2) ∈
      exAM_mdata (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
        (o.map (exAL_dslot (2 * n + 5))) (exAL_fieldSet (2 * n + 5)) w m := by
  obtain ⟨τ, i₀, U, S, T⟩ := σ
  obtain ⟨hst, hT2, hcard, hcov, hwrap, hfield, hdist⟩ := hσ
  obtain ⟨hok, hrel⟩ := (exAM_holds_slotRel m τ T hst n x).mp hx
  simp only [exAM_mdata, mem_filter, mem_univ, true_and]
  refine ⟨fun a a₂ h ↦ (hrel a a₂ h).1, fun a ↦ exAM_slotEdge_mem_edges (hok a), ⟨?_, ?_⟩,
    hT2, hcard, hcov, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, -, rfl⟩ := mem_image.mp hf
    rw [exAM_slotEdge, Sym2.mk_isDiag_iff]
    exact (exAM_endVtx_lt (hok a)).ne
  · intro v
    rw [card_le_one]
    intro f hf g hg
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hf1
    obtain ⟨a₂, -, rfl⟩ := mem_image.mp hg1
    obtain ⟨b, hb⟩ := exAM_sm_mem_slotEdge hf2
    obtain ⟨b₂, hb₂⟩ := exAM_sm_mem_slotEdge hg2
    rcases lt_trichotomy a a₂ with h | rfl | h
    · exact absurd (hb.trans hb₂.symm) ((hrel a a₂ h).2.1 b b₂)
    · rfl
    · exact absurd (hb₂.trans hb.symm) ((hrel a₂ a h).2.1 b₂ b)
  · intro a ha
    rw [exAM_slotEdge_inf (hok a), exAM_slotEdge_sup (hok a), exAM_eps_slot (hok a),
      hwrap a ha]
    rfl
  · intro t ht i hi j hj hij
    have ht2 := mem_powersetCard.mp (hT2 ht)
    exact (hrel i j hij).2.2 (exAM_sm_pair_eq ht2.2 hi hj hij ▸ ht)
  · intro a ha
    exact (exAM_slotEdge_mem_fieldSet (hok a)).mpr (hfield a ha)
  · cases o with
    | none =>
      cases i₀ with
      | none => trivial
      | some a => exact hdist.elim
    | some i =>
      cases i₀ with
      | none => exact hdist.elim
      | some a =>
        show exAM_slotEdge n (τ a) (exAM_cells m x a) ∈ exAL_dslot (2 * n + 5) i
        have hd : if i = 0 then exAM_isPhys (τ a) = true else exAM_isField (τ a) = true := hdist
        unfold exAL_dslot
        split_ifs at hd ⊢
        · exact (exAM_slotEdge_mem_physSet (hok a)).mpr hd
        · exact (exAM_slotEdge_mem_fieldSet (hok a)).mpr hd

/-- Every master list `(e, i₀, U, S, T)` with `m` slots comes from a valid skeleton and a
configuration of the fibre of its slot relation. -/
theorem exAM_sm_mdata_surj {n w m : ℕ} {o : Option (Fin 2)}
    {y : (Fin m → Sym2 (exAL_Vtx (2 * n + 5))) × Option (Fin m) × Finset (Fin m) ×
      Finset (Fin m) × Finset (Finset (Fin m))}
    (hy : y ∈ exAM_mdata (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
      (o.map (exAL_dslot (2 * n + 5))) (exAL_fieldSet (2 * n + 5)) w m) :
    ∃ σ : exAM_Skel m, ∃ x : Fin (m * 6) → ℕ, exAM_skelOK o w m σ ∧
      (∀ i, x i < 2 * n + 5) ∧ cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x) ∧
      ((fun a ↦ exAM_slotEdge n (σ.1 a) (exAM_cells m x a)), σ.2) = y := by
  obtain ⟨e, i₀, U, S, T⟩ := y
  simp only [exAM_mdata, mem_filter, mem_univ, true_and] at hy
  obtain ⟨hinc, hE, hM, hT2, hcard, hcov, hS, hTc, hU, hD⟩ := hy
  have hc : ∀ a, ∃ q : exAM_ST × (Fin 6 → ℕ),
      exAM_slotOK n q.1 q.2 ∧ exAM_slotEdge n q.1 q.2 = e a := fun a ↦ by
    obtain ⟨τ, c, h1, h2⟩ := exAM_slotEdge_surj (hE a)
    exact ⟨(τ, c), h1, h2⟩
  choose q hq using hc
  have hcells := exAM_sm_cells_mk (fun a ↦ (q a).2)
  have hst : ∀ a, exAM_stOK (q a).1 := fun a ↦ (hq a).1.1
  have hne : ∀ a a₂, a < a₂ → e a ≠ e a₂ := fun a a₂ h he ↦
    (hinc a a₂ h).ne (congrArg cubAJ_key he)
  refine ⟨(fun a ↦ (q a).1, i₀, U, S, T),
    fun i ↦ (q (finProdFinEquiv.symm i).1).2 (finProdFinEquiv.symm i).2,
    ⟨hst, hT2, hcard, hcov, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    have h := hS a ha
    rw [← (hq a).2, exAM_slotEdge_inf (hq a).1, exAM_slotEdge_sup (hq a).1,
      exAM_eps_slot (hq a).1] at h
    by_contra hw
    simp only [hw, ↓reduceIte] at h
    exact absurd h (by decide)
  · intro a ha
    have h := hU a ha
    rw [← (hq a).2] at h
    exact (exAM_slotEdge_mem_fieldSet (hq a).1).mp h
  · cases o with
    | none =>
      cases i₀ with
      | none => trivial
      | some a => exact hD.elim
    | some i =>
      cases i₀ with
      | none => exact hD.elim
      | some a =>
        have h : e a ∈ exAL_dslot (2 * n + 5) i := hD
        rw [← (hq a).2] at h
        show if i = 0 then exAM_isPhys (q a).1 = true else exAM_isField (q a).1 = true
        unfold exAL_dslot at h
        split_ifs at h ⊢
        · exact (exAM_slotEdge_mem_physSet (hq a).1).mp h
        · exact (exAM_slotEdge_mem_fieldSet (hq a).1).mp h
  · intro i
    exact Nat.lt_of_le_of_lt ((hq (finProdFinEquiv.symm i).1).1.2.1 (finProdFinEquiv.symm i).2)
      (by omega)
  · rw [exAM_holds_slotRel m _ _ hst n]
    simp only [hcells]
    refine ⟨fun a ↦ (hq a).1, fun a a₂ h ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [(hq a).2, (hq a₂).2]
      exact hinc a a₂ h
    · intro b b₂ hbb
      have h1 := exAM_sm_endVtx_mem n (q a).1 (q a).2 b
      have h2 := exAM_sm_endVtx_mem n (q a₂).1 (q a₂).2 b₂
      rw [(hq a).2] at h1
      rw [(hq a₂).2, ← hbb] at h2
      have hcard1 := hM.2 (exAM_endVtx n (q a).1 (q a).2 b)
      rw [card_le_one] at hcard1
      exact hne a a₂ h (hcard1 _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a), h1⟩) _
        (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a₂), h2⟩))
    · intro hT
      rw [(hq a).2, (hq a₂).2]
      exact hTc _ hT a (mem_insert_self _ _) a₂ (mem_insert_of_mem (mem_singleton_self _)) h
  · refine Prod.ext (funext fun a ↦ ?_) rfl
    simp only
    rw [hcells]
    exact (hq a).2

/-- **The bijection of the master lists with slot configurations.** A sum over the master lists
`(e, i₀, U, S, T)` with `m` slots is the sum over the valid skeletons `(τ, i₀, U, S, T)` and over
the configurations `x ∈ {0, …, 2n+4}^{6m}` satisfying the slot relation of the function at the
list of slot edges, with the same index data. -/
theorem exAM_sm_mdata_sum {M : Type*} [AddCommMonoid M] (n w m : ℕ) (o : Option (Fin 2))
    (F : (Fin m → Sym2 (exAL_Vtx (2 * n + 5))) × Option (Fin m) × Finset (Fin m) ×
      Finset (Fin m) × Finset (Finset (Fin m)) → M) :
    ∑ y ∈ exAM_mdata (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
        (o.map (exAL_dslot (2 * n + 5))) (exAL_fieldSet (2 * n + 5)) w m, F y =
      ∑ σ ∈ univ.filter (exAM_skelOK o w m),
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (m * 6) ↦ range (2 * n + 5)).filter
          (fun x ↦ cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x)),
          F ((fun a ↦ exAM_slotEdge n (σ.1 a) (exAM_cells m x a)), σ.2) := by
  rw [← sum_sigma (univ.filter (exAM_skelOK o w m))
    (fun σ ↦ (Fintype.piFinset fun _ : Fin (m * 6) ↦ range (2 * n + 5)).filter
      (fun x ↦ cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x)))
    (fun q ↦ F ((fun a ↦ exAM_slotEdge n (q.1.1 a) (exAM_cells m q.2 a)), q.1.2))]
  symm
  refine sum_nbij (fun q ↦ ((fun a ↦ exAM_slotEdge n (q.1.1 a) (exAM_cells m q.2 a)), q.1.2))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_sigma.mp hq
    exact exAM_sm_mem_mdata (mem_filter.mp hq1).2 (mem_filter.mp hq2).2
  · rintro ⟨⟨τ₁, d₁⟩, x₁⟩ hq₁ ⟨⟨τ₂, d₂⟩, x₂⟩ hq₂ he
    obtain ⟨hq₁1, hq₁2⟩ := mem_sigma.mp hq₁
    obtain ⟨hq₂1, hq₂2⟩ := mem_sigma.mp hq₂
    have hok₁ := ((exAM_holds_slotRel m τ₁ d₁.2.2.2 (mem_filter.mp hq₁1).2.1 n x₁).mp
      (mem_filter.mp hq₁2).2).1
    have hok₂ := ((exAM_holds_slotRel m τ₂ d₂.2.2.2 (mem_filter.mp hq₂1).2.1 n x₂).mp
      (mem_filter.mp hq₂2).2).1
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl⟩ := he
    have hinj := fun a ↦ exAM_slotEdge_inj (hok₁ a) (hok₂ a) (congrFun he a)
    obtain rfl : τ₁ = τ₂ := funext fun a ↦ (hinj a).1
    obtain rfl : x₁ = x₂ := exAM_sm_eq_of_cells fun a ↦ (hinj a).2
    rfl
  · intro y hy
    obtain ⟨σ, x, hσ, hbox, hx, rfl⟩ := exAM_sm_mdata_surj hy
    refine ⟨⟨σ, x⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, ?_⟩, rfl⟩
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (hbox i), hx⟩

/-! ### Expansion of `J_list` into slot sums -/

/-- The paired endpoint list of the slot edges of a valid configuration: position `q` holds the
endpoint `posEnd q` of the slot `posSlot q`. -/
theorem exAM_sm_endpts {n m : ℕ} (τ : Fin m → exAM_ST) (x : Fin (m * 6) → ℕ)
    (hok : ∀ a, exAM_slotOK n (τ a) (exAM_cells m x a)) (q : Fin (2 * m)) :
    cubAJ_endpts m (fun a ↦ exAM_slotEdge n (τ a) (exAM_cells m x a)) q =
      exAM_endVtx n (τ (exAM_posSlot q)) (exAM_cells m x (exAM_posSlot q))
        (exAM_posEnd q) := by
  have hs : ((exAM_posSlot q : Fin m) : ℕ) = q / 2 := rfl
  have he : ((exAM_posEnd q : Fin 2) : ℕ) = q % 2 := rfl
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have h0 : exAM_posEnd q = 0 := Fin.ext (by rw [he, h]; rfl)
    have hq : q = ⟨2 * (exAM_posSlot q : ℕ), by omega⟩ := Fin.ext (by simp only [hs]; omega)
    rw [h0]
    conv_lhs => rw [hq]
    rw [cubAJ_endpts, cubAI_pairList_even, exAM_slotEdge_inf (hok _)]
  · have h1 : exAM_posEnd q = 1 := Fin.ext (by rw [he, h]; rfl)
    have hq : q = ⟨2 * (exAM_posSlot q : ℕ) + 1, by omega⟩ := Fin.ext (by simp only [hs]; omega)
    rw [h1]
    conv_lhs => rw [hq]
    rw [cubAJ_endpts, cubAI_pairList_odd, exAM_slotEdge_sup (hok _)]

/-- The product of the entries `A_{inf, sup}` of the slot edges of a valid configuration:
`(-1)^{#wraps} v^{#physical} q^{#field}`. -/
theorem exAM_sm_prod_A (p : ℕ) {n m : ℕ} (τ : Fin m → exAM_ST) (x : Fin (m * 6) → ℕ)
    (hok : ∀ a, exAM_slotOK n (τ a) (exAM_cells m x a)) :
    ∏ a, exAL_Ap p (2 * n + 5) (exAM_slotEdge n (τ a) (exAM_cells m x a)).inf
        (exAM_slotEdge n (τ a) (exAM_cells m x a)).sup =
      (-1) ^ (univ.filter fun a ↦ exAM_isWrap (τ a) = true).card *
        MvPowerSeries.X 0 ^ (univ.filter fun a ↦ exAM_isPhys (τ a) = true).card *
        MvPowerSeries.X 1 ^ (univ.filter fun a ↦ exAM_isField (τ a) = true).card := by
  rw [prod_congr rfl fun a _ ↦ by
    rw [exAM_slotEdge_inf (hok a), exAM_slotEdge_sup (hok a), exAM_A_slot p (hok a)]]
  simp only [prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]

/-- The summand of the slot sum `exAM_Yterm p (m, σ) π` at a configuration `x`:
`α_{|U|} (-2)^{|S| + |T|} (-1)^m (-1)^{#wraps} (-1)^{cr π} v^{#physical} q^{#field}
∏_{{q<r} ∈ π} (A_L⁻¹)(v_q, v_r)`, where `v_q` is the endpoint at position `q`. -/
theorem exAM_sm_ssTerm_Yterm (p n m : ℕ) (σ : exAM_Skel m)
    (π : Finset (Sym2 (Fin (2 * m)))) (x : Fin (m * 6) → ℕ) :
    exAM_ssTerm (exAM_Yterm p ⟨m, σ⟩ π) n x =
      MvPowerSeries.C (exAL_alpha p σ.2.2.1.card *
          (-2) ^ (σ.2.2.2.1.card + σ.2.2.2.2.card) * (-1) ^ m *
          (-1) ^ (univ.filter fun a ↦ exAM_isWrap (σ.1 a) = true).card * (-1) ^ cubAI_cr π) *
        MvPowerSeries.X 0 ^ (univ.filter fun a ↦ exAM_isPhys (σ.1 a) = true).card *
        MvPowerSeries.X 1 ^ (univ.filter fun a ↦ exAM_isField (σ.1 a) = true).card *
        ∏ e ∈ π, (exAL_Ap p (2 * n + 5))⁻¹
          (exAM_endVtx n (σ.1 (exAM_posSlot e.inf)) (exAM_cells m x (exAM_posSlot e.inf))
            (exAM_posEnd e.inf))
          (exAM_endVtx n (σ.1 (exAM_posSlot e.sup)) (exAM_cells m x (exAM_posSlot e.sup))
            (exAM_posEnd e.sup)) := by
  unfold exAM_ssTerm
  congr 1
  show ((π.toList.map fun e : Sym2 (Fin (2 * m)) ↦ (⟨.full,
      (exAM_posLab σ.1 e.inf, exAM_posLab σ.1 e.sup), exAM_posCell m σ.1 e.inf,
      exAM_posCell m σ.1 e.sup⟩ : exAM_Fac (m * 6))).map
    fun φ ↦ exAM_facVal p n φ x).prod = _
  rw [List.map_map, prod_map_toList]
  refine prod_congr rfl fun e _ ↦ ?_
  exact congrArg₂ (fun u v ↦ (exAL_Ap p (2 * n + 5))⁻¹ u v)
    (exAM_cell_site_cellForm m (σ.1 (exAM_posSlot e.inf)) (exAM_posSlot e.inf)
      (exAM_posEnd e.inf) n x)
    (exAM_cell_site_cellForm m (σ.1 (exAM_posSlot e.sup)) (exAM_posSlot e.sup)
      (exAM_posEnd e.sup) n x)

/-- **Expansion of `J_list`.** For a configuration `x` of the fibre of the slot relation of a
skeleton `σ = (τ, i₀, U, S, T)` with valid slot types, `α_{|U|} (-2)^{|S| + |T|} J_list(slot
edges)` is the sum over the perfect matchings `π` of the `2m` endpoint positions of the summands
at `x` of the slot sums `exAM_Yterm p (m, σ) π`. -/
theorem exAM_sm_Jlist_expand (p n m : ℕ) (σ : exAM_Skel m) (hσ : ∀ a, exAM_stOK (σ.1 a))
    (x : Fin (m * 6) → ℕ)
    (hx : cubAM_Holds (exAM_slotRel m σ.1 σ.2.2.2.2) (Fin.cons n x)) :
    MvPowerSeries.C (exAL_alpha p σ.2.2.1.card) *
          (-2) ^ (σ.2.2.2.1.card + σ.2.2.2.2.card) *
        cubAJ_Jlist (exAL_Ap p (2 * n + 5)) m
          (fun a ↦ exAM_slotEdge n (σ.1 a) (exAM_cells m x a)) =
      ∑ π ∈ evenDetMatchings (Fin (2 * m)), exAM_ssTerm (exAM_Yterm p ⟨m, σ⟩ π) n x := by
  have hok := ((exAM_holds_slotRel m σ.1 σ.2.2.2.2 hσ n x).mp hx).1
  have hI := funext (exAM_sm_endpts σ.1 x hok)
  rw [cubAJ_Jlist, exAM_sm_prod_A p σ.1 x hok, hI]
  simp only [exAM_sm_ssTerm_Yterm]
  rw [cubAI_Pf, mul_sum, mul_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  simp only [Matrix.submatrix_apply, map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

/-! ### The corrected sums -/

/-- The contribution of the master lists with `m` slots to the corrected sum is the sum of the
values of the slot sums `exAM_Yterm p (m, σ) π` over the valid skeletons `σ` with `m` slots and
the perfect matchings `π` of the `2m` endpoint positions. -/
theorem exAM_sm_slot_m (p n w m : ℕ) (o : Option (Fin 2)) :
    ∑ d ∈ exAM_mdata (exAL_edges (2 * n + 5)) (exAL_eps (2 * n + 5))
        (o.map (exAL_dslot (2 * n + 5))) (exAL_fieldSet (2 * n + 5)) w m,
        MvPowerSeries.C (exAL_alpha p d.2.2.1.card) *
            (-2) ^ (d.2.2.2.1.card + d.2.2.2.2.card) *
          cubAJ_Jlist (exAL_Ap p (2 * n + 5)) m d.1 =
      ∑ σ ∈ univ.filter (exAM_skelOK o w m), ∑ π ∈ evenDetMatchings (Fin (2 * m)),
        exAM_ssVal (exAM_Yterm p ⟨m, σ⟩ π) n := by
  rw [exAM_sm_mdata_sum n w m o (fun d ↦ MvPowerSeries.C (exAL_alpha p d.2.2.1.card) *
    (-2) ^ (d.2.2.2.1.card + d.2.2.2.2.card) * cubAJ_Jlist (exAL_Ap p (2 * n + 5)) m d.1)]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have hσ₂ := (mem_filter.mp hσ).2
  rw [sum_congr rfl fun x hx ↦ exAM_sm_Jlist_expand p n m σ hσ₂.1 x (mem_filter.mp hx).2,
    sum_comm]
  exact sum_congr rfl fun π _ ↦ (exAM_sm_ssVal_Yterm p n m σ π).symm

/-- **The corrected sums are slot sums** (tex l.4087): on the torus of size `L = 2n + 5`, the
part of weight `w` of the corrected matching sum (without or with a distinguished edge) is the
value of the explicit family of slot sums: master lists of distinct required edges,
parametrized by slots, with the Pfaffian of entries of `A_L⁻¹` expanded over the endpoint
pairings. -/
theorem exAM_fam_val (p n : ℕ) (o : Option (Fin 2)) (w : ℕ) :
    exAM_famVal (exAM_fam p o w) n = exAM_ser p (2 * n + 5) o w := by
  rw [exAM_sm_famVal_fam, exAM_sm_ser_master]
  exact sum_congr rfl fun m _ ↦ (exAM_sm_slot_m p n w m o).symm

end Ising3D
