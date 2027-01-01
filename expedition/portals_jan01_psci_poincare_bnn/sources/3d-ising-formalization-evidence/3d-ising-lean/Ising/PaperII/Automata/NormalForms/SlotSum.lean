import Ising.PaperII.Automata.NormalForms.Slot

/-!
# Stage AN: the marked series and the first term as Green slot sums

The marked series `Ỹ_k = ∑_{D ⊆ 𝓜, |D| = k} (-2)^k J_A(D)` of the decorated torus of size
`L = 2n + 3` and the first term `-∑_{{u<v} ∈ 𝓔} (A₁)_{uv} G_{uv}` of eq. `mod:eq-euler` are
rewritten as the values of the explicit families of Green slot sums `cubAN_Yfam k` and
`cubAN_firstFam` of `CubANDefs`.

* The canonical data of Lemma `mod:lem-canonical` with `m` slots (a strictly increasing list of
  `m` edges forming a matching, with mark index sets `S`, `T`) are in bijection with the pairs
  of a skeleton `(τ, S, T)` and a cell configuration `x ∈ {0, …, 2n+2}^{3m}` satisfying the affine
  slot relation (`cubAN_sm_slotData_sum`).
* For such a configuration, `(-2)^k J_list` expands through the Pfaffian of the Green
  submatrix into the sum over the perfect matchings `π` of the endpoint positions of the
  summands of the Green slot sums `cubAN_Yterm k σ π` (`cubAN_sm_Jlist_expand`).
* The edges of `𝓔` are the edges of valid single slots (`cubAN_sm_graph_sum`); local slots do
  not contribute to the first term, and physical ones give the Green slot sums
  `cubAN_firstTerm j w`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Values of lists of Green slot sums -/

/-- The value of a concatenation of lists of Green slot sums is the sum of the values. -/
theorem cubAN_sm_famVal_append (F₁ F₂ : List cubAN_SS) (n : ℕ) :
    cubAN_famVal (F₁ ++ F₂) n = cubAN_famVal F₁ n + cubAN_famVal F₂ n := by
  simp only [cubAN_famVal, List.map_append, List.sum_append]

/-- The value of `l.flatMap g` is the sum over `a ∈ l` of the values of `g a`. -/
theorem cubAN_sm_famVal_flatMap {α : Type*} (l : List α) (g : α → List cubAN_SS) (n : ℕ) :
    cubAN_famVal (l.flatMap g) n = (l.map fun a ↦ cubAN_famVal (g a) n).sum := by
  induction l with
  | nil => simp [cubAN_famVal]
  | cons a l ih =>
    rw [List.flatMap_cons, cubAN_sm_famVal_append, ih, List.map_cons, List.sum_cons]

/-- The value of the list `s.toList.map f` is the sum over `s` of the values of `f`. -/
theorem cubAN_sm_famVal_toList {α : Type*} (s : Finset α) (f : α → cubAN_SS) (n : ℕ) :
    cubAN_famVal (s.toList.map f) n = ∑ a ∈ s, cubAN_ssVal (f a) n := by
  rw [cubAN_famVal, List.map_map]
  exact sum_map_toList s _

/-- The value of the family of `Ỹ_k`, as a sum over the number `m` of slots, the skeletons with
`m` slots and the perfect matchings of the `2m` endpoint positions. -/
theorem cubAN_sm_famVal_Yfam (k n : ℕ) :
    cubAN_famVal (cubAN_Yfam k) n = ∑ m ∈ Icc 1 (2 * k), ∑ σ ∈ univ.filter (cubAN_skelOK k m),
      ∑ π ∈ evenDetMatchings (Fin (2 * m)), cubAN_ssVal (cubAN_Yterm k ⟨m, σ⟩ π) n := by
  rw [cubAN_Yfam, cubAN_sm_famVal_flatMap]
  simp only [cubAN_sm_famVal_toList]
  rw [sum_map_toList, cubAN_skels, sum_sigma]

/-- The value of the family of the first term: the sum over the three directions of the two
Green slot sums (no wrap, wrap). -/
theorem cubAN_sm_famVal_firstFam (n : ℕ) :
    cubAN_famVal cubAN_firstFam n = ∑ j : Fin 3,
      (cubAN_ssVal (cubAN_firstTerm j false) n + cubAN_ssVal (cubAN_firstTerm j true) n) := by
  rw [cubAN_firstFam, cubAN_sm_famVal_flatMap, Fin.sum_univ_def]
  simp [cubAN_famVal]

/-! ### The marked series as a sum over canonical data -/

/-- `Ỹ_k`, `k ≥ 1`, as the sum over `1 ≤ m ≤ 2k` and the admissible data `(e, S, T)` with `m`
slots of `(-2)^k J_list(e)` (Lemma `mod:lem-canonical`). -/
theorem cubAN_sm_Ytil_slot (n k : ℕ) (hk : 1 ≤ k) :
    cubAN_Ytil n k = ∑ m ∈ Icc 1 (2 * k),
      ∑ y ∈ cubAJ_slotData (cubAI_graph (cubAN_W n)) (cubAK_eps (2 * n + 3)) k m,
        (-2) ^ k * cubAJ_Jlist (cubAN_A n) m y.1 := by
  rw [cubAN_Ytil, cubAJ_markSet, cubAJ_sum_marks_card _ _ _ hk, cubAJ_canonData, sum_sigma]

/-! ### Slots and vertices -/

/-- Endpoint `b` of a slot is a vertex of its edge. -/
theorem cubAN_sm_endVtx_mem (n : ℕ) (τ : cubAN_ST) (c : Fin 3 → ℕ) (b : Fin 2) :
    cubAN_endVtx n τ c b ∈ cubAN_slotEdge n τ c := by
  fin_cases b
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

/-- Every vertex of the edge of a slot is one of its two endpoints. -/
theorem cubAN_sm_mem_slotEdge {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ}
    {v : cubAK_Vtx (2 * n + 3)} (h : v ∈ cubAN_slotEdge n τ c) :
    ∃ b, cubAN_endVtx n τ c b = v := by
  rcases Sym2.mem_iff.mp h with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- The coordinates of a configuration are the coordinates of the cells of its slots. -/
theorem cubAN_sm_eq_of_cells {m : ℕ} {x x₂ : Fin (m * 3) → ℕ}
    (h : ∀ a, cubAN_cells m x a = cubAN_cells m x₂ a) : x = x₂ := by
  funext i
  have := congrFun (h (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  simp only [cubAN_cells, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

/-- The cells of the configuration `x_{(a,i)} = c_a(i)` built from cells `c_a` are the `c_a`. -/
theorem cubAN_sm_cells_mk {m : ℕ} (c : Fin m → Fin 3 → ℕ) (a : Fin m) :
    cubAN_cells m (fun i ↦ c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) a = c a := by
  funext i
  simp [cubAN_cells]

/-! ### The bijection of Lemma `mod:lem-canonical` with slot configurations -/

/-- A skeleton `(τ, S, T)` and a configuration `x` of the fibre of the slot relation give the
admissible data `((slot edges), S, T)`. -/
theorem cubAN_sm_mem_slotData {n k m : ℕ} {σ : cubAN_Skel m} (hσ : cubAN_skelOK k m σ)
    {x : Fin (m * 3) → ℕ} (hx : cubAM_Holds (cubAN_slotRel m σ.1 σ.2.2) (Fin.cons n x)) :
    ((fun a ↦ cubAN_slotEdge n (σ.1 a) (cubAN_cells m x a)), σ.2.1, σ.2.2) ∈
      cubAJ_slotData (cubAI_graph (cubAN_W n)) (cubAK_eps (2 * n + 3)) k m := by
  obtain ⟨hst, hT2, hcard, hcov, hwrap⟩ := hσ
  obtain ⟨hok, hrel⟩ := (cubAN_holds_slotRel m σ.1 σ.2.2 hst n x).mp hx
  simp only [cubAJ_slotData, mem_filter, mem_univ, true_and]
  refine ⟨fun a a₂ h ↦ (hrel a a₂ h).1, fun a ↦ cubAN_slotEdge_mem_graph (hok a), ⟨?_, ?_⟩,
    hT2, hcard, hcov, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, -, rfl⟩ := mem_image.mp hf
    rw [cubAN_slotEdge, Sym2.mk_isDiag_iff]
    exact (cubAN_endVtx_lt (hok a)).ne
  · intro v
    rw [card_le_one]
    intro f hf g hg
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hf1
    obtain ⟨a₂, -, rfl⟩ := mem_image.mp hg1
    obtain ⟨b, hb⟩ := cubAN_sm_mem_slotEdge hf2
    obtain ⟨b₂, hb₂⟩ := cubAN_sm_mem_slotEdge hg2
    rcases lt_trichotomy a a₂ with h | rfl | h
    · exact absurd (hb.trans hb₂.symm) ((hrel a a₂ h).2.1 b b₂)
    · rfl
    · exact absurd (hb₂.trans hb.symm) ((hrel a₂ a h).2.1 b₂ b)
  · intro a ha
    rw [cubAN_slotEdge_inf (hok a), cubAN_slotEdge_sup (hok a), cubAN_eps_slot (hok a),
      hwrap a ha]
    rfl
  · intro t ht i hi j hj hij
    have ht2 := mem_powersetCard.mp (hT2 ht)
    have htij : ({i, j} : Finset (Fin m)) = t := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · exact hi
        · rw [mem_singleton.mp hl]
          exact hj
      · rw [card_pair hij.ne, ht2.2]
    exact (hrel i j hij).2.2 (htij ▸ ht)

/-- Every admissible datum `(e, S, T)` with `m` slots comes from a skeleton and a configuration
of the fibre of its slot relation. -/
theorem cubAN_sm_slotData_surj {n k m : ℕ}
    {y : (Fin m → Sym2 (cubAK_Vtx (2 * n + 3))) × Finset (Fin m) × Finset (Finset (Fin m))}
    (hy : y ∈ cubAJ_slotData (cubAI_graph (cubAN_W n)) (cubAK_eps (2 * n + 3)) k m) :
    ∃ σ : cubAN_Skel m, ∃ x : Fin (m * 3) → ℕ, cubAN_skelOK k m σ ∧
      (∀ i, x i < 2 * n + 3) ∧ cubAM_Holds (cubAN_slotRel m σ.1 σ.2.2) (Fin.cons n x) ∧
      ((fun a ↦ cubAN_slotEdge n (σ.1 a) (cubAN_cells m x a)), σ.2.1, σ.2.2) = y := by
  simp only [cubAJ_slotData, mem_filter, mem_univ, true_and] at hy
  obtain ⟨hinc, hE, hM, hT2, hcard, hcov, hS, hTc⟩ := hy
  have hc : ∀ a, ∃ p : cubAN_ST × (Fin 3 → ℕ),
      cubAN_slotOK n p.1 p.2 ∧ cubAN_slotEdge n p.1 p.2 = y.1 a := fun a ↦ by
    obtain ⟨τ, c, h1, h2⟩ := cubAN_slotEdge_surj (hE a)
    exact ⟨(τ, c), h1, h2⟩
  choose p hp using hc
  have hcells := cubAN_sm_cells_mk (fun a ↦ (p a).2)
  have hst : ∀ a, cubAN_stOK (p a).1 := fun a ↦ (hp a).1.1
  have hne : ∀ a a₂, a < a₂ → y.1 a ≠ y.1 a₂ := fun a a₂ h he ↦
    (hinc a a₂ h).ne (congrArg cubAJ_key he)
  refine ⟨(fun a ↦ (p a).1, y.2.1, y.2.2),
    fun i ↦ (p (finProdFinEquiv.symm i).1).2 (finProdFinEquiv.symm i).2,
    ⟨hst, hT2, hcard, hcov, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    have h := hS a ha
    rw [← (hp a).2, cubAN_slotEdge_inf (hp a).1, cubAN_slotEdge_sup (hp a).1,
      cubAN_eps_slot (hp a).1] at h
    by_contra hw
    simp only [hw, ↓reduceIte] at h
    exact absurd h (by decide)
  · intro i
    exact Nat.lt_of_le_of_lt ((hp (finProdFinEquiv.symm i).1).1.2.1 (finProdFinEquiv.symm i).2)
      (by omega)
  · rw [cubAN_holds_slotRel m _ _ hst n]
    simp only [hcells]
    refine ⟨fun a ↦ (hp a).1, fun a a₂ h ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [(hp a).2, (hp a₂).2]
      exact hinc a a₂ h
    · intro b b₂ hbb
      have h1 := cubAN_sm_endVtx_mem n (p a).1 (p a).2 b
      have h2 := cubAN_sm_endVtx_mem n (p a₂).1 (p a₂).2 b₂
      rw [(hp a).2] at h1
      rw [(hp a₂).2, ← hbb] at h2
      have hcard1 := hM.2 (cubAN_endVtx n (p a).1 (p a).2 b)
      rw [card_le_one] at hcard1
      exact hne a a₂ h (hcard1 _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a), h1⟩) _
        (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a₂), h2⟩))
    · intro hT
      rw [(hp a).2, (hp a₂).2]
      exact hTc _ hT a (mem_insert_self _ _) a₂ (mem_insert_of_mem (mem_singleton_self _)) h
  · refine Prod.ext (funext fun a ↦ ?_) rfl
    simp only
    rw [hcells]
    exact (hp a).2

/-- **The bijection of Lemma `mod:lem-canonical` with slot configurations.** A sum over the
admissible data `(e, S, T)` with `m` slots of a function of `e` is the sum over the valid
skeletons `(τ, S, T)` and over the configurations `x ∈ {0, …, 2n+2}^{3m}` satisfying the slot
relation of the function at the list of slot edges. -/
theorem cubAN_sm_slotData_sum {M : Type*} [AddCommMonoid M] (n k m : ℕ)
    (F : (Fin m → Sym2 (cubAK_Vtx (2 * n + 3))) → M) :
    ∑ y ∈ cubAJ_slotData (cubAI_graph (cubAN_W n)) (cubAK_eps (2 * n + 3)) k m, F y.1 =
      ∑ σ ∈ univ.filter (cubAN_skelOK k m),
        ∑ x ∈ (Fintype.piFinset fun _ : Fin (m * 3) ↦ range (2 * n + 3)).filter
          (fun x ↦ cubAM_Holds (cubAN_slotRel m σ.1 σ.2.2) (Fin.cons n x)),
          F (fun a ↦ cubAN_slotEdge n (σ.1 a) (cubAN_cells m x a)) := by
  rw [← sum_sigma (univ.filter (cubAN_skelOK k m))
    (fun σ ↦ (Fintype.piFinset fun _ : Fin (m * 3) ↦ range (2 * n + 3)).filter
      (fun x ↦ cubAM_Holds (cubAN_slotRel m σ.1 σ.2.2) (Fin.cons n x)))
    (fun p ↦ F (fun a ↦ cubAN_slotEdge n (p.1.1 a) (cubAN_cells m p.2 a)))]
  symm
  refine sum_nbij (fun p ↦ ((fun a ↦ cubAN_slotEdge n (p.1.1 a) (cubAN_cells m p.2 a)),
    p.1.2.1, p.1.2.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
    exact cubAN_sm_mem_slotData (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  · rintro ⟨⟨τ₁, S₁, T₁⟩, x₁⟩ hp₁ ⟨⟨τ₂, S₂, T₂⟩, x₂⟩ hp₂ he
    obtain ⟨hp₁1, hp₁2⟩ := mem_sigma.mp hp₁
    obtain ⟨hp₂1, hp₂2⟩ := mem_sigma.mp hp₂
    have hok₁ := ((cubAN_holds_slotRel m τ₁ T₁ (mem_filter.mp hp₁1).2.1 n x₁).mp
      (mem_filter.mp hp₁2).2).1
    have hok₂ := ((cubAN_holds_slotRel m τ₂ T₂ (mem_filter.mp hp₂1).2.1 n x₂).mp
      (mem_filter.mp hp₂2).2).1
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl, rfl⟩ := he
    have hinj := fun a ↦ cubAN_slotEdge_inj (hok₁ a) (hok₂ a) (congrFun he a)
    obtain rfl : τ₁ = τ₂ := funext fun a ↦ (hinj a).1
    obtain rfl : x₁ = x₂ := cubAN_sm_eq_of_cells fun a ↦ (hinj a).2
    rfl
  · intro y hy
    obtain ⟨σ, x, hσ, hbox, hx, rfl⟩ := cubAN_sm_slotData_surj hy
    refine ⟨⟨σ, x⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, ?_⟩, rfl⟩
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (hbox i), hx⟩

/-! ### Expansion of `J_list` into Green slot sums -/

/-- The paired endpoint list of the slot edges of a valid configuration: position `q` holds the
endpoint `posEnd q` of the slot `posSlot q`. -/
theorem cubAN_sm_endpts {n m : ℕ} (τ : Fin m → cubAN_ST) (x : Fin (m * 3) → ℕ)
    (hok : ∀ a, cubAN_slotOK n (τ a) (cubAN_cells m x a)) (q : Fin (2 * m)) :
    cubAJ_endpts m (fun a ↦ cubAN_slotEdge n (τ a) (cubAN_cells m x a)) q =
      cubAN_endVtx n (τ (cubAN_posSlot q)) (cubAN_cells m x (cubAN_posSlot q))
        (cubAN_posEnd q) := by
  have hs : ((cubAN_posSlot q : Fin m) : ℕ) = q / 2 := rfl
  have he : ((cubAN_posEnd q : Fin 2) : ℕ) = q % 2 := rfl
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have h0 : cubAN_posEnd q = 0 := Fin.ext (by rw [he, h]; rfl)
    have hq : q = ⟨2 * (cubAN_posSlot q : ℕ), by omega⟩ := Fin.ext (by simp only [hs]; omega)
    rw [h0]
    conv_lhs => rw [hq]
    rw [cubAJ_endpts, cubAI_pairList_even, cubAN_slotEdge_inf (hok _)]
  · have h1 : cubAN_posEnd q = 1 := Fin.ext (by rw [he, h]; rfl)
    have hq : q = ⟨2 * (cubAN_posSlot q : ℕ) + 1, by omega⟩ := Fin.ext (by simp only [hs]; omega)
    rw [h1]
    conv_lhs => rw [hq]
    rw [cubAJ_endpts, cubAI_pairList_odd, cubAN_slotEdge_sup (hok _)]

/-- The product of the entries `A_{inf, sup}` of the slot edges of a valid configuration:
`(-1)^{#wraps} z^{#physical}`. -/
theorem cubAN_sm_prod_A {n m : ℕ} (τ : Fin m → cubAN_ST) (x : Fin (m * 3) → ℕ)
    (hok : ∀ a, cubAN_slotOK n (τ a) (cubAN_cells m x a)) :
    ∏ a, cubAN_A n (cubAN_slotEdge n (τ a) (cubAN_cells m x a)).inf
        (cubAN_slotEdge n (τ a) (cubAN_cells m x a)).sup =
      (-1) ^ (univ.filter fun a ↦ cubAN_isWrap (τ a) = true).card *
        PowerSeries.X ^ (univ.filter fun a ↦ cubAN_isPhys (τ a) = true).card := by
  rw [prod_congr rfl fun a _ ↦ by
    rw [cubAN_slotEdge_inf (hok a), cubAN_slotEdge_sup (hok a), cubAN_A_slot (hok a)]]
  simp only [prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]

/-- The summand of the Green slot sum `cubAN_Yterm k σ π` at a configuration `x`:
`(-2)^k (-1)^m (-1)^{#wraps} (-1)^{cr π} z^{#physical} ∏_{{q<r} ∈ π} G(v_q, v_r)`, where
`v_q` is the endpoint at position `q`. -/
theorem cubAN_sm_ssTerm_Yterm (n k m : ℕ) (σ : cubAN_Skel m) (π : Finset (Sym2 (Fin (2 * m))))
    (x : Fin (m * 3) → ℕ) :
    cubAN_ssTerm (cubAN_Yterm k ⟨m, σ⟩ π) n x =
      (((-2) ^ k * (-1) ^ m * (-1) ^ (univ.filter fun a ↦ cubAN_isWrap (σ.1 a) = true).card *
        (-1) ^ cubAI_cr π : ℤ) : PowerSeries ℤ) *
        PowerSeries.X ^ (univ.filter fun a ↦ cubAN_isPhys (σ.1 a) = true).card *
        ∏ p ∈ π, cubAK_GL (2 * n + 3)
          (cubAN_endVtx n (σ.1 (cubAN_posSlot p.inf)) (cubAN_cells m x (cubAN_posSlot p.inf))
            (cubAN_posEnd p.inf))
          (cubAN_endVtx n (σ.1 (cubAN_posSlot p.sup)) (cubAN_cells m x (cubAN_posSlot p.sup))
            (cubAN_posEnd p.sup)) := by
  unfold cubAN_ssTerm
  congr 1
  rw [← prod_coe_sort π, ← Equiv.prod_comp π.equivFin.symm]
  refine Fintype.prod_congr _ _ fun q ↦ ?_
  exact congrArg₂ (cubAK_GL (2 * n + 3))
    (cubAN_cell_site_cellForm m (σ.1 (cubAN_posSlot (π.equivFin.symm q).1.inf))
      (cubAN_posSlot (π.equivFin.symm q).1.inf) (cubAN_posEnd (π.equivFin.symm q).1.inf) n x)
    (cubAN_cell_site_cellForm m (σ.1 (cubAN_posSlot (π.equivFin.symm q).1.sup))
      (cubAN_posSlot (π.equivFin.symm q).1.sup) (cubAN_posEnd (π.equivFin.symm q).1.sup) n x)

/-- **Expansion of `J_list`.** For a configuration `x` of the fibre of the slot relation of a
skeleton `σ = (τ, S, T)` with valid slot types, `(-2)^k J_list(slot edges)` is the sum over the
perfect matchings `π` of the `2m` endpoint positions of the summands at `x` of the Green slot
sums `cubAN_Yterm k (m, σ) π`. -/
theorem cubAN_sm_Jlist_expand (n k m : ℕ) (σ : cubAN_Skel m) (hσ : ∀ a, cubAN_stOK (σ.1 a))
    (x : Fin (m * 3) → ℕ) (hx : cubAM_Holds (cubAN_slotRel m σ.1 σ.2.2) (Fin.cons n x)) :
    (-2) ^ k * cubAJ_Jlist (cubAN_A n) m (fun a ↦ cubAN_slotEdge n (σ.1 a) (cubAN_cells m x a)) =
      ∑ π ∈ evenDetMatchings (Fin (2 * m)), cubAN_ssTerm (cubAN_Yterm k ⟨m, σ⟩ π) n x := by
  have hok := ((cubAN_holds_slotRel m σ.1 σ.2.2 hσ n x).mp hx).1
  have hI := funext (cubAN_sm_endpts σ.1 x hok)
  rw [cubAJ_Jlist, cubAN_sm_prod_A σ.1 x hok, hI]
  simp only [cubAN_sm_ssTerm_Yterm]
  rw [cubAI_Pf, mul_sum, mul_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  simp only [Matrix.submatrix_apply]
  push_cast
  change _ = _ * _ * ∏ p ∈ π, (cubAN_A n)⁻¹ _ _
  ring

/-! ### The marked series -/

/-- The contribution of the admissible data with `m` slots to `Ỹ_k` is the sum of the values of
the Green slot sums `cubAN_Yterm k (m, σ) π` over the valid skeletons `σ` with `m` slots and the
perfect matchings `π` of the `2m` endpoint positions. -/
theorem cubAN_sm_slot_m (n k m : ℕ) :
    ∑ y ∈ cubAJ_slotData (cubAI_graph (cubAN_W n)) (cubAK_eps (2 * n + 3)) k m,
        (-2) ^ k * cubAJ_Jlist (cubAN_A n) m y.1 =
      ∑ σ ∈ univ.filter (cubAN_skelOK k m), ∑ π ∈ evenDetMatchings (Fin (2 * m)),
        cubAN_ssVal (cubAN_Yterm k ⟨m, σ⟩ π) n := by
  rw [cubAN_sm_slotData_sum n k m (fun e ↦ (-2) ^ k * cubAJ_Jlist (cubAN_A n) m e)]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have hσ₂ := (mem_filter.mp hσ).2
  rw [sum_congr rfl fun x hx ↦ cubAN_sm_Jlist_expand n k m σ hσ₂.1 x (mem_filter.mp hx).2,
    sum_comm]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [cubAN_ssVal_eq_sum _ (cubAN_Yterm_WF k ⟨m, σ⟩ π) n]
  rfl

/-- **The marked series as Green slot sums**: `Ỹ_k = ∑_{T ∈ Yfam k} T` for `k ≥ 1`. -/
theorem cubAN_Ytil_eq (n k : ℕ) (hk : 1 ≤ k) :
    cubAN_Ytil n k = cubAN_famVal (cubAN_Yfam k) n := by
  rw [cubAN_sm_Ytil_slot n k hk, cubAN_sm_famVal_Yfam]
  exact sum_congr rfl fun m _ ↦ cubAN_sm_slot_m n k m

/-! ### The first term -/

/-- A sum over the edges of `𝓔` is the sum over the slot types `τ` and the cells `c` of valid
slots of the function at the slot edge. -/
theorem cubAN_sm_graph_sum {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Sym2 (cubAK_Vtx (2 * n + 3)) → M) :
    ∑ e ∈ cubAI_graph (cubAN_W n), f e = ∑ τ : cubAN_ST,
      ∑ c ∈ (Fintype.piFinset fun _ : Fin 3 ↦ range (2 * n + 3)).filter (cubAN_slotOK n τ),
        f (cubAN_slotEdge n τ c) := by
  rw [← sum_sigma univ
    (fun τ ↦ (Fintype.piFinset fun _ : Fin 3 ↦ range (2 * n + 3)).filter (cubAN_slotOK n τ))
    (fun p ↦ f (cubAN_slotEdge n p.1 p.2))]
  symm
  refine sum_nbij (fun p ↦ cubAN_slotEdge n p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    exact cubAN_slotEdge_mem_graph (mem_filter.mp (mem_sigma.mp hp).2).2
  · rintro ⟨τ₁, c₁⟩ hp₁ ⟨τ₂, c₂⟩ hp₂ he
    have h := cubAN_slotEdge_inj (mem_filter.mp (mem_sigma.mp hp₁).2).2
      (mem_filter.mp (mem_sigma.mp hp₂).2).2 he
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro e he
    obtain ⟨τ, c, h1, h2⟩ := cubAN_slotEdge_surj he
    refine ⟨⟨τ, c⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨?_, h1⟩⟩, h2⟩
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (Nat.lt_of_le_of_lt (h1.2.1 i) (by omega))

/-- Local slots do not contribute to the first term: `(A₁)_{inf, sup} = 0`. -/
theorem cubAN_sm_first_local (n : ℕ) (q : Fin 18 × Fin 18) :
    ∑ c ∈ (Fintype.piFinset fun _ : Fin 3 ↦ range (2 * n + 3)).filter
        (cubAN_slotOK n (.inl q)),
      PowerSeries.C (cubAN_A1 n (cubAN_slotEdge n (.inl q) c).inf
          (cubAN_slotEdge n (.inl q) c).sup) *
        cubAK_GL (2 * n + 3) (cubAN_slotEdge n (.inl q) c).inf
          (cubAN_slotEdge n (.inl q) c).sup = 0 := by
  refine sum_eq_zero fun c hc ↦ ?_
  have h := (mem_filter.mp hc).2
  rw [cubAN_slotEdge_inf h, cubAN_slotEdge_sup h, cubAN_A1_slot h]
  simp [cubAN_isPhys]

/-- The term of the first term at a valid physical slot of direction `j` and wrap bit `w`:
`-(A₁)_{inf, sup} G_{inf, sup} = (if w then 1 else -1) G(v₀, v₁)`. -/
theorem cubAN_sm_first_phys (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 3 → ℕ)
    (h : cubAN_slotOK n (.inr (j, w)) c) :
    -(PowerSeries.C (cubAN_A1 n (cubAN_slotEdge n (.inr (j, w)) c).inf
          (cubAN_slotEdge n (.inr (j, w)) c).sup) *
        cubAK_GL (2 * n + 3) (cubAN_slotEdge n (.inr (j, w)) c).inf
          (cubAN_slotEdge n (.inr (j, w)) c).sup) =
      ((if w then 1 else -1 : ℤ) : PowerSeries ℤ) *
        cubAK_GL (2 * n + 3) (cubAN_endVtx n (.inr (j, w)) c 0)
          (cubAN_endVtx n (.inr (j, w)) c 1) := by
  rw [cubAN_slotEdge_inf h, cubAN_slotEdge_sup h, cubAN_A1_slot h]
  cases w <;> simp [cubAN_isPhys, cubAN_isWrap]

/-- The value of the Green slot sum `cubAN_firstTerm j w`: the sum over the cells `c` of valid
physical slots of direction `j` and wrap bit `w` of `(if w then 1 else -1) G(v₀, v₁)`. -/
theorem cubAN_sm_ssVal_firstTerm (n : ℕ) (j : Fin 3) (w : Bool) :
    cubAN_ssVal (cubAN_firstTerm j w) n =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin 3 ↦ range (2 * n + 3)).filter
          (cubAN_slotOK n (.inr (j, w))),
        ((if w then 1 else -1 : ℤ) : PowerSeries ℤ) *
          cubAK_GL (2 * n + 3) (cubAN_endVtx n (.inr (j, w)) c 0)
            (cubAN_endVtx n (.inr (j, w)) c 1) := by
  rw [cubAN_ssVal_eq_sum _ (cubAN_firstTerm_WF j w) n]
  show ∑ x ∈ (Fintype.piFinset fun _ : Fin (1 * 3) ↦ range (2 * n + 3)).filter
      (fun x ↦ cubAM_Holds (cubAN_slotRel 1 (fun _ ↦ .inr (j, w)) ∅) (Fin.cons n x)),
    cubAN_ssTerm (cubAN_firstTerm j w) n x = _
  have hst : ∀ a : Fin 1, cubAN_stOK ((fun _ ↦ .inr (j, w)) a) := fun _ ↦ trivial
  have hrel : ∀ x : Fin (1 * 3) → ℕ,
      cubAM_Holds (cubAN_slotRel 1 (fun _ ↦ .inr (j, w)) ∅) (Fin.cons n x) ↔
        cubAN_slotOK n (.inr (j, w)) (cubAN_cells 1 x 0) := by
    intro x
    rw [cubAN_holds_slotRel 1 _ _ hst n x]
    constructor
    · exact fun h ↦ h.1 0
    · intro h
      refine ⟨fun a ↦ ?_, fun a a₂ haa ↦ absurd haa ?_⟩
      · rw [Subsingleton.elim a 0]
        exact h
      · rw [Subsingleton.elim a a₂]
        exact lt_irrefl _
  refine sum_nbij (fun x ↦ cubAN_cells 1 x 0) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, hx2⟩ := mem_filter.mp hx
    have h := (hrel x).mp hx2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ?_, h⟩
    have := h.2.1 i
    omega
  · intro x₁ _ x₂ _ h
    refine cubAN_sm_eq_of_cells fun a ↦ ?_
    rw [Subsingleton.elim a 0]
    exact h
  · intro c hc
    obtain ⟨-, hc2⟩ := mem_filter.mp hc
    have hcells : cubAN_cells 1 (fun i ↦ c (finProdFinEquiv.symm i).2) 0 = c := by
      funext i
      simp [cubAN_cells]
    refine ⟨fun i ↦ c (finProdFinEquiv.symm i).2,
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ?_, ?_⟩, hcells⟩
    · have := hc2.2.1 (finProdFinEquiv.symm i).2
      omega
    · rw [hrel, hcells]
      exact hc2
  · intro x _
    show ((if w then 1 else -1 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 0 *
      ∏ _a : Fin 1, cubAK_GL (2 * n + 3)
        (cubAK_cell (2 * n + 3) (cubAN_site n (cubAN_cellForm 1 (.inr (j, w)) 0 0) x)
          (cubAN_endLab (.inr (j, w)) 0))
        (cubAK_cell (2 * n + 3) (cubAN_site n (cubAN_cellForm 1 (.inr (j, w)) 0 1) x)
          (cubAN_endLab (.inr (j, w)) 1)) = _
    rw [pow_zero, mul_one, Fin.prod_univ_one, cubAN_cell_site_cellForm,
      cubAN_cell_site_cellForm]

/-- **The first term as Green slot sums.** -/
theorem cubAN_first_eq (n : ℕ) : cubAN_first n = cubAN_famVal cubAN_firstFam n := by
  rw [cubAN_first, cubAN_sm_graph_sum, Fintype.sum_sum_type, cubAN_sm_famVal_firstFam,
    sum_eq_zero fun q _ ↦ cubAN_sm_first_local n q, zero_add, Fintype.sum_prod_type,
    ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, neg_add, add_comm, cubAN_sm_ssVal_firstTerm, cubAN_sm_ssVal_firstTerm,
    ← sum_neg_distrib, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun c hc ↦ cubAN_sm_first_phys n j false c (mem_filter.mp hc).2
  · exact sum_congr rfl fun c hc ↦ cubAN_sm_first_phys n j true c (mem_filter.mp hc).2

end Ising3D
