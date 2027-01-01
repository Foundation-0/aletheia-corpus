import Ising.PaperII.Automata.MarkedSupports.Definitions

/-!
# Stage AJ: lexicographic enumerations, matchings and endpoint lists

Basic facts used by the files `CubAJMarked`, `CubAJEnum` and `CubAJEuler`:

* `cubAJ_lexEnum F` lists the elements of `F` (`cubAJ_lexEnum_mem`, `cubAJ_image_lexEnum`), is
  strictly increasing for the lexicographic order (`cubAJ_lexEnum_lt`), hence injective, and is
  the only strictly increasing list of the elements of `F` (`cubAJ_lexEnum_unique`);
* matchings: two pairs of a matching sharing a vertex are equal (`cubAJ_IsMatching_eq`),
  subsets of matchings and of perfect matchings are matchings;
* the paired endpoint list of an injective list of edges forming a matching has no repetition
  (`cubAJ_endpts_injective`); the edges `s(u_i, v_i)` of `cubAJ_endpts` are the listed edges;
* marks: membership in `cubAJ_singleMarks`, `cubAJ_pairMarks`, `cubAJ_marks`; a singleton mark
  has one required edge, a pair mark two; required edges of `D ⊆ 𝓜` lie in `E`, and
  `#E(D) ≤ 2 #D`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- The key of the `i`-th listed pair is the `i`-th element of the set of keys. -/
theorem cubAJ_key_lexEnum (F : Finset (Sym2 V)) (i : Fin F.card) :
    cubAJ_key (cubAJ_lexEnum F i) =
      (F.image cubAJ_key).orderEmbOfFin (card_image_of_injective F cubAJ_key_injective) i := by
  have hmem := (F.image cubAJ_key).orderEmbOfFin_mem
    (card_image_of_injective F cubAJ_key_injective) i
  obtain ⟨e, -, he⟩ := mem_image.mp hmem
  unfold cubAJ_lexEnum
  rw [← he, cubAJ_unkey_key]

omit [Fintype V] in
/-- Every listed pair belongs to `F`. -/
theorem cubAJ_lexEnum_mem (F : Finset (Sym2 V)) (i : Fin F.card) : cubAJ_lexEnum F i ∈ F := by
  have hmem := (F.image cubAJ_key).orderEmbOfFin_mem
    (card_image_of_injective F cubAJ_key_injective) i
  obtain ⟨e, he, hk⟩ := mem_image.mp hmem
  unfold cubAJ_lexEnum
  rw [← hk, cubAJ_unkey_key]
  exact he

omit [Fintype V] in
/-- The listing is strictly increasing in the lexicographic order. -/
theorem cubAJ_lexEnum_lt (F : Finset (Sym2 V)) {i j : Fin F.card} (hij : i < j) :
    cubAJ_key (cubAJ_lexEnum F i) < cubAJ_key (cubAJ_lexEnum F j) := by
  rw [cubAJ_key_lexEnum, cubAJ_key_lexEnum]
  exact ((F.image cubAJ_key).orderEmbOfFin _).strictMono hij

omit [Fintype V] in
/-- A list of pairs whose keys are strictly increasing is injective. -/
theorem cubAJ_injective_of_lt {m : ℕ} {e : Fin m → Sym2 V}
    (he : ∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j)) : Function.Injective e := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hij ▸ he i j h) (lt_irrefl _)
  · exact absurd (hij ▸ he j i h) (lt_irrefl _)

omit [Fintype V] in
/-- The listing is injective. -/
theorem cubAJ_lexEnum_injective (F : Finset (Sym2 V)) : Function.Injective (cubAJ_lexEnum F) :=
  cubAJ_injective_of_lt fun _ _ h ↦ cubAJ_lexEnum_lt F h

omit [Fintype V] in
/-- The listing enumerates `F`. -/
theorem cubAJ_image_lexEnum (F : Finset (Sym2 V)) : univ.image (cubAJ_lexEnum F) = F := by
  refine eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp he
    exact cubAJ_lexEnum_mem F i
  · rw [card_image_of_injective _ (cubAJ_lexEnum_injective F), card_univ, Fintype.card_fin]

omit [Fintype V] in
/-- Every pair of `F` is listed. -/
theorem cubAJ_exists_lexEnum_eq (F : Finset (Sym2 V)) {e : Sym2 V} (he : e ∈ F) :
    ∃ i, cubAJ_lexEnum F i = e := by
  rw [← cubAJ_image_lexEnum F] at he
  obtain ⟨i, -, hi⟩ := mem_image.mp he
  exact ⟨i, hi⟩

omit [Fintype V] in
/-- Uniqueness of the lexicographic listing: a strictly increasing list of `#F` elements of `F`
is `cubAJ_lexEnum F`. -/
theorem cubAJ_lexEnum_unique (F : Finset (Sym2 V)) (e : Fin F.card → Sym2 V)
    (hF : ∀ i, e i ∈ F) (he : ∀ i j : Fin F.card, i < j → cubAJ_key (e i) < cubAJ_key (e j)) :
    e = cubAJ_lexEnum F := by
  have hk : cubAJ_key ∘ e =
      (F.image cubAJ_key).orderEmbOfFin (card_image_of_injective F cubAJ_key_injective) :=
    orderEmbOfFin_unique _ (fun i ↦ mem_image_of_mem _ (hF i)) (fun i j h ↦ he i j h)
  funext i
  have h1 := congrFun hk i
  simp only [Function.comp_apply] at h1
  rw [← cubAJ_key_lexEnum] at h1
  exact cubAJ_key_injective h1

/-! ### Matchings -/

omit [Fintype V] in
/-- Two pairs of a matching that share a vertex are equal. -/
theorem cubAJ_IsMatching_eq {F : Finset (Sym2 V)} (hF : cubAJ_IsMatching F) {e f : Sym2 V}
    (he : e ∈ F) (hf : f ∈ F) {x : V} (hxe : x ∈ e) (hxf : x ∈ f) : e = f :=
  card_le_one.mp (hF.2 x) e (mem_filter.mpr ⟨he, hxe⟩) f (mem_filter.mpr ⟨hf, hxf⟩)

omit [Fintype V] in
/-- A subset of a matching is a matching. -/
theorem cubAJ_IsMatching_mono {F F' : Finset (Sym2 V)} (h : F ⊆ F') (hF' : cubAJ_IsMatching F') :
    cubAJ_IsMatching F :=
  ⟨fun e he ↦ hF'.1 e (h he), fun x ↦
    le_trans (card_le_card (filter_subset_filter _ h)) (hF'.2 x)⟩

/-- A subset of a perfect matching of `V` is a matching. -/
theorem cubAJ_IsMatching_of_subset {F M : Finset (Sym2 V)} (hM : M ∈ evenDetMatchings V)
    (h : F ⊆ M) : cubAJ_IsMatching F := by
  refine cubAJ_IsMatching_mono h ⟨(evenDetMatchings_mem_iff.mp hM).1, fun x ↦ ?_⟩
  simp only [evenDetMatchings, mem_filter, mem_univ, true_and] at hM
  exact (hM.2 x).le

omit [Fintype V] in
/-- The lower endpoint of a pair lies in it. -/
theorem cubAJ_inf_mem (e : Sym2 V) : e.inf ∈ e :=
  (cubAI_cb_mem_iff e e.inf).mpr (Or.inl rfl)

omit [Fintype V] in
/-- The upper endpoint of a pair lies in it. -/
theorem cubAJ_sup_mem (e : Sym2 V) : e.sup ∈ e :=
  (cubAI_cb_mem_iff e e.sup).mpr (Or.inr rfl)

omit [Fintype V] in
/-- The paired endpoint list `(u₀, v₀, …)` of an injective list of edges forming a matching
has no repetition. -/
theorem cubAJ_endpts_injective {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    (hM : cubAJ_IsMatching (univ.image e)) : Function.Injective (cubAJ_endpts m e) := by
  have hmem : ∀ i, e i ∈ univ.image e := fun i ↦ mem_image_of_mem _ (mem_univ i)
  unfold cubAJ_endpts
  rw [cubAI_pairList_injective_iff]
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩
  · simp only at h
    refine he (cubAJ_IsMatching_eq hM (hmem i) (hmem j) (cubAJ_inf_mem (e i)) ?_)
    rw [h]
    exact cubAJ_inf_mem (e j)
  · simp only at h
    refine he (cubAJ_IsMatching_eq hM (hmem i) (hmem j) (cubAJ_sup_mem (e i)) ?_)
    rw [h]
    exact cubAJ_sup_mem (e j)
  · have hij : e i = e j := by
      refine cubAJ_IsMatching_eq hM (hmem i) (hmem j) (cubAJ_inf_mem (e i)) ?_
      rw [h]
      exact cubAJ_sup_mem (e j)
    have hlt := cubAI_inf_lt_sup (hM.1 _ (hmem i))
    rw [h, hij] at hlt
    exact lt_irrefl _ hlt

omit [Fintype V] in
/-- The edge `s(u_i, v_i)` of the oriented list `u_i = (e i).inf`, `v_i = (e i).sup` is
`e i`. -/
theorem cubAJ_mk_endpoints {m : ℕ} (e : Fin m → Sym2 V) (i : Fin m) :
    s((e i).inf, (e i).sup) = e i :=
  cubAI_mk_inf_sup (e i)

/-! ### Marks -/

omit [Fintype V] in
/-- Membership in the singleton marks: `d = {e}` for an edge `e ∈ E` with `ε_{e.inf e.sup} = -1`.
-/
theorem cubAJ_mem_singleMarks {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {d : Finset (Sym2 V)} :
    d ∈ cubAJ_singleMarks E ε ↔ ∃ e ∈ E, ε e.inf e.sup = -1 ∧ d = {e} := by
  unfold cubAJ_singleMarks
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hε⟩, rfl⟩
    exact ⟨e, he, hε, rfl⟩
  · rintro ⟨e, he, hε, rfl⟩
    exact ⟨e, ⟨he, hε⟩, rfl⟩

omit [Fintype V] in
/-- Membership in the pair marks: `d = {e, f}` for two crossing edges `e, f ∈ E`. -/
theorem cubAJ_mem_pairMarks {E : Finset (Sym2 V)} {d : Finset (Sym2 V)} :
    d ∈ cubAJ_pairMarks E ↔ ∃ e ∈ E, ∃ f ∈ E, cubAI_cross e f ∧ d = {e, f} := by
  unfold cubAJ_pairMarks
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨e, f, ⟨⟨he, hf⟩, hc⟩, rfl⟩
    exact ⟨e, he, f, hf, hc, rfl⟩
  · rintro ⟨e, he, f, hf, hc, rfl⟩
    exact ⟨e, f, ⟨⟨he, hf⟩, hc⟩, rfl⟩

omit [Fintype V] in
/-- Membership in the set of all marks. -/
theorem cubAJ_mem_marks {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {d : Finset (Sym2 V)} :
    d ∈ cubAJ_marks E ε ↔ (∃ e ∈ E, ε e.inf e.sup = -1 ∧ d = {e}) ∨
      ∃ e ∈ E, ∃ f ∈ E, cubAI_cross e f ∧ d = {e, f} := by
  unfold cubAJ_marks
  rw [mem_union, cubAJ_mem_singleMarks, cubAJ_mem_pairMarks]

omit [Fintype V] in
/-- Crossing pairs are distinct. -/
theorem cubAJ_ne_of_cross {e f : Sym2 V} (h : cubAI_cross e f) : e ≠ f := by
  rintro rfl
  unfold cubAI_cross at h
  rcases h with h | h
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.1

omit [Fintype V] in
/-- A pair mark requires two edges. -/
theorem cubAJ_card_pair {e f : Sym2 V} (h : cubAI_cross e f) :
    ({e, f} : Finset (Sym2 V)).card = 2 :=
  card_pair (cubAJ_ne_of_cross h)

omit [Fintype V] in
/-- A mark requires one or two edges of `E`. -/
theorem cubAJ_marks_card {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {d : Finset (Sym2 V)}
    (hd : d ∈ cubAJ_marks E ε) : d ⊆ E ∧ 1 ≤ d.card ∧ d.card ≤ 2 := by
  rcases cubAJ_mem_marks.mp hd with ⟨e, he, -, rfl⟩ | ⟨e, he, f, hf, hc, rfl⟩
  · exact ⟨singleton_subset_iff.mpr he, by simp, by simp⟩
  · exact ⟨insert_subset he (singleton_subset_iff.mpr hf), by simp [cubAJ_card_pair hc],
      by simp [cubAJ_card_pair hc]⟩

omit [Fintype V] in
/-- Membership in the required edges: `e ∈ E(D)` iff `e` belongs to a mark of `D`. -/
theorem cubAJ_mem_reqEdges {D : Finset (Finset (Sym2 V))} {e : Sym2 V} :
    e ∈ cubAJ_reqEdges D ↔ ∃ d ∈ D, e ∈ d := by
  unfold cubAJ_reqEdges
  simp only [mem_biUnion, id]

omit [Fintype V] in
/-- The required edges of a set of marks of `E` are edges of `E`. -/
theorem cubAJ_reqEdges_subset {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {D : Finset (Finset (Sym2 V))} (hD : D ⊆ cubAJ_marks E ε) : cubAJ_reqEdges D ⊆ E := by
  intro e he
  obtain ⟨d, hd, hed⟩ := cubAJ_mem_reqEdges.mp he
  exact (cubAJ_marks_card (hD hd)).1 hed

omit [Fintype V] in
/-- A set `D` of marks has at most `2 |D|` required edges. -/
theorem cubAJ_card_reqEdges_le {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {D : Finset (Finset (Sym2 V))} (hD : D ⊆ cubAJ_marks E ε) :
    (cubAJ_reqEdges D).card ≤ 2 * D.card := by
  unfold cubAJ_reqEdges
  refine le_trans card_biUnion_le ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun d hd ↦ (cubAJ_marks_card (hD hd)).2.2

end Ising3D
