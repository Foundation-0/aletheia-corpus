import Ising.PaperII.MagneticField.NormalForms.NfDefs

/-!
# Stage ExAM: master lists (unique enumeration of merged requirements)

Generic combinatorics on a finite linearly ordered vertex type `V`, extending the canonical
enumeration of marked supports of stage AJ (`CubAJEnum`) by a set `U` of selected edges and an
optional distinguished edge `e₀`.

A *triple* is `(e₀, U, D)`: an optional distinguished edge (`exAM_en_opts`), a set `U ⊆ B` of
selected edges and a set `D` of marks; its required edges are `{e₀} ∪ U ∪ E(D)`
(`exAM_en_req`). Master data `(m, e, i₀, U', S, T)` specify the triple
`(e i₀, e(U'), {{e i} : i ∈ S} ∪ {e(t) : t ∈ T})` (`exAM_en_dec`).

* `exAM_en_req_dec`: the required edges of the triple specified by master data are the listed
  edges (covering condition);
* `exAM_en_dec_mem`, `exAM_en_dec_injOn`, `exAM_en_surj`: decoding is a bijection from the
  master lists with fewer than `2w + 2` slots onto the triples of weight `w` whose required
  edges form a matching;
* `exAM_en_master`: the resulting identity of sums, uniformly in the optional distinguished
  edge;
* `exAM_master_sum_none`, `exAM_master_sum_some`: the two main statements.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- The type of master data with an arbitrary number `m` of slots: a list `e` of `m` pairs, an
optional distinguished index, two index sets `U`, `S` and a set `T` of index sets. -/
abbrev exAM_en_Dat (V : Type*) : Type _ :=
  Σ m : ℕ, (Fin m → Sym2 V) × Option (Fin m) × Finset (Fin m) × Finset (Fin m) ×
    Finset (Finset (Fin m))

/-- The triple `(e₀, U, D)` specified by master data `(m, e, i₀, U', S, T)`: the distinguished
edge `e i₀` (if any), the selected edges `e(U')`, and the marks `{e i}`, `i ∈ S`, and `e(t)`,
`t ∈ T`. -/
def exAM_en_dec (c : exAM_en_Dat V) :
    Option (Sym2 V) × Finset (Sym2 V) × Finset (Finset (Sym2 V)) :=
  (c.2.2.1.map c.2.1, c.2.2.2.1.image c.2.1,
    cubAJ_decode ⟨c.1, (c.2.1, c.2.2.2.2.1, c.2.2.2.2.2)⟩)

/-- The required edges `{e₀} ∪ U ∪ E(D)` of a triple `(e₀, U, D)` (no `e₀` if there is no
distinguished edge). -/
def exAM_en_req (y : Option (Sym2 V) × Finset (Sym2 V) × Finset (Finset (Sym2 V))) :
    Finset (Sym2 V) :=
  y.1.toFinset ∪ (y.2.1 ∪ cubAJ_reqEdges y.2.2)

/-- The admissible optional distinguished edges: no edge when no set is given, and the edges of
the given set otherwise. -/
def exAM_en_opts (A : Option (Finset (Sym2 V))) : Finset (Option (Sym2 V)) :=
  match A with
  | none => {none}
  | some A0 => A0.image some

/-- The triples `(e₀, U, D)` of weight `⌈|U|/2⌉ + |D| = w`: an admissible optional
distinguished edge, `U ⊆ B` and `D` a set of marks of `E`. -/
def exAM_en_trip (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (A : Option (Finset (Sym2 V)))
    (B : Finset (Sym2 V)) (w : ℕ) :
    Finset (Option (Sym2 V) × Finset (Sym2 V) × Finset (Finset (Sym2 V))) :=
  exAM_en_opts A ×ˢ (B.powerset ×ˢ (cubAJ_marks E ε).powerset).filter
    (fun x ↦ (x.1.card + 1) / 2 + x.2.card = w)

omit [Fintype V] in
/-- The condition on the distinguished index of a master list says that the distinguished edge
`e i₀` is an admissible optional distinguished edge. -/
theorem exAM_en_mdistOK_iff (A : Option (Finset (Sym2 V))) {m : ℕ} (e : Fin m → Sym2 V)
    (i₀ : Option (Fin m)) : exAM_mdistOK A e i₀ ↔ i₀.map e ∈ exAM_en_opts A := by
  cases A <;> cases i₀ <;> simp [exAM_mdistOK, exAM_en_opts]

omit [Fintype V] in
/-- An admissible optional distinguished edge is an edge of `E` when the given set of
distinguished edges is contained in `E`. -/
theorem exAM_en_opts_subset {E : Finset (Sym2 V)} {A : Option (Finset (Sym2 V))}
    (hA : ∀ A0, A = some A0 → A0 ⊆ E) {o : Option (Sym2 V)} (ho : o ∈ exAM_en_opts A) :
    o.toFinset ⊆ E := by
  cases A with
  | none =>
    simp only [exAM_en_opts, mem_singleton] at ho
    subst ho
    simp
  | some A0 =>
    simp only [exAM_en_opts, mem_image] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    rw [Option.toFinset_some, singleton_subset_iff]
    exact hA A0 rfl ha

omit [Fintype V] in
/-- An optional pair of a finite set `F` is the image under the lexicographic listing of `F` of
an optional index. -/
theorem exAM_en_exists_idx (F : Finset (Sym2 V)) (o : Option (Sym2 V))
    (ho : o.toFinset ⊆ F) : ∃ i₀ : Option (Fin F.card), i₀.map (cubAJ_lexEnum F) = o := by
  cases o with
  | none => exact ⟨none, rfl⟩
  | some a =>
    have ha : a ∈ (some a).toFinset := by
      rw [Option.toFinset_some]
      exact mem_singleton_self a
    obtain ⟨i, hi⟩ := cubAJ_exists_lexEnum_eq F (ho ha)
    exact ⟨some i, by rw [Option.map_some, hi]⟩

omit [Fintype V] in
/-- Two injective lists with the same set of entries have the same length. -/
theorem exAM_en_slots_eq {m m2 : ℕ} {e : Fin m → Sym2 V} {e2 : Fin m2 → Sym2 V}
    (he : Function.Injective e) (he2 : Function.Injective e2)
    (him : univ.image e = univ.image e2) : m = m2 := by
  have h2 := congrArg card him
  rwa [card_image_of_injective _ he, card_image_of_injective _ he2, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin] at h2

omit [Fintype V] in
/-- A strictly increasing list of pairs is determined by the set of its entries. -/
theorem exAM_en_list_eq {m : ℕ} {e e2 : Fin m → Sym2 V}
    (hlt : ∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j))
    (hlt2 : ∀ i j : Fin m, i < j → cubAJ_key (e2 i) < cubAJ_key (e2 j))
    (him : univ.image e = univ.image e2) : e = e2 := by
  have he := cubAJ_injective_of_lt hlt
  have h1 : (univ.image (cubAJ_key ∘ e)).card = m := by
    rw [card_image_of_injective _ (cubAJ_key_injective.comp he), card_univ, Fintype.card_fin]
  have hkey : cubAJ_key ∘ e = cubAJ_key ∘ e2 := by
    rw [orderEmbOfFin_unique h1 (f := cubAJ_key ∘ e) (fun i ↦ mem_image_of_mem _ (mem_univ i))
      (fun i j hij ↦ hlt i j hij)]
    refine (orderEmbOfFin_unique h1 (f := cubAJ_key ∘ e2) (fun i ↦ ?_)
      (fun i j hij ↦ hlt2 i j hij)).symm
    rw [← image_image, him, image_image]
    exact mem_image_of_mem _ (mem_univ i)
  exact funext fun i ↦ cubAJ_key_injective (congrFun hkey i)

/-- The constrained Pfaffian term of the lexicographic listing of `F` is that of any strictly
increasing list of `m = |F|` elements of `F`. -/
theorem exAM_en_Jlist_cast (M : Matrix V V R) {F : Finset (Sym2 V)} {m : ℕ} (hm : F.card = m)
    (e : Fin m → Sym2 V) (hF : ∀ i, e i ∈ F)
    (hlt : ∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j)) :
    cubAJ_Jlist M F.card (cubAJ_lexEnum F) = cubAJ_Jlist M m e := by
  subst hm
  rw [cubAJ_lexEnum_unique F e hF hlt]

/-- For a strictly increasing list `e` of `m` pairs forming a matching, `J_M` of the set of
its entries is the constrained Pfaffian term of the list. -/
theorem exAM_en_J_image (M : Matrix V V R) {m : ℕ} {e : Fin m → Sym2 V}
    (hlt : ∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j))
    (hM : cubAJ_IsMatching (univ.image e)) :
    exAL_J M (univ.image e) = cubAJ_Jlist M m e := by
  rw [exAL_J_of_isMatching M hM]
  have hm : (univ.image e).card = m := by
    rw [card_image_of_injective _ (cubAJ_injective_of_lt hlt), card_univ, Fintype.card_fin]
  exact exAM_en_Jlist_cast M hm e (fun i ↦ mem_image_of_mem _ (mem_univ i)) hlt

omit [Fintype V] in
/-- The marks specified by a list of edges of `E`, an index set `S` of negative sign and a set
`T` of crossing two-element index sets are marks of `E`. -/
theorem exAM_en_decode_subset {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {m : ℕ}
    {e : Fin m → Sym2 V} {S : Finset (Fin m)} {T : Finset (Finset (Fin m))}
    (hE : ∀ i, e i ∈ E) (hT : T ⊆ univ.powersetCard 2)
    (hS : ∀ i ∈ S, ε (e i).inf (e i).sup = -1)
    (hTc : ∀ t ∈ T, ∀ i ∈ t, ∀ j ∈ t, i < j → cubAI_cross (e i) (e j)) :
    cubAJ_decode ⟨m, (e, S, T)⟩ ⊆ cubAJ_marks E ε := by
  intro d hd
  rcases cubAJ_en_mem_decode.mp hd with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
  · exact cubAJ_mem_marks.mpr (Or.inl ⟨e i, hE i, hS i hi, rfl⟩)
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hT ht)).2
    have ha : a ∈ ({a, b} : Finset (Fin m)) := mem_insert_self a {b}
    have hb : b ∈ ({a, b} : Finset (Fin m)) := mem_insert_of_mem (mem_singleton_self b)
    have hcr : cubAI_cross (e a) (e b) := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact hTc _ ht a ha b hb h
      · exact (cubAI_cross_comm _ _).mp (hTc _ ht b hb a ha h)
    rw [image_insert, image_singleton]
    exact cubAJ_mem_marks.mpr (Or.inr ⟨e a, hE a, e b, hE b, hcr, rfl⟩)

omit [Fintype V] in
/-- Reading off the singleton and pair marks of a set `D` of marks of `E` along a list `g`
containing all required edges of `D`, and decoding, recovers `D`. -/
theorem exAM_en_decode_filter {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {D : Finset (Finset (Sym2 V))} (hD : D ⊆ cubAJ_marks E ε) {m : ℕ} (g : Fin m → Sym2 V)
    (hg : ∀ d ∈ D, ∀ f ∈ d, ∃ i, g i = f) :
    cubAJ_decode ⟨m, (g, univ.filter (fun i ↦ {g i} ∈ D),
      (univ.powersetCard 2).filter (fun t ↦ t.image g ∈ D))⟩ = D := by
  ext d
  rw [cubAJ_en_mem_decode]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp ht).2
  · intro hd
    rcases cubAJ_mem_marks.mp (hD hd) with ⟨f, -, -, rfl⟩ | ⟨f, -, f2, -, hc, rfl⟩
    · obtain ⟨i, hi⟩ := hg _ hd f (mem_singleton_self f)
      refine Or.inl ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, by rw [hi]⟩
      rwa [hi]
    · obtain ⟨i, hi⟩ := hg _ hd f (mem_insert_self f {f2})
      obtain ⟨j, hj⟩ := hg _ hd f2 (mem_insert_of_mem (mem_singleton_self f2))
      have hij : i ≠ j := by
        rintro rfl
        exact cubAJ_ne_of_cross hc (hi.symm.trans hj)
      have himg : ({i, j} : Finset (Fin m)).image g = {f, f2} := by
        rw [image_insert, image_singleton, hi, hj]
      refine Or.inr ⟨{i, j}, mem_filter.mpr ⟨?_, ?_⟩, himg⟩
      · exact mem_powersetCard.mpr ⟨subset_univ _, card_pair hij⟩
      · rwa [himg]

omit [Fintype V] in
/-- For an injective list `e` and master data satisfying the covering condition, the required
edges of the specified triple are the listed pairs. -/
theorem exAM_en_req_dec {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {i₀ : Option (Fin m)} {U S : Finset (Fin m)} {T : Finset (Finset (Fin m))}
    (hcov : i₀.toFinset ∪ U ∪ S ∪ T.biUnion id = univ) :
    exAM_en_req (exAM_en_dec ⟨m, (e, i₀, U, S, T)⟩) = univ.image e := by
  ext f
  simp only [exAM_en_req, exAM_en_dec, mem_union, Option.mem_toFinset, Option.mem_def,
    Option.map_eq_some_iff]
  constructor
  · rintro (⟨a, -, rfl⟩ | h | h)
    · exact mem_image_of_mem _ (mem_univ a)
    · obtain ⟨a, -, rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_univ a)
    · obtain ⟨d, hd, hfd⟩ := cubAJ_mem_reqEdges.mp h
      rcases cubAJ_en_mem_decode.mp hd with ⟨j, -, rfl⟩ | ⟨t, -, rfl⟩
      · rw [mem_singleton.mp hfd]
        exact mem_image_of_mem _ (mem_univ j)
      · obtain ⟨a, -, rfl⟩ := mem_image.mp hfd
        exact mem_image_of_mem _ (mem_univ a)
  · intro hf
    obtain ⟨i, -, rfl⟩ := mem_image.mp hf
    have hi : i ∈ i₀.toFinset ∪ U ∪ S ∪ T.biUnion id := by
      rw [hcov]
      exact mem_univ i
    rw [mem_union, mem_union, mem_union, Option.mem_toFinset, Option.mem_def] at hi
    rcases hi with ((h | h) | h) | h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr (Or.inl (mem_image_of_mem _ h))
    · exact Or.inr (Or.inr ((cubAJ_en_mem_reqEdges_decode he i).mpr
        (mem_union.mpr (Or.inl h))))
    · exact Or.inr (Or.inr ((cubAJ_en_mem_reqEdges_decode he i).mpr
        (mem_union.mpr (Or.inr h))))

/-- Membership of data `(m, e, i₀, U, S, T)` in the master lists with fewer than `2w + 2`
slots, spelled out. -/
theorem exAM_en_mem_sigma {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {A : Option (Finset (Sym2 V))} {B : Finset (Sym2 V)} {w m : ℕ} {e : Fin m → Sym2 V}
    {i₀ : Option (Fin m)} {U S : Finset (Fin m)} {T : Finset (Finset (Fin m))} :
    (⟨m, (e, i₀, U, S, T)⟩ : exAM_en_Dat V) ∈
        (range (2 * w + 2)).sigma (exAM_mdata E ε A B w) ↔ m < 2 * w + 2 ∧
      (∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j)) ∧ (∀ i, e i ∈ E) ∧
      cubAJ_IsMatching (univ.image e) ∧ T ⊆ univ.powersetCard 2 ∧
      (U.card + 1) / 2 + S.card + T.card = w ∧
      i₀.toFinset ∪ U ∪ S ∪ T.biUnion id = univ ∧
      (∀ i ∈ S, ε (e i).inf (e i).sup = -1) ∧
      (∀ t ∈ T, ∀ i ∈ t, ∀ j ∈ t, i < j → cubAI_cross (e i) (e j)) ∧
      (∀ i ∈ U, e i ∈ B) ∧ exAM_mdistOK A e i₀ := by
  simp only [exAM_mdata, mem_sigma, mem_range, mem_filter, mem_univ, true_and]

/-- Master data specify a triple of the same weight whose required edges form a matching. -/
theorem exAM_en_dec_mem {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {A : Option (Finset (Sym2 V))} {B : Finset (Sym2 V)} {w : ℕ} {c : exAM_en_Dat V}
    (hc : c ∈ (range (2 * w + 2)).sigma (exAM_mdata E ε A B w)) :
    exAM_en_dec c ∈ (exAM_en_trip E ε A B w).filter
      (fun y ↦ cubAJ_IsMatching (exAM_en_req y)) := by
  obtain ⟨m, e, i₀, U, S, T⟩ := c
  obtain ⟨-, hlt, hE, hM, hT, hcard, hcov, hS, hTc, hUB, hdist⟩ := exAM_en_mem_sigma.mp hc
  have he := cubAJ_injective_of_lt hlt
  rw [mem_filter, exAM_en_req_dec he hcov]
  refine ⟨?_, hM⟩
  show (Option.map e i₀, U.image e, cubAJ_decode ⟨m, (e, S, T)⟩) ∈ exAM_en_trip E ε A B w
  unfold exAM_en_trip
  rw [mem_product, mem_filter, mem_product, mem_powerset, mem_powerset]
  refine ⟨(exAM_en_mdistOK_iff A e i₀).mp hdist, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    exact hUB i hi
  · exact exAM_en_decode_subset hE hT hS hTc
  · show ((U.image e).card + 1) / 2 + (cubAJ_decode ⟨m, (e, S, T)⟩).card = w
    rw [card_image_of_injective _ he, cubAJ_en_card_decode he hT, ← hcard, add_assoc]

/-- Decoding is injective on the master lists. -/
theorem exAM_en_dec_injOn {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {A : Option (Finset (Sym2 V))} {B : Finset (Sym2 V)} {w : ℕ} :
    Set.InjOn exAM_en_dec
      (((range (2 * w + 2)).sigma (exAM_mdata E ε A B w) : Finset (exAM_en_Dat V)) :
        Set (exAM_en_Dat V)) := by
  rintro ⟨m, e, i₀, U, S, T⟩ hc ⟨m2, e2, j₀, U2, S2, T2⟩ hc2 h
  rw [mem_coe] at hc hc2
  obtain ⟨-, hlt, -, -, hT, -, hcov, -, -, -, -⟩ := exAM_en_mem_sigma.mp hc
  obtain ⟨-, hlt2, -, -, hT2, -, hcov2, -, -, -, -⟩ := exAM_en_mem_sigma.mp hc2
  have he := cubAJ_injective_of_lt hlt
  have he2 := cubAJ_injective_of_lt hlt2
  have him : univ.image e = univ.image e2 := by
    rw [← exAM_en_req_dec he hcov, ← exAM_en_req_dec he2 hcov2, h]
  obtain rfl := exAM_en_slots_eq he he2 him
  obtain rfl := exAM_en_list_eq hlt hlt2 him
  have h1 : Option.map e i₀ = Option.map e j₀ := congrArg Prod.fst h
  have h2 : U.image e = U2.image e := congrArg (fun y ↦ y.2.1) h
  have h3 : cubAJ_decode ⟨m, (e, S, T)⟩ = cubAJ_decode ⟨m, (e, S2, T2)⟩ :=
    congrArg (fun y ↦ y.2.2) h
  have hi : i₀ = j₀ := Option.map_injective he h1
  have hU : U = U2 := image_injective he h2
  have hSS : S = S2 := by
    ext i
    rw [← cubAJ_en_mem_decode_single he hT, h3, cubAJ_en_mem_decode_single he hT2]
  have hTT : T = T2 := by
    ext t
    constructor
    · intro ht
      have ht2 := (mem_powersetCard.mp (hT ht)).2
      rwa [← cubAJ_en_mem_decode_pair he ht2, h3, cubAJ_en_mem_decode_pair he ht2] at ht
    · intro ht
      have ht2 := (mem_powersetCard.mp (hT2 ht)).2
      rwa [← cubAJ_en_mem_decode_pair he ht2, ← h3, cubAJ_en_mem_decode_pair he ht2] at ht
  rw [hi, hU, hSS, hTT]

/-- Every triple of weight `w` whose required edges form a matching is specified by a master
list with fewer than `2w + 2` slots: list the required edges in increasing order and record the
position of the distinguished edge, the selected edges and the singleton and pair marks. -/
theorem exAM_en_surj {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {A : Option (Finset (Sym2 V))}
    {B : Finset (Sym2 V)} {w : ℕ} (hA : ∀ A0, A = some A0 → A0 ⊆ E) (hB : B ⊆ E)
    {y : Option (Sym2 V) × Finset (Sym2 V) × Finset (Finset (Sym2 V))}
    (hy : y ∈ exAM_en_trip E ε A B w) (hM : cubAJ_IsMatching (exAM_en_req y)) :
    ∃ c ∈ (range (2 * w + 2)).sigma (exAM_mdata E ε A B w), exAM_en_dec c = y := by
  obtain ⟨o, U, D⟩ := y
  unfold exAM_en_trip at hy
  rw [mem_product, mem_filter, mem_product, mem_powerset, mem_powerset] at hy
  obtain ⟨ho, ⟨hUB, hDsub⟩, hw⟩ := hy
  dsimp only at ho hUB hDsub hw
  obtain ⟨F, hFg⟩ : ∃ F, F = o.toFinset ∪ (U ∪ cubAJ_reqEdges D) := ⟨_, rfl⟩
  have hM2 : cubAJ_IsMatching F := by
    rw [hFg]
    exact hM
  have hFmem : ∀ f, f ∈ F ↔ f ∈ o.toFinset ∨ f ∈ U ∨ f ∈ cubAJ_reqEdges D := fun f ↦ by
    rw [hFg, mem_union, mem_union]
  have hFE : F ⊆ E := by
    rw [hFg]
    exact union_subset (exAM_en_opts_subset hA ho)
      (union_subset (hUB.trans hB) (cubAJ_reqEdges_subset hDsub))
  have hFcard : F.card < 2 * w + 2 := by
    have h1 : o.toFinset.card ≤ 1 := by cases o <;> simp
    have h2 := cubAJ_card_reqEdges_le hDsub
    have h3 : F.card ≤ o.toFinset.card + (U.card + (cubAJ_reqEdges D).card) := by
      rw [hFg]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    omega
  obtain ⟨i₀, hi₀⟩ := exAM_en_exists_idx F o (fun f hf ↦ (hFmem f).mpr (Or.inl hf))
  have hginj := cubAJ_lexEnum_injective F
  have hU : (univ.filter (fun i ↦ cubAJ_lexEnum F i ∈ U)).image (cubAJ_lexEnum F) = U := by
    ext f
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hf
      obtain ⟨i, hi⟩ := cubAJ_exists_lexEnum_eq F ((hFmem f).mpr (Or.inr (Or.inl hf)))
      exact ⟨i, by rw [hi]; exact hf, hi⟩
  have hdec := exAM_en_decode_filter hDsub (cubAJ_lexEnum F) (fun d hd f hf ↦
    cubAJ_exists_lexEnum_eq F
      ((hFmem f).mpr (Or.inr (Or.inr (cubAJ_mem_reqEdges.mpr ⟨d, hd, hf⟩)))))
  have hTsub : (univ.powersetCard 2).filter (fun t ↦ t.image (cubAJ_lexEnum F) ∈ D) ⊆
      univ.powersetCard 2 := filter_subset _ _
  refine ⟨⟨F.card, (cubAJ_lexEnum F, i₀, univ.filter (fun i ↦ cubAJ_lexEnum F i ∈ U),
    univ.filter (fun i ↦ {cubAJ_lexEnum F i} ∈ D),
    (univ.powersetCard 2).filter (fun t ↦ t.image (cubAJ_lexEnum F) ∈ D))⟩, ?_, ?_⟩
  · rw [exAM_en_mem_sigma]
    refine ⟨hFcard, fun i j h ↦ cubAJ_lexEnum_lt F h, fun i ↦ hFE (cubAJ_lexEnum_mem F i), ?_,
      hTsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cubAJ_image_lexEnum]
      exact hM2
    · have h1 : (univ.filter (fun i ↦ cubAJ_lexEnum F i ∈ U)).card = U.card := by
        rw [← card_image_of_injective _ hginj, hU]
      have h2 := cubAJ_en_card_decode
        (S := univ.filter (fun i ↦ {cubAJ_lexEnum F i} ∈ D)) hginj hTsub
      rw [hdec] at h2
      rw [h1, add_assoc, ← h2]
      exact hw
    · refine eq_univ_of_forall fun i ↦ ?_
      rw [mem_union, mem_union, mem_union]
      rcases (hFmem _).mp (cubAJ_lexEnum_mem F i) with h | h | h
      · rw [Option.mem_toFinset, Option.mem_def, ← hi₀, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, hai⟩ := h
        rw [hginj hai] at ha
        refine Or.inl (Or.inl (Or.inl ?_))
        rw [Option.mem_toFinset, Option.mem_def]
        exact ha
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ i, h⟩)))
      · rw [← hdec, cubAJ_en_mem_reqEdges_decode hginj, mem_union] at h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · intro i hi
      exact cubAJ_en_sign_of_mem (hDsub (mem_filter.mp hi).2)
    · intro t ht i hi j hj hij
      exact cubAJ_en_cross_of_mem (hDsub (mem_filter.mp ht).2)
        (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) (hginj.ne (ne_of_lt hij))
    · intro i hi
      exact hUB (mem_filter.mp hi).2
    · rw [exAM_en_mdistOK_iff, hi₀]
      exact ho
  · show (Option.map (cubAJ_lexEnum F) i₀,
      (univ.filter (fun i ↦ cubAJ_lexEnum F i ∈ U)).image (cubAJ_lexEnum F),
      cubAJ_decode ⟨F.card, (cubAJ_lexEnum F, univ.filter (fun i ↦ {cubAJ_lexEnum F i} ∈ D),
        (univ.powersetCard 2).filter (fun t ↦ t.image (cubAJ_lexEnum F) ∈ D))⟩) = (o, U, D)
    rw [hi₀, hU, hdec]

/-- **Master lists, uniform form.** The sum over the triples `(e₀, U, D)` of weight `w` of
`c(|U|, |D|) J_M({e₀} ∪ U ∪ E(D))` is the sum over the master lists with fewer than `2w + 2`
slots of `c(|U|, |S| + |T|)` times the constrained Pfaffian term of the list. -/
theorem exAM_en_master (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (A : Option (Finset (Sym2 V)))
    (hA : ∀ A0, A = some A0 → A0 ⊆ E) (B : Finset (Sym2 V)) (hB : B ⊆ E) (M : Matrix V V R)
    (c : ℕ → ℕ → R) (w : ℕ) :
    ∑ y ∈ exAM_en_trip E ε A B w, c y.2.1.card y.2.2.card * exAL_J M (exAM_en_req y) =
    ∑ m ∈ range (2 * w + 2), ∑ d ∈ exAM_mdata E ε A B w m,
      c d.2.2.1.card (d.2.2.2.1.card + d.2.2.2.2.card) * cubAJ_Jlist M m d.1 := by
  rw [sum_sigma' (range (2 * w + 2)) (exAM_mdata E ε A B w)
    (fun m d ↦ c d.2.2.1.card (d.2.2.2.1.card + d.2.2.2.2.card) * cubAJ_Jlist M m d.1)]
  refine Eq.trans (sum_subset
    (filter_subset (fun y ↦ cubAJ_IsMatching (exAM_en_req y)) _) ?_).symm ?_
  · intro y hy hy2
    have hM : ¬ cubAJ_IsMatching (exAM_en_req y) := fun hM ↦ hy2 (mem_filter.mpr ⟨hy, hM⟩)
    rw [exAL_J_of_not_isMatching M hM, mul_zero]
  · symm
    refine sum_nbij exAM_en_dec (fun d hd ↦ exAM_en_dec_mem hd) exAM_en_dec_injOn ?_ ?_
    · intro y hy
      rw [mem_coe, mem_filter] at hy
      obtain ⟨d, hd, hdy⟩ := exAM_en_surj hA hB hy.1 hy.2
      exact ⟨d, mem_coe.mpr hd, hdy⟩
    · rintro ⟨m, e, i₀, U, S, T⟩ hd
      obtain ⟨-, hlt, -, hM, hT, -, hcov, -, -, -, -⟩ := exAM_en_mem_sigma.mp hd
      have he := cubAJ_injective_of_lt hlt
      rw [exAM_en_req_dec he hcov, exAM_en_J_image M hlt hM]
      show _ = c (U.image e).card (cubAJ_decode ⟨m, (e, S, T)⟩).card * _
      rw [card_image_of_injective _ he, cubAJ_en_card_decode he hT]

/-- **Master lists, no distinguished edge.** For an ordered graph with edge set `E`, signs `ε`
and a set `B ⊆ E` of selectable edges, the sum over all pairs `(U, D)` of weight
`⌈|U|/2⌉ + |D| = w` (`U ⊆ B`, `D` a set of marks) of `c(|U|, |D|) J_M(U ∪ E(D))` is the sum
over the master lists (the distinct required edges in increasing order, with the record of
which ones are selected by `U`, by singleton marks and by pair marks) of
`c(|U|, |S| + |T|)` times the constrained Pfaffian term of the list. -/
theorem exAM_master_sum_none (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (B : Finset (Sym2 V))
    (hB : B ⊆ E) (M : Matrix V V R) (c : ℕ → ℕ → R) (w : ℕ) :
    ∑ x ∈ (B.powerset ×ˢ (cubAJ_marks E ε).powerset).filter
        (fun x ↦ (x.1.card + 1) / 2 + x.2.card = w),
      c x.1.card x.2.card * exAL_J M (∅ ∪ (x.1 ∪ cubAJ_reqEdges x.2)) =
    ∑ m ∈ range (2 * w + 2), ∑ d ∈ exAM_mdata E ε none B w m,
      c d.2.2.1.card (d.2.2.2.1.card + d.2.2.2.2.card) * cubAJ_Jlist M m d.1 := by
  rw [← exAM_en_master E ε none (fun A0 h ↦ nomatch h) B hB M c w]
  show _ = ∑ y ∈ ({none} : Finset (Option (Sym2 V))) ×ˢ _, _
  rw [sum_product, sum_singleton]
  simp only [exAM_en_req, Option.toFinset_none]

/-- **Master lists with a distinguished edge.** The same with one distinguished edge
`e₀ ∈ A ⊆ E` added to the requirements and summed over; the master list records its position.
Repeated requirements are merged (tex l.4087). -/
theorem exAM_master_sum_some (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (A : Finset (Sym2 V))
    (hA : A ⊆ E) (B : Finset (Sym2 V)) (hB : B ⊆ E) (M : Matrix V V R) (c : ℕ → ℕ → R)
    (w : ℕ) :
    ∑ e₀ ∈ A, ∑ x ∈ (B.powerset ×ˢ (cubAJ_marks E ε).powerset).filter
        (fun x ↦ (x.1.card + 1) / 2 + x.2.card = w),
      c x.1.card x.2.card * exAL_J M ({e₀} ∪ (x.1 ∪ cubAJ_reqEdges x.2)) =
    ∑ m ∈ range (2 * w + 2), ∑ d ∈ exAM_mdata E ε (some A) B w m,
      c d.2.2.1.card (d.2.2.2.1.card + d.2.2.2.2.card) * cubAJ_Jlist M m d.1 := by
  rw [← exAM_en_master E ε (some A) (fun A0 h ↦ Option.some.inj h ▸ hA) B hB M c w]
  show _ = ∑ y ∈ (A.image some : Finset (Option (Sym2 V))) ×ˢ _, _
  rw [sum_product, sum_image (fun a _ b _ h ↦ Option.some.inj h)]
  simp only [exAM_en_req, Option.toFinset_some]

end Ising3D
