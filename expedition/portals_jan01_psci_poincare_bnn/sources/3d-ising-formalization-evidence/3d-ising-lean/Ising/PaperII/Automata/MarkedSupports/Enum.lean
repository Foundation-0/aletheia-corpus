import Ising.PaperII.Automata.MarkedSupports.Lex

/-!
# Stage AJ: unique enumeration of marked supports (Lemma `mod:lem-canonical`, tex l.2145-2174)

For an edge set `E`, signs `ε` and `k ≥ 1`, the sets `D` of marks with `|D| = k` whose required
edges form a matching (`cubAJ_matchTerms E ε k`) correspond bijectively to the canonical data
`(m, e, S, T)` of `cubAJ_canonData E ε k` (`1 ≤ m ≤ 2k`, a strictly increasing list `e` of `m`
edges of `E` forming a matching, `S ⊆ {0, …, m-1}`, `T` a set of two-element index sets,
`|S| + |T| = k`, covering, negative signs on `S`, crossings on `T`):

* `cubAJ_decode_mem_matchTerms`, `cubAJ_reqEdges_decode`: valid data specify a set of `k` marks
  whose required-edge union is the listed support;
* `cubAJ_decode_encode`: listing the support of `D ⊆ 𝓜` in lexicographic order and reading off
  its singleton and pair marks recovers `D`;
* `cubAJ_encode_mem_canonData`, `cubAJ_decode_injOn`, `cubAJ_encode_decode`: the two
  operations are inverse bijections (`cubAJ_canonEquiv`);
* `cubAJ_J_decode`: the term `J_A(D)` is computed from the listed support;
* `cubAJ_sum_marks_card`: the part of cardinality `k` of the marked sum is a sum over the
  canonical data, each set of marks counted once (no factorial denominator).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- Membership of data `(m, e, S, T)` in the canonical data, spelled out. -/
theorem cubAJ_en_mem_canonData {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k m : ℕ}
    {e : Fin m → Sym2 V} {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} :
    (⟨m, (e, S, T)⟩ : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))) ∈
        cubAJ_canonData E ε k ↔ (1 ≤ m ∧ m ≤ 2 * k) ∧
      (∀ i j : Fin m, i < j → cubAJ_key (e i) < cubAJ_key (e j)) ∧ (∀ i, e i ∈ E) ∧
      cubAJ_IsMatching (univ.image e) ∧ T ⊆ univ.powersetCard 2 ∧
      S.card + T.card = k ∧ S ∪ T.biUnion id = univ ∧
      (∀ i ∈ S, ε (e i).inf (e i).sup = -1) ∧
      ∀ t ∈ T, ∀ i ∈ t, ∀ j ∈ t, i < j → cubAI_cross (e i) (e j) := by
  simp only [cubAJ_canonData, cubAJ_slotData, mem_sigma, mem_Icc, mem_filter, mem_univ, true_and]

/-- Membership in the set of marks of `E` of cardinality `k` whose required edges form a
matching, spelled out. -/
theorem cubAJ_en_mem_matchTerms {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ}
    {D : Finset (Finset (Sym2 V))} :
    D ∈ cubAJ_matchTerms E ε k ↔
      D ⊆ cubAJ_marks E ε ∧ D.card = k ∧ cubAJ_IsMatching (cubAJ_reqEdges D) := by
  simp only [cubAJ_matchTerms, mem_filter, mem_powerset]

omit [Fintype V] in
/-- Membership in the set of marks specified by data `(m, e, S, T)`: `{e i}` for `i ∈ S` or
`t.image e` for `t ∈ T`. -/
theorem cubAJ_en_mem_decode {m : ℕ} {e : Fin m → Sym2 V} {S : Finset (Fin m)}
    {T : Finset (Finset (Fin m))} {d : Finset (Sym2 V)} :
    d ∈ cubAJ_decode ⟨m, (e, S, T)⟩ ↔ (∃ i ∈ S, {e i} = d) ∨ ∃ t ∈ T, t.image e = d := by
  simp only [cubAJ_decode, mem_union, mem_image]

omit [Fintype V] in
/-- An injective list maps a two-element index set to a two-element set of pairs. -/
theorem cubAJ_en_card_image {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {T : Finset (Finset (Fin m))} (hT : T ⊆ univ.powersetCard 2) {t : Finset (Fin m)}
    (ht : t ∈ T) : (t.image e).card = 2 := by
  rw [card_image_of_injective _ he]
  exact (mem_powersetCard.mp (hT ht)).2

omit [Fintype V] in
/-- For an injective list `e` and `T` made of two-element sets, `{e i}` is one of the marks
specified by `(m, e, S, T)` iff `i ∈ S`. -/
theorem cubAJ_en_mem_decode_single {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} (hT : T ⊆ univ.powersetCard 2)
    (i : Fin m) : {e i} ∈ cubAJ_decode ⟨m, (e, S, T)⟩ ↔ i ∈ S := by
  rw [cubAJ_en_mem_decode]
  constructor
  · rintro (⟨j, hj, hji⟩ | ⟨t, ht, hti⟩)
    · rwa [← he (singleton_injective hji)]
    · have h2 := cubAJ_en_card_image he hT ht
      rw [hti, card_singleton] at h2
      exact absurd h2 (by omega)
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

omit [Fintype V] in
/-- For an injective list `e`, the image `t.image e` of a two-element index set `t` is one of
the marks specified by `(m, e, S, T)` iff `t ∈ T`. -/
theorem cubAJ_en_mem_decode_pair {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} {t : Finset (Fin m)} (ht : t.card = 2) :
    t.image e ∈ cubAJ_decode ⟨m, (e, S, T)⟩ ↔ t ∈ T := by
  rw [cubAJ_en_mem_decode]
  constructor
  · rintro (⟨j, hj, hjt⟩ | ⟨u, hu, hut⟩)
    · have h2 := congrArg card hjt
      rw [card_singleton, card_image_of_injective _ he, ht] at h2
      exact absurd h2 (by omega)
    · rwa [← image_injective he hut]
  · intro htT
    exact Or.inr ⟨t, htT, rfl⟩

omit [Fintype V] in
/-- For an injective list `e` and `T` made of two-element sets, the data `(m, e, S, T)`
specify `|S| + |T|` marks. -/
theorem cubAJ_en_card_decode {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} (hT : T ⊆ univ.powersetCard 2) :
    (cubAJ_decode ⟨m, (e, S, T)⟩).card = S.card + T.card := by
  have hdisj :
      Disjoint (S.image fun i ↦ ({e i} : Finset (Sym2 V))) (T.image fun t ↦ t.image e) := by
    rw [disjoint_left]
    intro d hd hd2
    obtain ⟨i, -, rfl⟩ := mem_image.mp hd
    obtain ⟨t, ht, hti⟩ := mem_image.mp hd2
    have h2 := cubAJ_en_card_image he hT ht
    rw [hti, card_singleton] at h2
    exact absurd h2 (by omega)
  unfold cubAJ_decode
  dsimp only
  rw [card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun a b h ↦ he (singleton_injective h)),
    card_image_of_injective _ (image_injective he)]

omit [Fintype V] in
/-- For an injective list `e`, the pair `e i` is a required edge of the marks specified by
`(m, e, S, T)` iff `i` lies in `S` or in a member of `T`. -/
theorem cubAJ_en_mem_reqEdges_decode {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} (i : Fin m) :
    e i ∈ cubAJ_reqEdges (cubAJ_decode ⟨m, (e, S, T)⟩) ↔ i ∈ S ∪ T.biUnion id := by
  rw [cubAJ_mem_reqEdges, mem_union, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hid⟩
    rcases cubAJ_en_mem_decode.mp hd with ⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [he (mem_singleton.mp hid)]
      exact Or.inl hj
    · obtain ⟨a, ha, hai⟩ := mem_image.mp hid
      rw [← he hai]
      exact Or.inr ⟨t, ht, ha⟩
  · rintro (hi | ⟨t, ht, hit⟩)
    · exact ⟨{e i}, cubAJ_en_mem_decode.mpr (Or.inl ⟨i, hi, rfl⟩), mem_singleton_self _⟩
    · exact ⟨t.image e, cubAJ_en_mem_decode.mpr (Or.inr ⟨t, ht, rfl⟩), mem_image_of_mem _ hit⟩

omit [Fintype V] in
/-- For an injective list `e` and data `(m, e, S, T)` with `S ∪ ⋃ T` covering all indices,
the required edges of the specified marks are the listed pairs. -/
theorem cubAJ_en_reqEdges_decode {m : ℕ} {e : Fin m → Sym2 V} (he : Function.Injective e)
    {S : Finset (Fin m)} {T : Finset (Finset (Fin m))} (hcov : S ∪ T.biUnion id = univ) :
    cubAJ_reqEdges (cubAJ_decode ⟨m, (e, S, T)⟩) = univ.image e := by
  ext f
  constructor
  · intro hf
    obtain ⟨d, hd, hfd⟩ := cubAJ_mem_reqEdges.mp hf
    rcases cubAJ_en_mem_decode.mp hd with ⟨j, -, rfl⟩ | ⟨t, -, rfl⟩
    · rw [mem_singleton.mp hfd]
      exact mem_image_of_mem _ (mem_univ j)
    · obtain ⟨a, -, rfl⟩ := mem_image.mp hfd
      exact mem_image_of_mem _ (mem_univ a)
  · intro hf
    obtain ⟨i, -, rfl⟩ := mem_image.mp hf
    rw [cubAJ_en_mem_reqEdges_decode he, hcov]
    exact mem_univ i

omit [Fintype V] in
/-- The required edge of a singleton mark has negative sign. -/
theorem cubAJ_en_sign_of_mem {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {x : Sym2 V}
    (hx : {x} ∈ cubAJ_marks E ε) : ε x.inf x.sup = -1 := by
  rcases cubAJ_mem_marks.mp hx with ⟨f, -, hf, h⟩ | ⟨f, -, g, -, hc, h⟩
  · rwa [singleton_inj.mp h]
  · have h2 := congrArg card h
    rw [card_singleton, cubAJ_card_pair hc] at h2
    exact absurd h2 (by omega)

omit [Fintype V] in
/-- Two distinct required edges of a mark cross. -/
theorem cubAJ_en_cross_of_mem {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {d : Finset (Sym2 V)}
    (hd : d ∈ cubAJ_marks E ε) {x y : Sym2 V} (hx : x ∈ d) (hy : y ∈ d) (hxy : x ≠ y) :
    cubAI_cross x y := by
  rcases cubAJ_mem_marks.mp hd with ⟨f, -, -, rfl⟩ | ⟨f, -, g, -, hc, rfl⟩
  · rw [mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · rw [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hc
    · exact (cubAI_cross_comm _ _).mp hc
    · exact absurd rfl hxy

/-- Valid data specify a set of `k` marks of `E` whose required edges form a matching. -/
theorem cubAJ_decode_mem_matchTerms {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ}
    {c : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))}
    (hc : c ∈ cubAJ_canonData E ε k) : cubAJ_decode c ∈ cubAJ_matchTerms E ε k := by
  obtain ⟨m, e, S, T⟩ := c
  obtain ⟨-, hlt, hE, hM, hT, hcard, hcov, hS, hTc⟩ := cubAJ_en_mem_canonData.mp hc
  have he := cubAJ_injective_of_lt hlt
  refine cubAJ_en_mem_matchTerms.mpr ⟨fun d hd ↦ ?_, ?_, ?_⟩
  · rcases cubAJ_en_mem_decode.mp hd with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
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
  · rw [cubAJ_en_card_decode he hT, hcard]
  · rw [cubAJ_en_reqEdges_decode he hcov]
    exact hM

/-- The required-edge union of the marks specified by valid data is the listed support. -/
theorem cubAJ_reqEdges_decode {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ}
    {c : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))}
    (hc : c ∈ cubAJ_canonData E ε k) : cubAJ_reqEdges (cubAJ_decode c) = univ.image c.2.1 := by
  obtain ⟨m, e, S, T⟩ := c
  obtain ⟨-, hlt, -, -, -, -, hcov, -, -⟩ := cubAJ_en_mem_canonData.mp hc
  exact cubAJ_en_reqEdges_decode (cubAJ_injective_of_lt hlt) hcov

omit [Fintype V] in
/-- Encoding a set of marks of `E` and decoding the result gives back the set. -/
theorem cubAJ_decode_encode {E : Finset (Sym2 V)} {ε : V → V → ℤˣ}
    {D : Finset (Finset (Sym2 V))} (hD : D ⊆ cubAJ_marks E ε) :
    cubAJ_decode (cubAJ_encode D) = D := by
  set F := cubAJ_reqEdges D
  set g := cubAJ_lexEnum F
  have henc : cubAJ_encode D = ⟨F.card, (g, univ.filter (fun i ↦ {g i} ∈ D),
      (univ.powersetCard 2).filter (fun t ↦ t.image g ∈ D))⟩ := rfl
  rw [henc]
  ext d
  rw [cubAJ_en_mem_decode]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp ht).2
  · intro hd
    have hF : ∀ f ∈ d, ∃ i, g i = f := fun f hf ↦
      cubAJ_exists_lexEnum_eq F (cubAJ_mem_reqEdges.mpr ⟨d, hd, hf⟩)
    rcases cubAJ_mem_marks.mp (hD hd) with ⟨f, -, -, rfl⟩ | ⟨f, -, f2, -, hc, rfl⟩
    · obtain ⟨i, hi⟩ := hF f (mem_singleton_self f)
      refine Or.inl ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, by rw [hi]⟩
      rwa [hi]
    · obtain ⟨i, hi⟩ := hF f (mem_insert_self f {f2})
      obtain ⟨j, hj⟩ := hF f2 (mem_insert_of_mem (mem_singleton_self f2))
      have hij : i ≠ j := by
        rintro rfl
        exact cubAJ_ne_of_cross hc (hi.symm.trans hj)
      have himg : ({i, j} : Finset (Fin F.card)).image g = {f, f2} := by
        rw [image_insert, image_singleton, hi, hj]
      refine Or.inr ⟨{i, j}, mem_filter.mpr ⟨?_, ?_⟩, himg⟩
      · exact mem_powersetCard.mpr ⟨subset_univ _, card_pair hij⟩
      · rwa [himg]

/-- For `k ≥ 1`, the data of a set of `k` marks whose required edges form a matching are
valid canonical data. -/
theorem cubAJ_encode_mem_canonData {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ} (hk : 1 ≤ k)
    {D : Finset (Finset (Sym2 V))} (hD : D ∈ cubAJ_matchTerms E ε k) :
    cubAJ_encode D ∈ cubAJ_canonData E ε k := by
  obtain ⟨hDsub, hDcard, hDM⟩ := cubAJ_en_mem_matchTerms.mp hD
  set F := cubAJ_reqEdges D
  set g := cubAJ_lexEnum F
  set S := univ.filter (fun i ↦ {g i} ∈ D)
  set T := (univ.powersetCard 2).filter (fun t ↦ t.image g ∈ D)
  have henc : cubAJ_encode D = ⟨F.card, (g, S, T)⟩ := rfl
  have hdec : cubAJ_decode ⟨F.card, (g, S, T)⟩ = D := henc ▸ cubAJ_decode_encode hDsub
  have hginj : Function.Injective g := cubAJ_lexEnum_injective F
  have hTsub : T ⊆ univ.powersetCard 2 := filter_subset _ _
  rw [henc, cubAJ_en_mem_canonData]
  refine ⟨⟨?_, ?_⟩, fun i j h ↦ cubAJ_lexEnum_lt F h,
    fun i ↦ cubAJ_reqEdges_subset hDsub (cubAJ_lexEnum_mem F i), ?_, hTsub, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := card_pos.mp (hDcard ▸ hk : 0 < D.card)
    obtain ⟨f, hf⟩ := card_pos.mp (cubAJ_marks_card (hDsub hd)).2.1
    exact card_pos.mpr ⟨f, cubAJ_mem_reqEdges.mpr ⟨d, hd, hf⟩⟩
  · rw [← hDcard]
    exact cubAJ_card_reqEdges_le hDsub
  · rw [cubAJ_image_lexEnum]
    exact hDM
  · rw [← cubAJ_en_card_decode hginj hTsub, hdec, hDcard]
  · refine eq_univ_of_forall fun i ↦ ?_
    rw [← cubAJ_en_mem_reqEdges_decode hginj, hdec]
    exact cubAJ_lexEnum_mem F i
  · intro i hi
    exact cubAJ_en_sign_of_mem (hDsub (mem_filter.mp hi).2)
  · intro t ht i hi j hj hij
    exact cubAJ_en_cross_of_mem (hDsub (mem_filter.mp ht).2) (mem_image_of_mem g hi)
      (mem_image_of_mem g hj) (hginj.ne (ne_of_lt hij))

/-- Decoding is injective on the canonical data. -/
theorem cubAJ_decode_injOn {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ} :
    Set.InjOn cubAJ_decode (cubAJ_canonData E ε k : Set
      (Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m)))) := by
  rintro ⟨m, e, S, T⟩ hc ⟨m2, e2, S2, T2⟩ hc2 h
  rw [mem_coe] at hc hc2
  obtain ⟨-, hlt, -, -, hT, -, hcov, -, -⟩ := cubAJ_en_mem_canonData.mp hc
  obtain ⟨-, hlt2, -, -, hT2, -, hcov2, -, -⟩ := cubAJ_en_mem_canonData.mp hc2
  have he := cubAJ_injective_of_lt hlt
  have he2 := cubAJ_injective_of_lt hlt2
  have him : univ.image e = univ.image e2 := by
    rw [← cubAJ_en_reqEdges_decode he hcov, ← cubAJ_en_reqEdges_decode he2 hcov2, h]
  have hm : m = m2 := by
    have h2 := congrArg card him
    rwa [card_image_of_injective _ he, card_image_of_injective _ he2, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin] at h2
  subst hm
  have h1 : (univ.image (cubAJ_key ∘ e)).card = m := by
    rw [card_image_of_injective _ (cubAJ_key_injective.comp he), card_univ, Fintype.card_fin]
  have hkey : cubAJ_key ∘ e = cubAJ_key ∘ e2 := by
    rw [orderEmbOfFin_unique h1 (f := cubAJ_key ∘ e) (fun i ↦ mem_image_of_mem _ (mem_univ i))
      (fun i j hij ↦ hlt i j hij)]
    refine (orderEmbOfFin_unique h1 (f := cubAJ_key ∘ e2) (fun i ↦ ?_)
      (fun i j hij ↦ hlt2 i j hij)).symm
    rw [← image_image, him, image_image]
    exact mem_image_of_mem _ (mem_univ i)
  have hee : e = e2 := funext fun i ↦ cubAJ_key_injective (congrFun hkey i)
  subst hee
  have hSS : S = S2 := by
    ext i
    rw [← cubAJ_en_mem_decode_single he hT, h, cubAJ_en_mem_decode_single he hT2]
  have hTT : T = T2 := by
    ext t
    constructor
    · intro ht
      have ht2 := (mem_powersetCard.mp (hT ht)).2
      rwa [← cubAJ_en_mem_decode_pair he ht2, h, cubAJ_en_mem_decode_pair he ht2] at ht
    · intro ht
      have ht2 := (mem_powersetCard.mp (hT2 ht)).2
      rwa [← cubAJ_en_mem_decode_pair he ht2, ← h, cubAJ_en_mem_decode_pair he ht2] at ht
  rw [hSS, hTT]

/-- Decoding valid data and encoding the result gives back the data. -/
theorem cubAJ_encode_decode {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ}
    {c : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))}
    (hc : c ∈ cubAJ_canonData E ε k) : cubAJ_encode (cubAJ_decode c) = c := by
  have hk : 1 ≤ k := by
    have h1 := (mem_sigma.mp hc).1
    rw [mem_Icc] at h1
    omega
  have hD := cubAJ_decode_mem_matchTerms hc
  exact cubAJ_decode_injOn (cubAJ_encode_mem_canonData hk hD) hc
    (cubAJ_decode_encode (cubAJ_en_mem_matchTerms.mp hD).1)

/-- The bijection of Lemma `mod:lem-canonical` (`k ≥ 1`): sets of `k` marks of `E` whose
required edges form a matching correspond to canonical data, by `cubAJ_encode` with inverse
`cubAJ_decode`. -/
def cubAJ_canonEquiv (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (k : ℕ) (hk : 1 ≤ k) :
    {D // D ∈ cubAJ_matchTerms E ε k} ≃ {c // c ∈ cubAJ_canonData E ε k} where
  toFun D := ⟨cubAJ_encode D.1, cubAJ_encode_mem_canonData hk D.2⟩
  invFun c := ⟨cubAJ_decode c.1, cubAJ_decode_mem_matchTerms c.2⟩
  left_inv D := Subtype.ext (cubAJ_decode_encode (mem_powerset.mp (mem_filter.mp D.2).1))
  right_inv c := Subtype.ext (cubAJ_encode_decode c.2)

/-- The term `J_A(D)` of the marks specified by valid data `(m, e, S, T)` is computed from the
listed support: `J_A(D) = (-1)^m (∏_i A_{u_i v_i}) Pf(G_I)`, `e i = {u_i < v_i}`. -/
theorem cubAJ_J_decode (A : Matrix V V R) {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {k : ℕ}
    {c : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))}
    (hc : c ∈ cubAJ_canonData E ε k) :
    cubAJ_J A (cubAJ_decode c) = cubAJ_Jlist A c.1 c.2.1 := by
  have hM := (cubAJ_en_mem_matchTerms.mp (cubAJ_decode_mem_matchTerms hc)).2.2
  have h := cubAJ_encode_decode hc
  unfold cubAJ_J
  simp only [hM, ↓reduceIte]
  calc cubAJ_Jlist A (cubAJ_reqEdges (cubAJ_decode c)).card
        (cubAJ_lexEnum (cubAJ_reqEdges (cubAJ_decode c)))
      = cubAJ_Jlist A (cubAJ_encode (cubAJ_decode c)).1 (cubAJ_encode (cubAJ_decode c)).2.1 := rfl
    _ = cubAJ_Jlist A c.1 c.2.1 := by rw [h]

/-- **Unique enumeration of marked supports** (sum form). For `k ≥ 1`, the part of cardinality
`k` of the marked sum `∑_D (-2)^{|D|} J_A(D)` is the sum over the canonical data `(m, e, S, T)`
of `(-2)^k (-1)^m (∏_i A_{u_i v_i}) Pf(G_I)`; every set of marks is counted exactly once. -/
theorem cubAJ_sum_marks_card (A : Matrix V V R) (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ D ∈ (cubAJ_marks E ε).powerset.filter (fun D ↦ D.card = k), (-2) ^ D.card * cubAJ_J A D =
      ∑ c ∈ cubAJ_canonData E ε k, (-2) ^ k * cubAJ_Jlist A c.1 c.2.1 := by
  rw [← sum_subset (s₁ := cubAJ_matchTerms E ε k)]
  · refine sum_nbij' cubAJ_encode cubAJ_decode (fun D hD ↦ cubAJ_encode_mem_canonData hk hD)
      (fun c hc ↦ cubAJ_decode_mem_matchTerms hc)
      (fun D hD ↦ cubAJ_decode_encode (cubAJ_en_mem_matchTerms.mp hD).1)
      (fun c hc ↦ cubAJ_encode_decode hc) (fun D hD ↦ ?_)
    obtain ⟨-, hcard, hM⟩ := cubAJ_en_mem_matchTerms.mp hD
    unfold cubAJ_J
    simp only [hM, ↓reduceIte, hcard]
    rfl
  · intro D hD
    obtain ⟨hsub, hcard, -⟩ := cubAJ_en_mem_matchTerms.mp hD
    exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hcard⟩
  · intro D hD hD2
    rw [mem_filter, mem_powerset] at hD
    have hM : ¬ cubAJ_IsMatching (cubAJ_reqEdges D) := fun hM ↦
      hD2 (cubAJ_en_mem_matchTerms.mpr ⟨hD.1, hD.2, hM⟩)
    unfold cubAJ_J
    simp only [hM, ↓reduceIte, mul_zero]

end Ising3D
