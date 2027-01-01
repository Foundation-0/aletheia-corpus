import Ising.PaperII.Automata.MarkedSupports.Lex

/-!
# Stage AJ: the marked identity (Def. `mod:def-marks`, Prop. `mod:prop-marked-identity`)

Tex l.2099-2143 of `manuscript/cubic_ising_ams.tex`. Let `W` be a matrix on a finite linear order
`V`, `ε` signs, `A = cubAI_signMat W ε` the signed matrix, `𝓔` the underlying graph of `W` and
`𝓜 = cubAJ_markSet W ε` the marks.

* `cubAJ_J_empty`, `cubAJ_J_of_not_isMatching`, `cubAJ_J_eq_of_enum`: `J_A(∅) = 1`,
  `J_A(D) = 0` if `E(D)` is not a matching, and otherwise `J_A(D)` may be computed with any
  orientation and order of the edges of `E(D)` (the definition is unambiguous);
* `cubAJ_card_present`: exactly `cr(M) + s(M)` marks are present in a perfect matching `M ⊆ 𝓔`
  (`s(M)` = number of edges of `M` with negative sign);
* `cubAJ_pfWeight_eq`: the Pfaffian weight of `M` is `(-1)^{cr(M)+s(M)} w(M)`;
* `cubAJ_haf_eq_sum_constrained`: `Haf W = ∑_{D ⊆ 𝓜} (-2)^{|D|} ∑_{M ⊇ E(D)} (-1)^{cr M} ∏ A`;
* `cubAJ_constrained_sum_eq`: the constrained sum is `Pf A · J_A(D)`;
* `cubAJ_marked_identity_of_isUnit`, `cubAJ_marked_identity`:
  `Haf W / Pf A = ∑_D (-2)^{|D|} J_A(D)`;
* `cubAJ_marked_identity_mod`: modulo `2^p` the sum may be restricted to `|D| < p`;
* `cubAJ_marked_bounds`: a surviving term requires at most `2(p-1)` edges, and its Pfaffian
  has order at most `4(p-1)`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-! ### The terms `J_A(D)` -/

/-- The constrained Pfaffian term of the empty list of edges is `1`. -/
theorem cubAJ_Jlist_lexEnum_empty (A : Matrix V V R) :
    cubAJ_Jlist A (∅ : Finset (Sym2 V)).card (cubAJ_lexEnum ∅) = 1 := by
  have : IsEmpty (Fin (∅ : Finset (Sym2 V)).card) := ⟨fun i ↦ absurd i.2 (by simp)⟩
  have : IsEmpty (Fin (2 * (∅ : Finset (Sym2 V)).card)) := ⟨fun i ↦ absurd i.2 (by simp)⟩
  unfold cubAJ_Jlist
  rw [cubAI_Pf_isEmpty, univ_eq_empty, prod_empty]
  simp

/-- `J_A(∅) = 1`. -/
theorem cubAJ_J_empty (A : Matrix V V R) : cubAJ_J A ∅ = 1 := by
  have hE : cubAJ_reqEdges (∅ : Finset (Finset (Sym2 V))) = ∅ := by
    unfold cubAJ_reqEdges
    simp
  have hM : cubAJ_IsMatching (cubAJ_reqEdges (∅ : Finset (Finset (Sym2 V)))) := by
    rw [hE]
    exact ⟨fun e he ↦ absurd he (notMem_empty e), fun x ↦ by simp⟩
  unfold cubAJ_J
  simp only [hM, ↓reduceIte]
  have key : ∀ F : Finset (Sym2 V), F = ∅ → cubAJ_Jlist A F.card (cubAJ_lexEnum F) = 1 := by
    rintro F rfl
    exact cubAJ_Jlist_lexEnum_empty A
  exact key _ hE

/-- `J_A(D) = 0` if the required edges of `D` do not form a matching. -/
theorem cubAJ_J_of_not_isMatching (A : Matrix V V R) {D : Finset (Finset (Sym2 V))}
    (hD : ¬ cubAJ_IsMatching (cubAJ_reqEdges D)) : cubAJ_J A D = 0 := by
  unfold cubAJ_J
  simp only [hD, ↓reduceIte]

/-- If `E(D)` is a matching, `J_A(D)` is the constrained Pfaffian term of the lexicographic
listing of `E(D)`. -/
theorem cubAJ_J_of_isMatching (A : Matrix V V R) {D : Finset (Finset (Sym2 V))}
    (hD : cubAJ_IsMatching (cubAJ_reqEdges D)) :
    cubAJ_J A D = cubAJ_Jlist A (cubAJ_reqEdges D).card (cubAJ_lexEnum (cubAJ_reqEdges D)) := by
  unfold cubAJ_J
  simp only [hD, ↓reduceIte]

/-- The constrained Pfaffian term of a list `e` is the term of Lemma `mod:lem-cofactor` for the
orientation `u_i = (e i).inf`, `v_i = (e i).sup`. -/
theorem cubAJ_Jlist_eq (A : Matrix V V R) (m : ℕ) (e : Fin m → Sym2 V) :
    cubAJ_Jlist A m e = (-1) ^ m * (∏ i, A (e i).inf (e i).sup) *
      cubAI_Pf (A⁻¹.submatrix (cubAI_pairList m (fun i ↦ (e i).inf) (fun i ↦ (e i).sup))
        (cubAI_pairList m (fun i ↦ (e i).inf) (fun i ↦ (e i).sup))) := rfl

omit [Fintype V] in
/-- The edges `s(u_i, v_i)` of the lexicographic listing of `F`, oriented `(inf, sup)`, form `F`.
-/
theorem cubAJ_image_mk_lexEnum (F : Finset (Sym2 V)) :
    univ.image (fun i ↦ s((cubAJ_lexEnum F i).inf, (cubAJ_lexEnum F i).sup)) = F := by
  simp only [cubAJ_mk_endpoints (cubAJ_lexEnum F)]
  exact cubAJ_image_lexEnum F

/-- **`J_A(D)` is unambiguous** (Definition `mod:def-marks`, via Lemma `mod:lem-cofactor`). Let
`A` be skew-symmetric with zero diagonal and `Pf A` a unit. If `E(D)` is a matching, then for
every orientation and order of its edges, given by `r` oriented edges `(u_i, v_i)` with
endpoint list `I` without repetition and `{ {u_i, v_i} } = E(D)`,
`J_A(D) = (-1)^r (∏_i A_{u_i v_i}) Pf(G_I)`, `G = A⁻¹`. -/
theorem cubAJ_J_eq_of_enum (A : Matrix V V R) (hA : cubAI_IsAlt A) (hPf : IsUnit (cubAI_Pf A))
    {D : Finset (Finset (Sym2 V))} (hD : cubAJ_IsMatching (cubAJ_reqEdges D)) (r : ℕ)
    (u v : Fin r → V) (hI : Function.Injective (cubAI_pairList r u v))
    (hE : univ.image (fun i ↦ s(u i, v i)) = cubAJ_reqEdges D) :
    cubAJ_J A D =
      (-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) := by
  rw [cubAJ_J_of_isMatching A hD, cubAJ_Jlist_eq]
  set F := cubAJ_reqEdges D
  have hM : cubAJ_IsMatching (univ.image (cubAJ_lexEnum F)) := by
    rw [cubAJ_image_lexEnum]
    exact hD
  exact cubAI_constrained_indep A hA hPf _ _ u v
    (cubAJ_endpts_injective (cubAJ_lexEnum_injective F) hM) hI
    (by rw [cubAJ_image_mk_lexEnum, hE])

/-! ### Present marks and Pfaffian weights -/

omit [Fintype V] in
/-- The singleton marks present in a matching `M ⊆ E` are the `{e}`, `e ∈ M` with negative
sign. -/
theorem cubAJ_singleMarks_present {E M : Finset (Sym2 V)} (ε : V → V → ℤˣ) (hM : M ⊆ E) :
    (cubAJ_singleMarks E ε).filter (· ⊆ M) =
      (M.filter fun e ↦ ε e.inf e.sup = -1).image fun e ↦ {e} := by
  ext d
  simp only [mem_filter, cubAJ_mem_singleMarks, mem_image]
  constructor
  · rintro ⟨⟨e, -, hε, rfl⟩, hd⟩
    exact ⟨e, ⟨singleton_subset_iff.mp hd, hε⟩, rfl⟩
  · rintro ⟨e, ⟨he, hε⟩, rfl⟩
    exact ⟨⟨e, hM he, hε, rfl⟩, singleton_subset_iff.mpr he⟩

omit [Fintype V] in
/-- The pair marks present in a matching `M ⊆ E` are the `{e, f}` for the ordered pairs counted
by `cr(M)`. -/
theorem cubAJ_pairMarks_present {E M : Finset (Sym2 V)} (hM : M ⊆ E) :
    (cubAJ_pairMarks E).filter (· ⊆ M) =
      ((M ×ˢ M).filter fun q ↦ q.1.inf < q.2.inf ∧ q.2.inf < q.1.sup ∧ q.1.sup < q.2.sup).image
        fun q ↦ {q.1, q.2} := by
  ext d
  simp only [mem_filter, cubAJ_mem_pairMarks, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨e, -, f, -, hc, rfl⟩, hd⟩
    have he : e ∈ M := hd (mem_insert_self e {f})
    have hf : f ∈ M := hd (mem_insert_of_mem (mem_singleton_self f))
    rcases hc with hc | hc
    · exact ⟨e, f, ⟨⟨he, hf⟩, hc⟩, rfl⟩
    · exact ⟨f, e, ⟨⟨hf, he⟩, hc⟩, pair_comm f e⟩
  · rintro ⟨e, f, ⟨⟨he, hf⟩, hc⟩, rfl⟩
    exact ⟨⟨e, hM he, f, hM hf, Or.inl hc, rfl⟩, insert_subset he (singleton_subset_iff.mpr hf)⟩

omit [Fintype V] in
/-- **Number of present marks** (proof of Prop. `mod:prop-marked-identity`, l.2133): exactly
`cr(M) + s(M)` marks of `E` are present in a set `M ⊆ E` of edges, where `s(M)` is the number
of edges of `M` with negative sign. -/
theorem cubAJ_card_present {E M : Finset (Sym2 V)} (ε : V → V → ℤˣ) (hM : M ⊆ E) :
    ((cubAJ_marks E ε).filter (· ⊆ M)).card =
      cubAI_cr M + (M.filter fun e ↦ ε e.inf e.sup = -1).card := by
  unfold cubAJ_marks
  rw [filter_union, card_union_of_disjoint, cubAJ_singleMarks_present ε hM,
    cubAJ_pairMarks_present hM, card_image_of_injective _ singleton_injective, add_comm]
  · congr 1
    rw [cubAI_cr]
    refine card_image_of_injOn fun q hq q' hq' h ↦ ?_
    simp only [mem_coe, mem_filter, mem_product] at hq hq'
    have h1 : q'.1 ∈ ({q.1, q.2} : Finset (Sym2 V)) := by
      rw [h]
      exact mem_insert_self _ _
    have h2 : q'.2 ∈ ({q.1, q.2} : Finset (Sym2 V)) := by
      rw [h]
      exact mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hq'
      exact absurd hq'.2.1 (lt_irrefl _)
    · exact (Prod.ext h1 h2).symm
    · rw [h1, h2] at hq'
      exact absurd (lt_trans hq.2.1 hq'.2.1) (lt_irrefl _)
    · rw [h1, h2] at hq'
      exact absurd hq'.2.1 (lt_irrefl _)
  · rw [disjoint_left]
    intro d hd hd'
    rcases cubAJ_mem_singleMarks.mp (mem_filter.mp hd).1 with ⟨e, -, -, rfl⟩
    rcases cubAJ_mem_pairMarks.mp (mem_filter.mp hd').1 with ⟨f, -, g, -, hc, hfg⟩
    have := congrArg card hfg
    rw [card_singleton, cubAJ_card_pair hc] at this
    omega

omit [Fintype V] in
/-- The product of the signs over a set of edges is `(-1)^{s(M)}`. -/
theorem cubAJ_prod_sign (ε : V → V → ℤˣ) (M : Finset (Sym2 V)) :
    ∏ e ∈ M, (((ε e.inf e.sup : ℤˣ) : ℤ) : R) =
      (-1) ^ (M.filter fun e ↦ ε e.inf e.sup = -1).card := by
  rw [← prod_filter_mul_prod_filter_not M (fun e ↦ ε e.inf e.sup = -1)]
  have h1 : ∏ e ∈ M.filter (fun e ↦ ε e.inf e.sup = -1), (((ε e.inf e.sup : ℤˣ) : ℤ) : R) =
      (-1) ^ (M.filter fun e ↦ ε e.inf e.sup = -1).card := by
    rw [← prod_const]
    refine prod_congr rfl fun e he ↦ ?_
    rw [(mem_filter.mp he).2]
    simp
  have h2 : ∏ e ∈ M.filter (fun e ↦ ¬ ε e.inf e.sup = -1),
      (((ε e.inf e.sup : ℤˣ) : ℤ) : R) = 1 := by
    refine prod_eq_one fun e he ↦ ?_
    rcases Int.units_eq_one_or (ε e.inf e.sup) with h | h
    · rw [h]
      simp
    · exact absurd h (mem_filter.mp he).2
  rw [h1, h2, mul_one]

/-- **Pfaffian weight of a perfect matching** (proof of Prop. `mod:prop-marked-identity`,
l.2131-2132): for a perfect matching `M` of `V`, `(-1)^{cr M} ∏_{e ∈ M} A_e =
(-1)^{cr(M) + s(M)} w(M)`, `A = cubAI_signMat W ε`, `w(M) = ∏_{e ∈ M} w_e`. -/
theorem cubAJ_pfWeight_eq (W : Matrix V V R) (ε : V → V → ℤˣ) {M : Finset (Sym2 V)}
    (hM : M ∈ evenDetMatchings V) :
    (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup =
      (-1) ^ (cubAI_cr M + (M.filter fun e ↦ ε e.inf e.sup = -1).card) *
        ∏ e ∈ M, W e.inf e.sup := by
  have h : ∀ e ∈ M, cubAI_signMat W ε e.inf e.sup = ((ε e.inf e.sup : ℤ) : R) * W e.inf e.sup :=
    fun e he ↦ cubAI_signMat_of_lt W ε (cubAI_inf_lt_sup ((evenDetMatchings_mem_iff.mp hM).1 e he))
  rw [prod_congr rfl h, prod_mul_distrib, cubAJ_prod_sign, pow_add]
  ring

/-! ### The marked identity -/

/-- Expansion of the hafnian over the present marks (proof of Prop. `mod:prop-marked-identity`,
l.2134-2141): `Haf W = ∑_{D ⊆ 𝓜} (-2)^{|D|} ∑_{M ⊇ E(D)} (-1)^{cr M} ∏_{e ∈ M} A_e`, the inner
sum over the perfect matchings of the underlying graph containing the required edges. -/
theorem cubAJ_haf_eq_sum_constrained (W : Matrix V V R) (ε : V → V → ℤˣ) :
    cubAI_Haf W = ∑ D ∈ (cubAJ_markSet W ε).powerset, (-2) ^ D.card *
      ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph W)).filter (fun M ↦ cubAJ_reqEdges D ⊆ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup := by
  set PM := cubAI_perfectMatchings (cubAI_graph W)
  set PW : Finset (Sym2 V) → R :=
    fun M ↦ (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup
  have hw : ∀ M ∈ PM, ∏ e ∈ M, W e.inf e.sup =
      ∑ D ∈ ((cubAJ_markSet W ε).filter (· ⊆ M)).powerset, (-2) ^ D.card * PW M := by
    intro M hM
    have hM' := mem_filter.mp hM
    rw [← sum_mul]
    have hsum : ∑ D ∈ ((cubAJ_markSet W ε).filter (· ⊆ M)).powerset, ((-2 : R)) ^ D.card =
        (-1) ^ (cubAI_cr M + (M.filter fun e ↦ ε e.inf e.sup = -1).card) := by
      rw [cubAJ_markSet, ← cubAJ_card_present ε hM'.2]
      have := sum_pow_mul_eq_add_pow (-2 : R) 1 ((cubAJ_marks (cubAI_graph W) ε).filter (· ⊆ M))
      simp only [one_pow, mul_one] at this
      rw [this]
      norm_num
    rw [hsum]
    show _ = _ * ((-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup)
    rw [cubAJ_pfWeight_eq W ε hM'.1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc cubAI_Haf W = ∑ M ∈ PM, ∏ e ∈ M, W e.inf e.sup := rfl
    _ = ∑ M ∈ PM, ∑ D ∈ ((cubAJ_markSet W ε).filter (· ⊆ M)).powerset, (-2) ^ D.card * PW M :=
        sum_congr rfl hw
    _ = ∑ D ∈ (cubAJ_markSet W ε).powerset,
          ∑ M ∈ PM.filter (fun M ↦ cubAJ_reqEdges D ⊆ M), (-2) ^ D.card * PW M := by
        refine sum_comm' fun M D ↦ ?_
        simp only [mem_powerset, mem_filter, subset_iff, cubAJ_mem_reqEdges]
        constructor
        · rintro ⟨hM, hD⟩
          exact ⟨⟨hM, fun e ⟨d, hd, he⟩ ↦ (hD hd).2 he⟩, fun d hd ↦ (hD hd).1⟩
        · rintro ⟨⟨hM, hE⟩, hD⟩
          exact ⟨hM, fun d hd ↦ ⟨hD hd, fun e he ↦ hE ⟨d, hd, he⟩⟩⟩
    _ = _ := sum_congr rfl fun D _ ↦ by rw [mul_sum]

/-- **Constrained sums** (Lemma `mod:lem-cofactor` in the form used in the proof of Prop.
`mod:prop-marked-identity`): if `Pf A` is a unit, `A = cubAI_signMat W ε`, then for every set
`D` of marks the signed sum over the perfect matchings of the graph containing `E(D)` is
`Pf A · J_A(D)` (both sides vanish if `E(D)` is not a matching). -/
theorem cubAJ_constrained_sum_eq (W : Matrix V V R) (ε : V → V → ℤˣ)
    (hPf : IsUnit (cubAI_Pf (cubAI_signMat W ε))) (D : Finset (Finset (Sym2 V))) :
    ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph W)).filter (fun M ↦ cubAJ_reqEdges D ⊆ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, cubAI_signMat W ε e.inf e.sup =
      cubAI_Pf (cubAI_signMat W ε) * cubAJ_J (cubAI_signMat W ε) D := by
  set A := cubAI_signMat W ε
  set F := cubAJ_reqEdges D
  by_cases hD : cubAJ_IsMatching F
  · have hM : cubAJ_IsMatching (univ.image (cubAJ_lexEnum F)) := by
      rw [cubAJ_image_lexEnum]
      exact hD
    have hI := cubAJ_endpts_injective (cubAJ_lexEnum_injective F) hM
    have key := cubAI_constrained_pfaffian_of_isUnit A (cubAI_signMat_isAlt W ε) hPf F.card
      (fun i ↦ (cubAJ_lexEnum F i).inf) (fun i ↦ (cubAJ_lexEnum F i).sup) hI
    rw [cubAI_graph_signMat] at key
    have hfilt : (cubAI_perfectMatchings (cubAI_graph W)).filter
        (fun M ↦ ∀ i, s((cubAJ_lexEnum F i).inf, (cubAJ_lexEnum F i).sup) ∈ M) =
        (cubAI_perfectMatchings (cubAI_graph W)).filter (fun M ↦ F ⊆ M) := by
      refine filter_congr fun M _ ↦ ?_
      simp only [cubAJ_mk_endpoints (cubAJ_lexEnum F)]
      constructor
      · intro h e he
        obtain ⟨i, rfl⟩ := cubAJ_exists_lexEnum_eq F he
        exact h i
      · intro h i
        exact h (cubAJ_lexEnum_mem F i)
    rw [hfilt] at key
    rw [cubAJ_J_of_isMatching A hD, cubAJ_Jlist_eq, ← key, ← mul_assoc,
      Ring.mul_inverse_cancel _ hPf, one_mul]
  · rw [cubAJ_J_of_not_isMatching A hD, mul_zero]
    refine sum_eq_zero fun M hM ↦ ?_
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    exact absurd (cubAJ_IsMatching_of_subset (mem_filter.mp hM1).1 hM2) hD

/-- **Marked identity over any commutative ring** (Prop. `mod:prop-marked-identity`): if
`Pf A` is a unit, `A = cubAI_signMat W ε`, then `Haf W / Pf A = ∑_{D ⊆ 𝓜} (-2)^{|D|} J_A(D)`. -/
theorem cubAJ_marked_identity_of_isUnit (W : Matrix V V R) (ε : V → V → ℤˣ)
    (hPf : IsUnit (cubAI_Pf (cubAI_signMat W ε))) :
    cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε)) =
      ∑ D ∈ (cubAJ_markSet W ε).powerset, (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D := by
  rw [cubAJ_haf_eq_sum_constrained, sum_mul]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [cubAJ_constrained_sum_eq W ε hPf D]
  calc (-2) ^ D.card * (cubAI_Pf (cubAI_signMat W ε) * cubAJ_J (cubAI_signMat W ε) D) *
        Ring.inverse (cubAI_Pf (cubAI_signMat W ε))
      = (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D *
          (cubAI_Pf (cubAI_signMat W ε) * Ring.inverse (cubAI_Pf (cubAI_signMat W ε))) := by
        ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ hPf, mul_one]

/-- `Pf A(0) = 1` makes `Pf A` a unit of `S⟦z⟧`. -/
theorem cubAJ_isUnit_Pf {S : Type*} [CommRing S] (A : Matrix V V (PowerSeries S))
    (h0 : PowerSeries.constantCoeff (cubAI_Pf A) = 1) : IsUnit (cubAI_Pf A) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)

/-- **Prop. `mod:prop-marked-identity`, (eq. `mod:eq-marked-identity`)**: for `W` over `ℤ⟦z⟧`
and `Pf A(0) = 1`, `Haf W / Pf A = ∑_{D ⊆ 𝓜} (-2)^{|D|} J_A(D)`. -/
theorem cubAJ_marked_identity (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) :
    cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε)) =
      ∑ D ∈ (cubAJ_markSet W ε).powerset, (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D :=
  cubAJ_marked_identity_of_isUnit W ε (cubAJ_isUnit_Pf _ h0)

/-! ### Reduction modulo `2^p` -/

/-- In `(ℤ/2^p)⟦z⟧`, `(-2)^n = 0` for `n ≥ p`. -/
theorem cubAJ_neg_two_pow_eq_zero {p n : ℕ} (h : p ≤ n) :
    ((-2 : PowerSeries (ZMod (2 ^ p)))) ^ n = 0 := by
  have h2 : (2 : PowerSeries (ZMod (2 ^ p))) ^ p = 0 := by
    have : (2 : PowerSeries (ZMod (2 ^ p))) ^ p = PowerSeries.C ((2 ^ p : ℕ) : ZMod (2 ^ p)) := by
      rw [map_natCast]
      push_cast
      rfl
    rw [this, ZMod.natCast_self, map_zero]
  rw [← Nat.add_sub_cancel' h, pow_add, neg_pow, h2]
  ring

/-- The reduction modulo `2^p` of `(-2)^n f`, `f ∈ ℤ⟦z⟧`, vanishes for `n ≥ p`. -/
theorem cubAJ_map_neg_two_pow_mul {p n : ℕ} (h : p ≤ n) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) ((-2) ^ n * f) = 0 := by
  rw [map_mul, map_pow, map_neg, map_ofNat, cubAJ_neg_two_pow_eq_zero h, zero_mul]

/-- **Prop. `mod:prop-marked-identity`, reduction modulo `2^p`**: in `(ℤ/2^p)⟦z⟧` the marked sum
may be restricted to `|D| < p`. -/
theorem cubAJ_marked_identity_mod (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε))) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ D ∈ (cubAJ_markSet W ε).powerset.filter (fun D ↦ D.card < p),
          (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D) := by
  rw [cubAJ_marked_identity W ε h0,
    ← sum_filter_add_sum_filter_not _ (fun D : Finset (Finset (Sym2 V)) ↦ D.card < p), map_add,
    map_sum (PowerSeries.map _) _ ((cubAJ_markSet W ε).powerset.filter fun D ↦ ¬ D.card < p)]
  rw [sum_eq_zero fun D hD ↦ cubAJ_map_neg_two_pow_mul (not_lt.mp (mem_filter.mp hD).2) _,
    add_zero]

omit [Fintype V] in
/-- **Size bounds** (Prop. `mod:prop-marked-identity`, last assertion): a set `D ⊆ 𝓜` with
`|D| < p` requires at most `2(p-1)` edges, and the Pfaffian in `J_A(D)` (of order `2 |E(D)|`,
the length of the endpoint list) has order at most `4(p-1)`. -/
theorem cubAJ_marked_bounds {E : Finset (Sym2 V)} {ε : V → V → ℤˣ} {p : ℕ}
    {D : Finset (Finset (Sym2 V))} (hD : D ⊆ cubAJ_marks E ε) (hp : D.card < p) :
    (cubAJ_reqEdges D).card ≤ 2 * (p - 1) ∧ 2 * (cubAJ_reqEdges D).card ≤ 4 * (p - 1) := by
  have := cubAJ_card_reqEdges_le hD
  omega

end Ising3D
