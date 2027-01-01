import Ising.PaperII.Automata.Cofactors.Det

/-!
# Stage AI: the paper's statements on Pfaffians (tex l.1925-2097)

Statements of Section `mod:sec-matchings` of `manuscript/cubic_ising_ams.tex` in the paper's
form, derived from the calculus of the files `CubAIComb`, `CubAIGrass`, `CubAIDet`.

* Definition `mod:def-matchings` (l.1933-1957): `cubAI_two_mul_cr` (the crossing number counts
  unordered crossing pairs), `cubAI_Pf_eq_sum_graph` and `cubAI_Haf_eq_evenDetHaf` (sums over the
  perfect matchings of the underlying graph versus all perfect matchings), `cubAI_signMat_isAlt`,
  `cubAI_graph_signMat`, `cubAI_Pf_isEmpty`, `cubAI_Pf_restrict`; the endpoint list
  `I = (u_1, v_1, …, u_r, v_r)`: `cubAI_pairList_even`, `cubAI_pairList_odd`,
  `cubAI_pairList_injective_iff`;
* the remark l.1959-1966 (crossing sign = usual Pfaffian sign): `cubAI_Pf_unique` (the
  first-row recursion characterises `cubAI_Pf`) and `cubAI_Pf_expand_row` (expansion along any
  row, with the textbook sign `(-1)^{i+j+1+[j<i]}` in 1-based positions);
* Lemma `mod:lem-pf-det` (l.1968-1972): `cubAI_constantCoeff_Pf`,
  `cubAI_isUnit_of_isUnit_constantCoeff`,
  `cubAI_isUnit_of_constantCoeff_eq_one`;
* Lemma `mod:lem-cofactor` (l.2013-2029): `cubAI_constrained_pfaffian_of_isUnit`,
  `cubAI_constrained_pfaffian`, `cubAI_constrained_indep`, `cubAI_inv_map_of_isUnit`;
* the logarithmic derivative of a Pfaffian (proof of Prop. `mod:prop-euler`, l.2193-2213):
  `cubAI_derivation_Pf`, `cubAI_derivative_Pf`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-! ### Definition `mod:def-matchings` -/

omit [Fintype V] in
/-- The crossing relation is symmetric. -/
theorem cubAI_cross_comm (e f : Sym2 V) : cubAI_cross e f ↔ cubAI_cross f e := by
  unfold cubAI_cross
  tauto

omit [Fintype V] in
/-- `cr(M)` is the number of unordered crossing pairs of `M`: the number of ordered pairs
`(e, f) ∈ M × M` with `e` and `f` crossing is `2 * cr(M)`. -/
theorem cubAI_two_mul_cr (M : Finset (Sym2 V)) :
    2 * cubAI_cr M = ((M ×ˢ M).filter fun p ↦ cubAI_cross p.1 p.2).card := by
  set P : Sym2 V × Sym2 V → Prop :=
    fun p ↦ p.1.inf < p.2.inf ∧ p.2.inf < p.1.sup ∧ p.1.sup < p.2.sup with hP
  have hsplit : ((M ×ˢ M).filter fun p ↦ cubAI_cross p.1 p.2) =
      ((M ×ˢ M).filter P) ∪ ((M ×ˢ M).filter fun p ↦ P p.swap) := by
    ext p
    simp only [mem_filter, mem_union]
    simp only [cubAI_cross, hP, Prod.fst_swap, Prod.snd_swap]
    tauto
  have hdisj : Disjoint ((M ×ˢ M).filter P) ((M ×ˢ M).filter fun p ↦ P p.swap) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    simp only [hP, Prod.fst_swap, Prod.snd_swap] at h1 h2
    exact lt_asymm h1.1 h2.1
  have hswap : ((M ×ˢ M).filter fun p ↦ P p.swap).card = ((M ×ˢ M).filter P).card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
  rfl

/-- A perfect matching of `V` all of whose pairs carry a nonzero entry consists of edges of the
underlying graph; a matching with a pair outside the graph has a vanishing weight. -/
theorem cubAI_sum_filter_graph (A : Matrix V V R) (P : Finset (Sym2 V) → Prop)
    [DecidablePred P] :
    ∑ M ∈ (evenDetMatchings V).filter P, (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
      ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph A)).filter P,
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup := by
  classical
  symm
  rw [cubAI_perfectMatchings, Finset.filter_filter]
  refine Finset.sum_subset (fun M hM ↦ ?_) (fun M hM hM2 ↦ ?_)
  · simp only [mem_filter] at hM ⊢
    exact ⟨hM.1, hM.2.2⟩
  · simp only [mem_filter, not_and] at hM hM2
    have hsub : ¬ M ⊆ cubAI_graph A := fun h ↦ hM2 hM.1 h hM.2
    rw [Finset.not_subset] at hsub
    obtain ⟨e, he, hne⟩ := hsub
    have hdiag : ¬ e.IsDiag := ((evenDetMatchings_mem_iff.mp hM.1).1) e he
    have h0 : A e.inf e.sup = 0 := by
      by_contra h
      apply hne
      unfold cubAI_graph
      simp only [mem_filter, mem_univ, true_and]
      convert And.intro hdiag h
    rw [Finset.prod_eq_zero he h0, mul_zero]

/-- The Pfaffian is the signed sum over the perfect matchings of the underlying graph of `A`
(paper, l.1950-1953: the matchings in the definition are those of the graph). -/
theorem cubAI_Pf_eq_sum_graph (A : Matrix V V R) :
    cubAI_Pf A = ∑ M ∈ cubAI_perfectMatchings (cubAI_graph A),
      (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup := by
  have h := cubAI_sum_filter_graph A (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  exact h

/-- The paper's hafnian (a sum over the perfect matchings of the underlying graph) is the
library's hafnian `evenDetHaf` of the weight `{u, v} ↦ w_{uv}` (a sum over all perfect
matchings). -/
theorem cubAI_Haf_eq_evenDetHaf (W : Matrix V V R) :
    cubAI_Haf W = evenDetHaf (fun e ↦ W e.inf e.sup) := by
  classical
  unfold cubAI_Haf evenDetHaf cubAI_perfectMatchings
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun M hM hM2 ↦ ?_)
  simp only [mem_filter, not_and] at hM2
  have hsub : ¬ M ⊆ cubAI_graph W := hM2 hM
  rw [Finset.not_subset] at hsub
  obtain ⟨e, he, hne⟩ := hsub
  have hdiag : ¬ e.IsDiag := ((evenDetMatchings_mem_iff.mp hM).1) e he
  have h0 : W e.inf e.sup = 0 := by
    by_contra h
    apply hne
    unfold cubAI_graph
    simp only [mem_filter, mem_univ, true_and]
    convert And.intro hdiag h
  exact Finset.prod_eq_zero he h0

omit [Fintype V] in
/-- The signed matrix `A = cubAI_signMat W ε` is skew-symmetric with zero diagonal. -/
theorem cubAI_signMat_isAlt (W : Matrix V V R) (ε : V → V → ℤˣ) :
    cubAI_IsAlt (cubAI_signMat W ε) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [cubAI_signMat, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, ↓reduceIte, not_lt_of_gt h]
    · simp
    · simp only [h, ↓reduceIte, not_lt_of_gt h, neg_neg]
  · simp [cubAI_signMat]

omit [Fintype V] in
/-- Above the diagonal the signed matrix is `A u v = ε u v * W u v`. -/
theorem cubAI_signMat_of_lt (W : Matrix V V R) (ε : V → V → ℤˣ) {u v : V} (h : u < v) :
    cubAI_signMat W ε u v = ((ε u v : ℤ) : R) * W u v := by
  simp [cubAI_signMat, h]

/-- The signed matrix has the same underlying graph as `W` (signs are units). -/
theorem cubAI_graph_signMat (W : Matrix V V R) (ε : V → V → ℤˣ) :
    cubAI_graph (cubAI_signMat W ε) = cubAI_graph W := by
  classical
  unfold cubAI_graph
  ext e
  simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
  intro hd
  have hlt : e.inf < e.sup := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      simp only [Sym2.inf_mk, Sym2.sup_mk]
      rcases lt_or_gt_of_ne hd with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
  rw [cubAI_signMat_of_lt W ε hlt]
  have hu : IsUnit (((ε e.inf e.sup : ℤ) : R)) := (Units.isUnit (ε e.inf e.sup)).map
    (Int.castRingHom R)
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero])
  · intro h h0
    exact h ((hu.mul_right_eq_zero).mp h0)

/-- The Pfaffian of the empty matrix is `1` (paper, l.1955-1956). -/
theorem cubAI_Pf_isEmpty [IsEmpty V] (A : Matrix V V R) : cubAI_Pf A = 1 := by
  have hu : (univ : Finset V) = ∅ := Finset.univ_eq_empty
  rw [cubAI_Pf_eq_pfOn, hu, cubAI_pfOn_empty]

/-- The Pfaffian of the restriction of `A` to an ordered subset `S ⊆ V` (the submatrix indexed
by `S` with the induced order) is `cubAI_pfOn A S` (paper, l.1955: the definitions apply to
matrices on any ordered subset of `V`). -/
theorem cubAI_Pf_restrict (A : Matrix V V R) (S : Finset V) :
    cubAI_Pf (A.submatrix (Subtype.val : S → V) Subtype.val) = cubAI_pfOn A S := by
  rw [cubAI_Pf_submatrix_strictMono A _ (Subtype.strictMono_coe _)]
  congr 1
  rw [Finset.univ_eq_attach, Finset.attach_image_val]

omit [Fintype V] [LinearOrder V] in
/-- The entry of `cubAI_pairList` at position `2 i` is `u i`. -/
theorem cubAI_pairList_even (r : ℕ) (u v : Fin r → V) (i : Fin r) :
    cubAI_pairList r u v ⟨2 * i, by omega⟩ = u i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    rw [cubAI_pairList_succ]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h : (⟨2 * (i.succ : ℕ), by omega⟩ : Fin (2 * (r + 1))) =
          (Fin.succ (Fin.succ ⟨2 * i, by omega⟩) : Fin (2 * r + 1 + 1)) := by
        ext; simp; ring
      rw [h, Fin.cons_succ, Fin.cons_succ, ih]
      rfl

omit [Fintype V] [LinearOrder V] in
/-- The entry of `cubAI_pairList` at position `2 i + 1` is `v i`. -/
theorem cubAI_pairList_odd (r : ℕ) (u v : Fin r → V) (i : Fin r) :
    cubAI_pairList r u v ⟨2 * i + 1, by omega⟩ = v i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    rw [cubAI_pairList_succ]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h : (⟨2 * (i.succ : ℕ) + 1, by omega⟩ : Fin (2 * (r + 1))) =
          (Fin.succ (Fin.succ ⟨2 * i + 1, by omega⟩) : Fin (2 * r + 1 + 1)) := by
        ext; simp; ring
      rw [h, Fin.cons_succ, Fin.cons_succ, ih]
      rfl

omit [Fintype V] [LinearOrder V] in
/-- The endpoint list `(u 0, v 0, …)` has no repetition iff the `2 r` endpoints are distinct:
`u` and `v` are injective and no `u i` equals a `v j`. -/
theorem cubAI_pairList_injective_iff (r : ℕ) (u v : Fin r → V) :
    Function.Injective (cubAI_pairList r u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ ∀ i j, u i ≠ v j := by
  have hk : ∀ k : Fin (2 * r), (∃ i : Fin r, k = ⟨2 * i, by omega⟩) ∨
      ∃ i : Fin r, k = ⟨2 * i + 1, by omega⟩ := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨⟨m, by omega⟩, Fin.ext (by simp; omega)⟩
    · exact Or.inr ⟨⟨m, by omega⟩, Fin.ext (by simp; omega)⟩
  constructor
  · intro hI
    refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩
    · rw [← cubAI_pairList_even r u v i, ← cubAI_pairList_even r u v j] at h
      have := congrArg Fin.val (hI h)
      simp only at this
      exact Fin.ext (by omega)
    · rw [← cubAI_pairList_odd r u v i, ← cubAI_pairList_odd r u v j] at h
      have := congrArg Fin.val (hI h)
      simp only at this
      exact Fin.ext (by omega)
    · rw [← cubAI_pairList_even r u v i, ← cubAI_pairList_odd r u v j] at h
      have := congrArg Fin.val (hI h)
      simp only at this
      omega
  · rintro ⟨hu, hv, huv⟩ k l h
    rcases hk k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hk l with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [cubAI_pairList_even, cubAI_pairList_even] at h
      rw [hu h]
    · rw [cubAI_pairList_even, cubAI_pairList_odd] at h
      exact absurd h (huv i j)
    · rw [cubAI_pairList_odd, cubAI_pairList_even] at h
      exact absurd h.symm (huv j i)
    · rw [cubAI_pairList_odd, cubAI_pairList_odd] at h
      rw [hv h]

/-! ### Crossing sign versus the usual Pfaffian sign (tex l.1959-1966) -/

/-- The Pfaffian of a `0 × 0` matrix is `1`. -/
theorem cubAI_Pf_fin_zero (B : Matrix (Fin 0) (Fin 0) R) : cubAI_Pf B = 1 :=
  cubAI_Pf_isEmpty B

/-- The Pfaffian of a `1 × 1` matrix is `0`. -/
theorem cubAI_Pf_fin_one (B : Matrix (Fin 1) (Fin 1) R) : cubAI_Pf B = 0 := by
  rw [cubAI_Pf_eq_pfOn]
  exact cubAI_pfOn_odd B (by simp)

/-- The Pfaffian of a `2 × 2` matrix is its entry `B 0 1`. -/
theorem cubAI_Pf_fin_two (B : Matrix (Fin 2) (Fin 2) R) : cubAI_Pf B = B 0 1 := by
  rw [cubAI_Pf_succ_succ]
  simp [cubAI_Pf_fin_zero]

/-- **The crossing Pfaffian is the usual Pfaffian.** Any family of functions
`f k : Matrix (Fin k) (Fin k) R → R` with `f 0 = 1`, `f 1 = 0` and the first-row recursion
`f (k+2) B = ∑_j (-1)^j B_{0,j+1} f k (B_{\hat 0 \widehat{j+1}})` (the standard recursive
definition of the Pfaffian) agrees with `cubAI_Pf`. -/
theorem cubAI_Pf_unique (f : ∀ k : ℕ, Matrix (Fin k) (Fin k) R → R)
    (h0 : ∀ B, f 0 B = 1) (h1 : ∀ B, f 1 B = 0)
    (hrec : ∀ (k : ℕ) (B : Matrix (Fin (k + 2)) (Fin (k + 2)) R),
      f (k + 2) B = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * B 0 j.succ *
        f k (B.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))) :
    ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), f k B = cubAI_Pf B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B
    match k, ih, B with
    | 0, _, B => rw [h0, cubAI_Pf_fin_zero]
    | 1, _, B => rw [h1, cubAI_Pf_fin_one]
    | k + 2, ih, B =>
      rw [hrec, cubAI_Pf_succ_succ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih k (by omega)]

/-- **Expansion along an arbitrary row** (the usual Pfaffian expansion): for a skew-symmetric
`A` with zero diagonal and any `a ∈ V`,
`Pf A = ∑_{j ≠ a} (-1)^{pos a + pos j + [a < j]} A a j Pf(A_{\hat a \hat j})`, where
`pos x = #{y : y < x}` is the 0-based position. In 1-based positions `i, j` the sign is the
textbook `(-1)^{i+j+1+[j<i]}`. -/
theorem cubAI_Pf_expand_row (A : Matrix V V R) (hA : cubAI_IsAlt A) (a : V) :
    cubAI_Pf A = ∑ j ∈ univ.erase a,
      (-1) ^ (cubAI_pos univ a + cubAI_pos univ j + if a < j then 1 else 0) * A a j *
        cubAI_pfOn A ((univ.erase a).erase j) := by
  have ha : a ∉ univ.erase a := Finset.notMem_erase a univ
  have h := cubAI_pfOn_insert_pos A hA ha
  rw [Finset.insert_erase (mem_univ a)] at h
  have hpa : cubAI_pos (univ.erase a) a = cubAI_pos univ a := by
    unfold cubAI_pos
    congr 1
    ext y
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨ne_of_lt h, h⟩
  have hpj : ∀ j ∈ univ.erase a,
      cubAI_pos univ j = cubAI_pos (univ.erase a) j + if a < j then 1 else 0 := by
    intro j _
    unfold cubAI_pos
    have : (univ.filter fun s ↦ s < j) =
        if a < j then insert a ((univ.erase a).filter fun s ↦ s < j)
        else (univ.erase a).filter fun s ↦ s < j := by
      ext y
      by_cases hy : y = a
      · subst hy
        by_cases hlt : y < j <;> simp [hlt]
      · by_cases hlt : a < j <;> simp [hlt, hy]
    rw [this]
    by_cases hlt : a < j
    · simp only [hlt, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
    · simp only [hlt, ↓reduceIte, add_zero]
  rw [hpa] at h
  rw [cubAI_Pf_eq_pfOn]
  have hsq : ((-1 : R) ^ cubAI_pos univ a) * (-1) ^ cubAI_pos univ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc cubAI_pfOn A univ
      = (-1) ^ cubAI_pos univ a * ((-1) ^ cubAI_pos univ a * cubAI_pfOn A univ) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hpj j hj]
        have e2 : ((-1 : R) ^ ((if a < j then 1 else 0) + (if a < j then 1 else 0))) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (-1 : R) ^ cubAI_pos univ a *
              (A a j * ((-1) ^ cubAI_pos (univ.erase a) j *
                cubAI_pfOn A ((univ.erase a).erase j)))
            = (-1) ^ (cubAI_pos univ a + (cubAI_pos (univ.erase a) j +
                (if a < j then 1 else 0)) + (if a < j then 1 else 0)) * A a j *
                cubAI_pfOn A ((univ.erase a).erase j) := by
              rw [add_assoc (cubAI_pos univ a), add_assoc (cubAI_pos (univ.erase a) j),
                pow_add, pow_add, e2, mul_one]
              ring
          _ = _ := rfl

/-! ### Lemma `mod:lem-pf-det` -/

/-- `Pf A(0)`: the constant term of the Pfaffian of a matrix over `S⟦z⟧` is the Pfaffian of the
matrix of constant terms. -/
theorem cubAI_constantCoeff_Pf {S : Type*} [CommRing S] (A : Matrix V V (PowerSeries S)) :
    PowerSeries.constantCoeff (cubAI_Pf A) = cubAI_Pf (A.map PowerSeries.constantCoeff) :=
  cubAI_Pf_map PowerSeries.constantCoeff A

/-- **Invertibility over formal power series** (Lemma `mod:lem-pf-det`, second part, for any
coefficient ring): a skew-symmetric matrix `A` with zero diagonal over `S⟦z⟧` whose Pfaffian has
an invertible constant term is invertible, since `det A = (Pf A)²` has an invertible constant
term. -/
theorem cubAI_isUnit_of_isUnit_constantCoeff {S : Type*} [CommRing S]
    (A : Matrix V V (PowerSeries S)) (hA : cubAI_IsAlt A)
    (h0 : IsUnit (PowerSeries.constantCoeff (cubAI_Pf A))) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, cubAI_det_eq_Pf_sq A hA]
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr h0).pow 2

/-- **Lemma `mod:lem-pf-det`, second part** (tex l.1970-1971, 2007-2010): if `A` is
skew-symmetric with zero diagonal over `ℤ⟦z⟧` and `Pf A(0) = 1`, then `A` is invertible over
`ℤ⟦z⟧`; its inverse is `A⁻¹ = adj(A) / det A` (Mathlib's `A⁻¹`). -/
theorem cubAI_isUnit_of_constantCoeff_eq_one (A : Matrix V V (PowerSeries ℤ))
    (hA : cubAI_IsAlt A) (h0 : PowerSeries.constantCoeff (cubAI_Pf A) = 1) :
    IsUnit A ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hu : IsUnit A := cubAI_isUnit_of_isUnit_constantCoeff A hA (by rw [h0]; exact isUnit_one)
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  exact ⟨hu, Matrix.mul_nonsing_inv A hd, Matrix.nonsing_inv_mul A hd⟩

/-- Inversion commutes with a ring homomorphism when the determinant is a unit; e.g. the inverse
of an integral matrix with unit determinant, computed over `ℚ⟦z⟧`, is integral. -/
theorem cubAI_inv_map_of_isUnit {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix V V R)
    (hA : IsUnit A.det) : (A.map f)⁻¹ = (A⁻¹).map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA, Matrix.map_one _ (map_zero f) (map_one f)]

/-! ### Lemma `mod:lem-cofactor` -/

/-- **Constrained Pfaffian identity, any commutative ring.** Let `A` be skew-symmetric with zero
diagonal and `Pf A` a unit, and let `(u i, v i)` be oriented edges whose endpoint list
`I = (u 0, v 0, …, u (r-1), v (r-1))` has no repetition. Then
`(Pf A)⁻¹ ∑_{M ⊇ {e_i}} (-1)^{cr M} ∏_{{u<v} ∈ M} A u v = (-1)^r (∏ A_{u_i v_i}) Pf(G_I)`,
`G = A⁻¹`, the sum running over the perfect matchings of the underlying graph. -/
theorem cubAI_constrained_pfaffian_of_isUnit (A : Matrix V V R) (hA : cubAI_IsAlt A)
    (hPf : IsUnit (cubAI_Pf A)) (r : ℕ) (u v : Fin r → V)
    (hI : Function.Injective (cubAI_pairList r u v)) :
    Ring.inverse (cubAI_Pf A) *
        ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph A)).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
      (-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) := by
  have hdet : IsUnit A.det := by rw [cubAI_det_eq_Pf_sq A hA]; exact hPf.pow 2
  rw [← cubAI_sum_filter_graph, cubAI_constrained_eq A hA r u v hI,
    cubAI_thetaList_jacobi A A⁻¹ hA (Matrix.nonsing_inv_mul A hdet)]
  have hinv : Ring.inverse (cubAI_Pf A) * cubAI_Pf A = 1 := Ring.inverse_mul_cancel _ hPf
  calc Ring.inverse (cubAI_Pf A) * ((∏ i, A (u i) (v i)) * (cubAI_Pf A * (-1) ^ r *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v))))
      = (Ring.inverse (cubAI_Pf A) * cubAI_Pf A) * ((-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v))) := by ring
    _ = _ := by rw [hinv, one_mul]

/-- **Lemma `mod:lem-cofactor`** (constrained Pfaffian identity, tex l.2013-2026). Let `A` be
skew-symmetric with zero diagonal over `ℤ⟦z⟧` with `Pf A(0) = 1`, `G = A⁻¹`, and let
`e_i = {u_i, v_i}` be distinct edges forming a matching, with arbitrary orientations; `I` is the
list `(u_1, v_1, …, u_r, v_r)` (here indexed from `0`). Then
`(1 / Pf A) ∑_{M ⊇ {e_1, …, e_r}} (-1)^{cr M} ∏_{{u<v} ∈ M} A_{uv}`
`= (-1)^r (∏ A_{u_i v_i}) Pf(G_I)`,
the sum running over the perfect matchings of the underlying graph. -/
theorem cubAI_constrained_pfaffian (A : Matrix V V (PowerSeries ℤ)) (hA : cubAI_IsAlt A)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf A) = 1) (r : ℕ) (u v : Fin r → V)
    (hI : Function.Injective (cubAI_pairList r u v)) :
    Ring.inverse (cubAI_Pf A) *
        ∑ M ∈ (cubAI_perfectMatchings (cubAI_graph A)).filter (fun M ↦ ∀ i, s(u i, v i) ∈ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
      (-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) :=
  cubAI_constrained_pfaffian_of_isUnit A hA
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)) r u v hI

/-- **Independence of orientations and of the order of the edge blocks** (tex l.2027-2028,
2091-2094): two oriented, ordered descriptions of the same set of edges give the same value of
`(-1)^r (∏ A_{u_i v_i}) Pf(G_I)`. -/
theorem cubAI_constrained_indep (A : Matrix V V R) (hA : cubAI_IsAlt A)
    (hPf : IsUnit (cubAI_Pf A)) {r r' : ℕ} (u v : Fin r → V) (u' v' : Fin r' → V)
    (hI : Function.Injective (cubAI_pairList r u v))
    (hI' : Function.Injective (cubAI_pairList r' u' v'))
    (hE : univ.image (fun i ↦ s(u i, v i)) = univ.image (fun i ↦ s(u' i, v' i))) :
    (-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) =
      (-1) ^ r' * (∏ i, A (u' i) (v' i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r' u' v') (cubAI_pairList r' u' v')) := by
  rw [← cubAI_constrained_pfaffian_of_isUnit A hA hPf r u v hI,
    ← cubAI_constrained_pfaffian_of_isUnit A hA hPf r' u' v' hI']
  congr 2
  refine Finset.filter_congr fun M _ ↦ ?_
  have key : ∀ {k : ℕ} (a b : Fin k → V),
      (∀ i, s(a i, b i) ∈ M) ↔ univ.image (fun i ↦ s(a i, b i)) ⊆ M := by
    intro k a b
    simp only [Finset.image_subset_iff, mem_univ, true_imp_iff]
  rw [key, key, hE]

/-- **Integrality** (tex l.2027, 2095-2096): for `A` over `ℤ⟦z⟧` with `Pf A(0) = 1`, the
right-hand side of the constrained Pfaffian identity computed over `ℚ⟦z⟧` (with the rational
inverse of `A`) is the image of the integral series `(-1)^r (∏ A_{u_i v_i}) Pf((A⁻¹)_I)`. -/
theorem cubAI_constrained_integral (A : Matrix V V (PowerSeries ℤ)) (hA : cubAI_IsAlt A)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf A) = 1) (r : ℕ) (u v : Fin r → V) :
    PowerSeries.map (Int.castRingHom ℚ) ((-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v))) =
      (-1) ^ r * (∏ i, (A.map (PowerSeries.map (Int.castRingHom ℚ))) (u i) (v i)) *
        cubAI_Pf ((A.map (PowerSeries.map (Int.castRingHom ℚ)))⁻¹.submatrix
          (cubAI_pairList r u v) (cubAI_pairList r u v)) := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (cubAI_isUnit_of_constantCoeff_eq_one A hA h0).1
  rw [cubAI_inv_map_of_isUnit _ A hd, map_mul, map_mul, map_pow, map_neg, map_one, map_prod,
    cubAI_Pf_map]
  rfl

/-! ### Logarithmic derivative of a Pfaffian (proof of Prop. `mod:prop-euler`) -/

omit [Fintype V] in
/-- Every unordered pair is `s(e.inf, e.sup)`. -/
theorem cubAI_mk_inf_sup (e : Sym2 V) : s(e.inf, e.sup) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases le_total a b with h | h
    · simp only [Sym2.inf_mk, Sym2.sup_mk, min_eq_left h, max_eq_right h]
    · simp only [Sym2.inf_mk, Sym2.sup_mk, min_eq_right h, max_eq_left h]
      exact Sym2.eq_swap

omit [Fintype V] in
/-- A non-diagonal pair has `e.inf < e.sup`. -/
theorem cubAI_inf_lt_sup {e : Sym2 V} (he : ¬ e.IsDiag) : e.inf < e.sup := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ he (Sym2.mk_isDiag_iff.mpr h)
    simp only [Sym2.inf_mk, Sym2.sup_mk]
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h

/-- A derivation of a finite product: `D (∏_{e ∈ s} f e) = ∑_{e ∈ s} D (f e) ∏_{e' ∈ s \ e} f e'`.
-/
theorem cubAI_derivation_prod {K : Type*} [CommRing K] [Algebra K R] {ι : Type*}
    [DecidableEq ι] (D : Derivation K R R) (s : Finset ι) (f : ι → R) :
    D (∏ e ∈ s, f e) = ∑ e ∈ s, D (f e) * ∏ e' ∈ s.erase e, f e' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ a := fun h ↦ ha (h ▸ he)
      rw [Finset.erase_insert_of_ne hne.symm,
        Finset.prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
      ring

/-- **Derivative of a Pfaffian.** For any derivation `D` of `R`, a skew-symmetric matrix `A`
with zero diagonal and a left inverse `G` of `A`,
`D (Pf A) = -Pf A · ∑_{u<v} D(A_{uv}) G_{uv}` (paper, l.2205-2208; no division by two). -/
theorem cubAI_derivation_Pf {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R)
    (A G : Matrix V V R) (hA : cubAI_IsAlt A)
    (hGA : G * A = 1) :
    D (cubAI_Pf A) =
      -(cubAI_Pf A * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), D (A u v) * G u v) := by
  classical
  have hsign : ∀ (k : ℕ) (x : R), D ((-1) ^ k * x) = (-1) ^ k * D x := by
    intro k x
    rw [Derivation.leibniz, Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero]
    simp
  -- the inner constrained sums
  have hone : ∀ e : Sym2 V,
      ∑ M ∈ (evenDetMatchings V).filter (fun M ↦ e ∈ M),
        (-1) ^ cubAI_cr M * ∏ e' ∈ M.erase e, A e'.inf e'.sup =
      if e.IsDiag then 0 else -(cubAI_Pf A * G e.inf e.sup) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hd : s(a, b).IsDiag
      · simp only [hd, ↓reduceIte]
        refine Finset.sum_eq_zero fun M hM ↦ ?_
        rw [mem_filter] at hM
        exact absurd hd ((evenDetMatchings_mem_iff.mp hM.1).1 _ hM.2)
      · simp only [hd, ↓reduceIte]
        have hab : a ≠ b := fun h ↦ hd (Sym2.mk_isDiag_iff.mpr h)
        have key : ∀ x y : V, x < y → ∑ M ∈ (evenDetMatchings V).filter (fun M ↦ s(x, y) ∈ M),
            (-1) ^ cubAI_cr M * ∏ e' ∈ M.erase s(x, y), A e'.inf e'.sup =
            -(cubAI_Pf A * G x y) := by
          intro x y hxy
          rw [cubAI_constrained_one A hxy]
          have hj := cubAI_thetaList_jacobi A G hA hGA 1 ![x, y]
          rw [hj, cubAI_Pf_fin_two]
          simp
        rcases lt_or_gt_of_ne hab with h | h
        · rw [key a b h, Sym2.inf_mk, Sym2.sup_mk, min_eq_left h.le, max_eq_right h.le]
        · rw [Sym2.eq_swap, key b a h, Sym2.inf_mk, Sym2.sup_mk, min_eq_left h.le,
            max_eq_right h.le]
  have hsum : D (cubAI_Pf A) =
      ∑ e : Sym2 V, D (A e.inf e.sup) *
        (if e.IsDiag then 0 else -(cubAI_Pf A * G e.inf e.sup)) := by
    have hdef : cubAI_Pf A = ∑ M ∈ evenDetMatchings V,
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup := rfl
    conv_lhs => rw [hdef, map_sum]
    calc ∑ M ∈ evenDetMatchings V, D ((-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup)
        = ∑ M ∈ evenDetMatchings V, ∑ e ∈ M,
            D (A e.inf e.sup) * ((-1) ^ cubAI_cr M * ∏ e' ∈ M.erase e, A e'.inf e'.sup) := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [hsign, cubAI_derivation_prod, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = ∑ e : Sym2 V, ∑ M ∈ (evenDetMatchings V).filter (fun M ↦ e ∈ M),
            D (A e.inf e.sup) * ((-1) ^ cubAI_cr M * ∏ e' ∈ M.erase e, A e'.inf e'.sup) := by
          refine Finset.sum_comm' fun M e ↦ ?_
          simp only [mem_filter, mem_univ, and_true]
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.mul_sum, hone e]
  rw [hsum]
  have hL : ∑ e : Sym2 V, D (A e.inf e.sup) *
        (if e.IsDiag then 0 else -(cubAI_Pf A * G e.inf e.sup)) =
      ∑ e ∈ univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        -(cubAI_Pf A * (D (A e.inf e.sup) * G e.inf e.sup)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  have hR : -(cubAI_Pf A * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), D (A u v) * G u v) =
      ∑ p ∈ univ.sigma (fun u : V ↦ univ.filter (fun v ↦ u < v)),
        -(cubAI_Pf A * (D (A p.1 p.2) * G p.1 p.2)) := by
    rw [Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hL, hR]
  refine Finset.sum_bij' (fun e _ ↦ ⟨e.inf, e.sup⟩) (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    exact cubAI_inf_lt_sup he
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
    exact ne_of_lt hp
  · intro e _
    exact cubAI_mk_inf_sup e
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [Sym2.inf_mk, Sym2.sup_mk, min_eq_left hp.le, max_eq_right hp.le]
  · intro e _
    rfl

/-- **Logarithmic derivative over formal power series** (paper, l.2205-2208): for a
skew-symmetric `A` with zero diagonal over `S⟦z⟧` and a left inverse `G` of `A`,
`(Pf A)' = -Pf A · ∑_{u<v} (A_{uv})' G_{uv}`; for `A = A₀ + z A₁` with constant `A₀, A₁` the
derivatives `(A_{uv})'` are the entries of `A₁`. -/
theorem cubAI_derivative_Pf {S : Type*} [CommRing S] (A G : Matrix V V (PowerSeries S))
    (hA : cubAI_IsAlt A) (hGA : G * A = 1) :
    PowerSeries.derivative (cubAI_Pf A) =
      -(cubAI_Pf A * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v),
        PowerSeries.derivative (A u v) * G u v) :=
  cubAI_derivation_Pf PowerSeries.derivative A G hA hGA

end Ising3D
