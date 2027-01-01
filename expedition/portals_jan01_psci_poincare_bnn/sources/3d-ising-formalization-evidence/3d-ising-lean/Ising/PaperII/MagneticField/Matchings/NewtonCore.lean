import Ising.PaperII.MagneticField.Matchings.NewtonDefs

/-!
# Stage ExAL (2-adic correction): the corrected matching sum over a commutative ring

The combinatorial part of the subsection "Finite-precision correction of the magnetic
multiplicity" of `cubic_ising_onsager.tex` (tex l.4053, l.4060), over an arbitrary commutative
ring `R` with weights `v, q : R` and an arbitrary sequence `a : ℕ → R` in the place of the
Newton coefficients. Let `A = A_L(v, q)` (`exAL_AL R L v q`), `W = W_L(v, q)`, and for a perfect
matching `M` of the decorated torus let `k_M` be its number of field edges.

* `exAL_newtonSum a k = ∑_{j ≤ k} binom(k, j) a_j`: the value of Newton's formula.
* `exAL_J_empty`, `exAL_J_eq_of_enum`: `J_A(∅) = 1`, and `J_A(F)` may be computed with any
  orientation and order of the edges of a matching `F`.
* `exAL_nc_sum_pm`: signed sums over all perfect matchings of the vertex set are sums over the
  perfect matchings of the decorated graph.
* `exAL_nc_constrained`: if `Pf A` is a unit, the signed sum over the perfect matchings
  containing a set `F` of edges is `Pf A · J_A(F)` (Lemma `mod:lem-cofactor`).
* `exAL_nc_exchange`: a matching `M` with `k_M` field edges has `binom(k_M, j)` selections of
  `j` field edges, and its sign is the alternating count of the present marks; hence
  `∑_M c(M) (∑_j binom(k_M, j) a_j) w(M)` is the sum over the corrections `(U, D)` of
  `a_{|U|} (-2)^{|D|}` times the signed sum of `c` over the matchings containing `U ∪ E(D)`.
* `exAL_nc_distinguished`: weighting by the number of edges of `M` in a set `S₀` amounts to
  adding one distinguished edge of `S₀` to the requirements.
* `exAL_nc_corrected`, `exAL_nc_corrected_phys`, `exAL_nc_corrected_field`: if
  `d_k ∑_j binom(k, j) a_j = 1` for all `k` and `Pf A` is a unit, then
  `P_L(v, q) = Pf A · ∑_{U, D} a_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`, and the same with one
  distinguished physical (field) edge for `∑_A |A| v^{|A|} q^{|∂A|/2}`
  (`∑_A (|∂A|/2) v^{|A|} q^{|∂A|/2}`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The value `∑_{j=0}^{k} binom(k, j) a_j` of Newton's formula for a sequence `a` of
coefficients (tex l.4035-4038). -/
def exAL_newtonSum {R : Type*} [CommRing R] (a : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ range (k + 1), (k.choose j : R) * a j

/-! ### The terms `J_A(F)` -/

/-- `J_A(∅) = 1`. -/
theorem exAL_J_empty {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) : exAL_J A (∅ : Finset (Sym2 V)) = 1 := by
  have h : cubAJ_reqEdges (∅ : Finset (Finset (Sym2 V))) = ∅ := by
    unfold cubAJ_reqEdges
    simp
  rw [← h, exAL_J_reqEdges, cubAJ_J_empty]

/-- `J_A(F) = 0` if `F` is not a matching. -/
theorem exAL_J_of_not_isMatching {V : Type*} [Fintype V] [LinearOrder V] {R : Type*}
    [CommRing R] (A : Matrix V V R) {F : Finset (Sym2 V)} (hF : ¬ cubAJ_IsMatching F) :
    exAL_J A F = 0 := by
  unfold exAL_J
  simp only [hF, ↓reduceIte]

/-- If `F` is a matching, `J_A(F)` is the constrained Pfaffian term of the lexicographic
listing of `F`. -/
theorem exAL_J_of_isMatching {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) {F : Finset (Sym2 V)} (hF : cubAJ_IsMatching F) :
    exAL_J A F = cubAJ_Jlist A F.card (cubAJ_lexEnum F) := by
  unfold exAL_J
  simp only [hF, ↓reduceIte]

/-- **`J_A(F)` is unambiguous** (Lemma `mod:lem-cofactor`, independence of orientations and of
the order of the blocks). Let `A` be skew-symmetric with zero diagonal and `Pf A` a unit. If `F`
is a matching, then for every orientation and order of its edges, given by `r` oriented edges
`(u_i, v_i)` with endpoint list `I` without repetition and `{ {u_i, v_i} } = F`,
`J_A(F) = (-1)^r (∏_i A_{u_i v_i}) Pf(G_I)`, `G = A⁻¹`. -/
theorem exAL_J_eq_of_enum {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (hA : cubAI_IsAlt A) (hPf : IsUnit (cubAI_Pf A)) {F : Finset (Sym2 V)}
    (hF : cubAJ_IsMatching F) (r : ℕ) (u v : Fin r → V)
    (hI : Function.Injective (cubAI_pairList r u v))
    (hE : univ.image (fun i ↦ s(u i, v i)) = F) :
    exAL_J A F =
      (-1) ^ r * (∏ i, A (u i) (v i)) *
        cubAI_Pf (A⁻¹.submatrix (cubAI_pairList r u v) (cubAI_pairList r u v)) := by
  rw [exAL_J_of_isMatching A hF, cubAJ_Jlist_eq]
  have hM : cubAJ_IsMatching (univ.image (cubAJ_lexEnum F)) := by
    rw [cubAJ_image_lexEnum]
    exact hF
  exact cubAI_constrained_indep A hA hPf _ _ u v
    (cubAJ_endpts_injective (cubAJ_lexEnum_injective F) hM) hI
    (by rw [cubAJ_image_mk_lexEnum, hE])

variable {L : ℕ} [NeZero L]

/-! ### Signed sums over the perfect matchings of the decorated graph -/

/-- The entry of `A_L(v, q)` at a pair that is not an edge of the decorated graph vanishes. -/
theorem exAL_nc_AL_notMem (R : Type*) [CommRing R] (v q : R) {e : Sym2 (exAL_Vtx L)}
    (he : e ∉ exAL_edges L) : exAL_AL R L v q e.inf e.sup = 0 := by
  by_cases hd : e.IsDiag
  · have h : e.inf = e.sup := by
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd
        rw [hd, Sym2.inf_mk, Sym2.sup_mk, min_self, max_self]
    rw [h]
    exact (exAL_AL_isAlt R v q).2 _
  · unfold exAL_AL
    rw [cubAI_signMat_of_lt _ _ (cubAI_inf_lt_sup hd), exAL_mt_WL_apply]
    rw [exAL_mt_mem_edges, not_or, not_or] at he
    simp only [he.1, he.2.1, he.2.2, ↓reduceIte, mul_zero]

/-- Signed sums over the perfect matchings of the vertex set are sums over the perfect matchings
of the decorated graph: the other matchings have weight zero. -/
theorem exAL_nc_sum_pm (R : Type*) [CommRing R] (v q : R)
    (P : Finset (Sym2 (exAL_Vtx L)) → Prop) [DecidablePred P] :
    ∑ M ∈ (evenDetMatchings (exAL_Vtx L)).filter P,
        (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup =
      ∑ M ∈ (exAL_pm L).filter P, (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup := by
  symm
  refine sum_subset (fun M hM ↦ ?_) (fun M hM hM2 ↦ ?_)
  · rw [mem_filter] at hM ⊢
    exact ⟨(exAL_mt_mem_pm.mp hM.1).1, hM.2⟩
  · rw [mem_filter] at hM
    have hns : ¬ M ⊆ exAL_edges L := fun h ↦
      hM2 (mem_filter.mpr ⟨exAL_mt_mem_pm.mpr ⟨hM.1, h⟩, hM.2⟩)
    obtain ⟨e, he, hne⟩ := not_subset.mp hns
    rw [prod_eq_zero he (exAL_nc_AL_notMem R v q hne), mul_zero]

/-- **The constrained Pfaffian identity on the decorated torus** (Lemma `mod:lem-cofactor`,
over any commutative ring in which `Pf A_L` is a unit): for oriented edges `(u_i, v_i)` whose
endpoint list `I` has no repetition,
`(1 / Pf A) ∑_{M ⊇ {e_1, …, e_r}} (-1)^{cr M} ∏_{e ∈ M} A_e = (-1)^r (∏_i A_{u_i v_i}) Pf(G_I)`,
`G = A⁻¹`, the sum running over the perfect matchings of the decorated graph. -/
theorem exAL_nc_constrained_pfaffian (R : Type*) [CommRing R] (v q : R)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) (r : ℕ) (u w : Fin r → exAL_Vtx L)
    (hI : Function.Injective (cubAI_pairList r u w)) :
    Ring.inverse (cubAI_Pf (exAL_AL R L v q)) *
        ∑ M ∈ (exAL_pm L).filter (fun M ↦ ∀ i, s(u i, w i) ∈ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup =
      (-1) ^ r * (∏ i, exAL_AL R L v q (u i) (w i)) *
        cubAI_Pf ((exAL_AL R L v q)⁻¹.submatrix (cubAI_pairList r u w)
          (cubAI_pairList r u w)) := by
  rw [← exAL_nc_sum_pm, cubAI_sum_filter_graph]
  exact cubAI_constrained_pfaffian_of_isUnit _ (exAL_AL_isAlt R v q) hPf r u w hI

/-- **Constrained sums.** If `Pf A_L` is a unit, the signed sum over the perfect matchings of
the decorated graph containing a set `F` of edges is `Pf A_L · J_A(F)` (both sides vanish if `F`
is not a matching). -/
theorem exAL_nc_constrained (R : Type*) [CommRing R] (v q : R)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) (F : Finset (Sym2 (exAL_Vtx L))) :
    ∑ M ∈ (exAL_pm L).filter (fun M ↦ F ⊆ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup =
      cubAI_Pf (exAL_AL R L v q) * exAL_J (exAL_AL R L v q) F := by
  by_cases hF : cubAJ_IsMatching F
  · have hM : cubAJ_IsMatching (univ.image (cubAJ_lexEnum F)) := by
      rw [cubAJ_image_lexEnum]
      exact hF
    have hI := cubAJ_endpts_injective (cubAJ_lexEnum_injective F) hM
    have key := exAL_nc_constrained_pfaffian R v q hPf F.card
      (fun i ↦ (cubAJ_lexEnum F i).inf) (fun i ↦ (cubAJ_lexEnum F i).sup) hI
    have hfilt : (exAL_pm L).filter
        (fun M ↦ ∀ i, s((cubAJ_lexEnum F i).inf, (cubAJ_lexEnum F i).sup) ∈ M) =
        (exAL_pm L).filter (fun M ↦ F ⊆ M) := by
      refine filter_congr fun M _ ↦ ?_
      simp only [cubAJ_mk_endpoints (cubAJ_lexEnum F)]
      constructor
      · intro h e he
        obtain ⟨i, rfl⟩ := cubAJ_exists_lexEnum_eq F he
        exact h i
      · intro h i
        exact h (cubAJ_lexEnum_mem F i)
    rw [hfilt] at key
    rw [exAL_J_of_isMatching _ hF, cubAJ_Jlist_eq, ← key, ← mul_assoc,
      Ring.mul_inverse_cancel _ hPf, one_mul]
  · rw [exAL_J_of_not_isMatching _ hF, mul_zero]
    refine sum_eq_zero fun M hM ↦ ?_
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    exact absurd (cubAJ_IsMatching_of_subset (exAL_mt_mem_pm.mp hM1).1 hM2) hF

/-! ### Selections of field edges and present marks -/

/-- The weight of a perfect matching `M` of the decorated graph is its signed Pfaffian weight
times the alternating count `∑_{D ⊆ 𝓜, D present in M} (-2)^{|D|}` of the present marks. -/
theorem exAL_nc_weight_marks (R : Type*) [CommRing R] (v q : R)
    {M : Finset (Sym2 (exAL_Vtx L))} (hM : M ∈ exAL_pm L) :
    ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
      (∑ D ∈ ((exAL_marks L).filter (· ⊆ M)).powerset, (-2 : R) ^ D.card) *
        ((-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup) := by
  obtain ⟨hM1, hM2⟩ := exAL_mt_mem_pm.mp hM
  have hsum : ∑ D ∈ ((exAL_marks L).filter (· ⊆ M)).powerset, ((-2 : R)) ^ D.card =
      (-1) ^ (cubAI_cr M + (M.filter fun e ↦ exAL_eps L e.inf e.sup = -1).card) := by
    unfold exAL_marks
    rw [← cubAJ_card_present (exAL_eps L) hM2]
    have := sum_pow_mul_eq_add_pow (-2 : R) 1
      ((cubAJ_marks (exAL_edges L) (exAL_eps L)).filter (· ⊆ M))
    simp only [one_pow, mul_one] at this
    rw [this]
    norm_num
  rw [hsum]
  unfold exAL_AL
  rw [cubAJ_pfWeight_eq _ _ hM1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- A matching with `k` field edges has `binom(k, j)` selections of `j` field edges
(tex l.4053): the sum of `a_{|U|}` over the sets `U` of field edges of `M` is Newton's sum
`∑_j binom(k, j) a_j`. -/
theorem exAL_nc_sum_selections {R : Type*} [CommRing R] (a : ℕ → R)
    (M : Finset (Sym2 (exAL_Vtx L))) :
    ∑ U ∈ (exAL_fieldPart L M).powerset, a U.card =
      exAL_newtonSum a (exAL_fieldPart L M).card := by
  rw [sum_powerset_apply_card]
  unfold exAL_newtonSum
  exact sum_congr rfl fun j _ ↦ nsmul_eq_mul _ _

/-- **Exchange of the summations** (tex l.4053). For a function `c` of the matching,
`∑_M c(M) (∑_j binom(k_M, j) a_j) w(M) =
∑_{U, D} a_{|U|} (-2)^{|D|} ∑_{M ⊇ U ∪ E(D)} c(M) (-1)^{cr M} ∏_{e ∈ M} A_e`:
the left sum runs over the perfect matchings of the decorated graph (`k_M` field edges, weight
`w(M)`), the right sum over the sets `U` of field edges and the sets `D` of sign marks. -/
theorem exAL_nc_exchange (R : Type*) [CommRing R] (v q : R) (a : ℕ → R)
    (c : Finset (Sym2 (exAL_Vtx L)) → R) :
    ∑ M ∈ exAL_pm L, c M * (exAL_newtonSum a (exAL_fieldPart L M).card *
        ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) =
      ∑ x ∈ exAL_corrAll L, a x.1.card * (-2) ^ x.2.card *
        ∑ M ∈ (exAL_pm L).filter (fun M ↦ exAL_req L x ⊆ M),
          c M * ((-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup) := by
  set PW : Finset (Sym2 (exAL_Vtx L)) → R :=
    fun M ↦ (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL R L v q e.inf e.sup with hPW
  have h1 : ∀ M ∈ exAL_pm L, c M * (exAL_newtonSum a (exAL_fieldPart L M).card *
      ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) =
      ∑ x ∈ (exAL_fieldPart L M).powerset ×ˢ ((exAL_marks L).filter (· ⊆ M)).powerset,
        a x.1.card * (-2) ^ x.2.card * (c M * PW M) := by
    intro M hM
    rw [sum_product, exAL_nc_weight_marks R v q hM, ← exAL_nc_sum_selections]
    calc c M * ((∑ U ∈ (exAL_fieldPart L M).powerset, a U.card) *
          ((∑ D ∈ ((exAL_marks L).filter (· ⊆ M)).powerset, (-2 : R) ^ D.card) * PW M))
        = ((∑ U ∈ (exAL_fieldPart L M).powerset, a U.card) *
            ∑ D ∈ ((exAL_marks L).filter (· ⊆ M)).powerset, (-2 : R) ^ D.card) *
              (c M * PW M) := by ring
      _ = _ := by
          rw [sum_mul_sum, sum_mul]
          exact sum_congr rfl fun U _ ↦ sum_mul _ _ _
  rw [sum_congr rfl h1]
  rw [sum_comm' (s' := fun x ↦ (exAL_pm L).filter (fun M ↦ exAL_req L x ⊆ M))
    (t' := exAL_corrAll L)]
  · exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
  · intro M x
    unfold exAL_corrAll exAL_req exAL_fieldPart
    simp only [mem_product, mem_powerset, mem_filter, union_subset_iff]
    constructor
    · rintro ⟨hM, hU, hD⟩
      refine ⟨⟨hM, fun e he ↦ (mem_filter.mp (hU he)).1, fun e he ↦ ?_⟩,
        fun e he ↦ (mem_filter.mp (hU he)).2, fun d hd ↦ (mem_filter.mp (hD hd)).1⟩
      obtain ⟨d, hd, hed⟩ := cubAJ_mem_reqEdges.mp he
      exact (mem_filter.mp (hD hd)).2 hed
    · rintro ⟨⟨hM, hU, hE⟩, hU2, hD⟩
      exact ⟨hM, fun e he ↦ mem_filter.mpr ⟨hU he, hU2 he⟩, fun d hd ↦
        mem_filter.mpr ⟨hD hd, fun e he ↦ hE (cubAJ_mem_reqEdges.mpr ⟨d, hd, he⟩)⟩⟩

/-- **One distinguished edge** (tex l.4060). Weighting each matching `M ⊇ F` by the number of
its edges in a set `S₀` amounts to summing over a distinguished edge `e₀ ∈ S₀` added to the
requirements. -/
theorem exAL_nc_distinguished {R : Type*} [CommRing R] (S₀ F : Finset (Sym2 (exAL_Vtx L)))
    (w : Finset (Sym2 (exAL_Vtx L)) → R) :
    ∑ M ∈ (exAL_pm L).filter (fun M ↦ F ⊆ M), ((M.filter (· ∈ S₀)).card : R) * w M =
      ∑ e₀ ∈ S₀, ∑ M ∈ (exAL_pm L).filter (fun M ↦ {e₀} ∪ F ⊆ M), w M := by
  have h1 : ∀ M ∈ (exAL_pm L).filter (fun M ↦ F ⊆ M),
      ((M.filter (· ∈ S₀)).card : R) * w M = ∑ _e₀ ∈ S₀.filter (· ∈ M), w M := by
    intro M _
    rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
  rw [sum_congr rfl h1]
  refine sum_comm' fun M e₀ ↦ ?_
  simp only [mem_filter, union_subset_iff, singleton_subset_iff]
  constructor
  · rintro ⟨⟨hM, hF⟩, he, heM⟩
    exact ⟨⟨hM, heM, hF⟩, he⟩
  · rintro ⟨⟨hM, heM, hF⟩, he⟩
    exact ⟨⟨hM, hF⟩, he, heM⟩

/-- **Weighted matching sums with a function of the active set** (`L ≥ 3`): for a weight `g k`
depending on the number `k` of field edges and a function `c` of the active set,
`∑_M c(A_M) g(k_M) w(M) = ∑_A d_{|∂A|/2} g(|∂A|/2) c(A) v^{|A|} q^{|∂A|/2}`. -/
theorem exAL_nc_sum_pm_active (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (g : ℕ → R)
    (c : Finset (Sym2 (InfraSite L)) → R) :
    ∑ M ∈ exAL_pm L, c (exAL_active L M) * (g (exAL_fieldPart L M).card *
        ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) =
      ∑ A ∈ (infraEdges L).powerset,
        ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) * g ((exAL_odd L A).card / 2) *
          (c A * (v ^ A.card * q ^ ((exAL_odd L A).card / 2))) := by
  rw [← sum_fiberwise_of_maps_to (g := exAL_active L) (t := (infraEdges L).powerset)
    (fun M _ ↦ mem_powerset.mpr (exAL_mt_active_subset M))]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA2 := mem_powerset.mp hA
  have hw : ∀ M ∈ (exAL_pm L).filter (fun M ↦ exAL_active L M = A),
      c (exAL_active L M) * (g (exAL_fieldPart L M).card *
        ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) =
        c A * (g ((exAL_odd L A).card / 2) * (v ^ A.card * q ^ ((exAL_odd L A).card / 2))) := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    rw [exAL_weight_eq hL R v q hM1, exAL_card_fieldPart hL hM1, hM2]
  rw [sum_congr rfl hw, sum_const, exAL_card_fibre hL hA2, nsmul_eq_mul]
  ring

/-! ### The corrected sums -/

/-- **The corrected matching sum with one distinguished edge, general form** (`L ≥ 3`, `Pf A_L`
a unit). Let `S₀` be a set of edges such that the number of edges of a perfect matching `M` in
`S₀` is a function `c` of its active set. Then
`∑_A d_{|∂A|/2} (∑_j binom(|∂A|/2, j) a_j) c(A) v^{|A|} q^{|∂A|/2} =
Pf A_L · ∑_{e₀ ∈ S₀} ∑_{U, D} a_{|U|} (-2)^{|D|} J_A({e₀} ∪ U ∪ E(D))`. -/
theorem exAL_nc_corrected_slot (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (a : ℕ → R)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) (S₀ : Finset (Sym2 (exAL_Vtx L)))
    (c : Finset (Sym2 (InfraSite L)) → R)
    (hc : ∀ M ∈ exAL_pm L, ((M.filter (· ∈ S₀)).card : R) = c (exAL_active L M)) :
    ∑ A ∈ (infraEdges L).powerset,
        ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) *
          exAL_newtonSum a ((exAL_odd L A).card / 2) *
            (c A * (v ^ A.card * q ^ ((exAL_odd L A).card / 2))) =
      cubAI_Pf (exAL_AL R L v q) * ∑ e₀ ∈ S₀, ∑ x ∈ exAL_corrAll L,
        a x.1.card * (-2) ^ x.2.card * exAL_J (exAL_AL R L v q) ({e₀} ∪ exAL_req L x) := by
  rw [← exAL_nc_sum_pm_active hL R v q (exAL_newtonSum a) c]
  have h1 : ∀ M ∈ exAL_pm L, c (exAL_active L M) * (exAL_newtonSum a (exAL_fieldPart L M).card *
      ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) =
      ((M.filter (· ∈ S₀)).card : R) * (exAL_newtonSum a (exAL_fieldPart L M).card *
        ∏ e ∈ M, exAL_WL R L v q e.inf e.sup) := fun M hM ↦ by rw [hc M hM]
  rw [sum_congr rfl h1, exAL_nc_exchange R v q a (fun M ↦ ((M.filter (· ∈ S₀)).card : R)),
    sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [exAL_nc_distinguished S₀ (exAL_req L x), mul_sum, mul_sum]
  refine sum_congr rfl fun e₀ _ ↦ ?_
  rw [exAL_nc_constrained R v q hPf]
  ring

/-- **The Newton-corrected matching sum over a commutative ring** (`L ≥ 3`, tex l.4053). If
`d_k ∑_j binom(k, j) a_j = 1` for all `k` (the sequence `a` removes the multiplicity `d_k`) and
`Pf A_L(v, q)` is a unit, then
`P_L(v, q) = Pf A_L · ∑_{U, D} a_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`, the sum running over the sets
`U` of field edges and the sets `D` of sign marks. -/
theorem exAL_nc_corrected (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (a : ℕ → R)
    (ha : ∀ k : ℕ, ((exAL_dfact k : ℕ) : R) * exAL_newtonSum a k = 1)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) :
    exAL_PL R L v q = cubAI_Pf (exAL_AL R L v q) * ∑ x ∈ exAL_corrAll L,
      a x.1.card * (-2) ^ x.2.card * exAL_J (exAL_AL R L v q) (exAL_req L x) := by
  have h0 : exAL_PL R L v q = ∑ A ∈ (infraEdges L).powerset,
      ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) *
        exAL_newtonSum a ((exAL_odd L A).card / 2) *
          ((fun _ ↦ (1 : R)) A * (v ^ A.card * q ^ ((exAL_odd L A).card / 2))) := by
    unfold exAL_PL
    exact sum_congr rfl fun A _ ↦ by rw [ha, one_mul, one_mul]
  rw [h0, ← exAL_nc_sum_pm_active hL R v q (exAL_newtonSum a) (fun _ ↦ 1),
    exAL_nc_exchange R v q a (fun _ ↦ 1), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [one_mul]
  rw [exAL_nc_constrained R v q hPf]
  ring

/-- **The corrected sum with one distinguished physical edge** (`L ≥ 3`, tex l.4060): under the
hypotheses of `exAL_nc_corrected`,
`∑_A |A| v^{|A|} q^{|∂A|/2} = Pf A_L · ∑_{e₀ physical} ∑_{U, D} a_{|U|} (-2)^{|D|}
J_A({e₀} ∪ U ∪ E(D))`. -/
theorem exAL_nc_corrected_phys (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (a : ℕ → R)
    (ha : ∀ k : ℕ, ((exAL_dfact k : ℕ) : R) * exAL_newtonSum a k = 1)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) :
    ∑ A ∈ (infraEdges L).powerset,
        (A.card : R) * (v ^ A.card * q ^ ((exAL_odd L A).card / 2)) =
      cubAI_Pf (exAL_AL R L v q) * ∑ e₀ ∈ exAL_physSet L, ∑ x ∈ exAL_corrAll L,
        a x.1.card * (-2) ^ x.2.card * exAL_J (exAL_AL R L v q) ({e₀} ∪ exAL_req L x) := by
  rw [← exAL_nc_corrected_slot hL R v q a hPf (exAL_physSet L) (fun A ↦ (A.card : R))
    (fun M _ ↦ by rw [exAL_mt_card_phys hL M])]
  exact sum_congr rfl fun A _ ↦ by rw [ha, one_mul]

/-- **The corrected sum with one distinguished field edge** (`L ≥ 3`, tex l.4060): under the
hypotheses of `exAL_nc_corrected`,
`∑_A (|∂A|/2) v^{|A|} q^{|∂A|/2} = Pf A_L · ∑_{e₀ field} ∑_{U, D} a_{|U|} (-2)^{|D|}
J_A({e₀} ∪ U ∪ E(D))`. -/
theorem exAL_nc_corrected_field (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (a : ℕ → R)
    (ha : ∀ k : ℕ, ((exAL_dfact k : ℕ) : R) * exAL_newtonSum a k = 1)
    (hPf : IsUnit (cubAI_Pf (exAL_AL R L v q))) :
    ∑ A ∈ (infraEdges L).powerset,
        (((exAL_odd L A).card / 2 : ℕ) : R) * (v ^ A.card * q ^ ((exAL_odd L A).card / 2)) =
      cubAI_Pf (exAL_AL R L v q) * ∑ e₀ ∈ exAL_fieldSet L, ∑ x ∈ exAL_corrAll L,
        a x.1.card * (-2) ^ x.2.card * exAL_J (exAL_AL R L v q) ({e₀} ∪ exAL_req L x) := by
  rw [← exAL_nc_corrected_slot hL R v q a hPf (exAL_fieldSet L)
    (fun A ↦ (((exAL_odd L A).card / 2 : ℕ) : R))
    (fun M hM ↦ by rw [← exAL_card_fieldPart hL hM]; rfl)]
  exact sum_congr rfl fun A _ ↦ by rw [ha, one_mul]

end Ising3D
