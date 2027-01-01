import Ising.PaperII.Arithmetic.IsotropicCoefficients.Glue
import Ising.PaperII.Arithmetic.SpinReversal.Reduce

set_option autoImplicit false

/-!
# Paper II, stage P2O: the Kummer trace at `y_4 = 1`

Source: Appendix H of the paper, l.264-276 (`appendices/H-four-dimensional-model.tex`), audit H.28:
"Set `K_4 = 0` … First express `T_9` as the constant-term projection by theorem `thm:trace4`. At
`y_4 = 1` each factor for an edge parallel to the fourth axis splits into `(1 + z_v)(1 + z_w)`. The
unreduced product still contains the powers `z_v^7` and `z_v^8` at a vertex of degree eight. Inside
the constant term, apply the local identity with vertex weight `t Y_3`. This removes the
fourth-direction factors and replaces each `d_v` in the vertex factor by the degree within its
layer. Only now do we apply `T_7` to the reduced product, whose exponents have absolute value at
most six."

* `p2O_horiz dir`: the bonds not parallel to the last axis; the reduced product is `p2A_PhiL` (in
  the field: `p2A_Phi`) of the graph with these bonds only, with the vertex weight `t Y_d` and the
  bond weights `y_i⁻¹`.
* `p2O_CT_reduce`: on any graph with bonds labelled by the axes `1, …, d + 1` the constant terms of
  the full product at `y_{d+1} = 1` and of the reduced product agree, over any field.
* `p2O_local_identity`: the elimination at one vertex; `p2O_unreduced_powers`: the powers `z_v^7`,
  `z_v^8`.
* `p2O_reduce_trace_torus`, `p2O_reduce_trace_box`: the complete chain
  `T_9 Φ^{(4)} = CT Φ^{(4)} = CT Φ^{red} = T_7 Φ^{red} = Q^{(4)}(t, y_1, y_2, y_3, 1)`.
-/

open Polynomial

namespace Ising3D

section General

variable {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] {d : ℕ}

/-- The bonds that are not parallel to the last axis. -/
abbrev p2O_horiz (dir : B → Fin (d + 1)) : Type _ := {b : B // dir b ≠ Fin.last d}

/-- The first end of a bond not parallel to the last axis. -/
def p2O_hsrc (src : B → Λ) (dir : B → Fin (d + 1)) : p2O_horiz dir → Λ := fun b ↦ src b.1

/-- The second end of a bond not parallel to the last axis. -/
def p2O_hdst (dst : B → Λ) (dir : B → Fin (d + 1)) : p2O_horiz dir → Λ := fun b ↦ dst b.1

/-- The weight `y_i⁻¹` of a bond parallel to the axis `i ≤ d`. -/
noncomputable def p2O_hw {k : Type*} [Field k] (dir : B → Fin (d + 1)) (y : Fin d → k) :
    p2O_horiz dir → k :=
  fun b ↦ (y ((dir b.1).castPred b.2))⁻¹

/-- **The reduction inside the constant term** (Appendix H l.268-274), for a graph with bonds
labelled by the axes `1, …, d + 1`, over any field, for any values `t` and `y_1, …, y_d`: at
`y_{d+1} = 1` the constant term of `Φ^{(d+1)}` is the constant term of the reduced product, in which
the factors of the last direction are removed, the vertex weight is `t Y_d` and each `d_v` is
replaced by the number of ends at `v` of the other bonds. Both are the sum over the sets of minus
spins. -/
theorem p2O_CT_reduce {k : Type*} [Field k] (src dst : B → Λ) (dir : B → Fin (d + 1)) (t : k)
    (y : Fin d → k) :
    p2A_CT (p2A_PhiL src dst (p2A_dirA t (Fin.snoc (α := fun _ ↦ k) y 1))
        (p2A_dirW dir (Fin.snoc (α := fun _ ↦ k) y 1))) =
      p2A_CT (p2A_PhiL (p2O_hsrc src dir) (p2O_hdst dst dir) (p2A_dirA t y) (p2O_hw dir y)) := by
  classical
  rw [p2A_CT_PhiL, p2A_CT_PhiL, p2A_QG, p2A_QG]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [p2A_dirA, p2A_dirA, Fin.prod_univ_castSucc]
    simp
  · -- the bonds of the last direction have weight one
    have h1 : ∏ b ∈ p2A_inner src dst S, p2A_dirW dir (Fin.snoc (α := fun _ ↦ k) y 1) b =
        ∏ b ∈ (p2A_inner src dst S).filter (fun b ↦ dir b ≠ Fin.last d),
          p2A_dirW dir (Fin.snoc (α := fun _ ↦ k) y 1) b := by
      symm
      refine Finset.prod_filter_of_ne fun b _ hb hlast ↦ hb ?_
      rw [p2A_dirW, hlast, Fin.snoc_last, inv_one]
    rw [h1]
    symm
    refine Finset.prod_bij (fun b _ ↦ b.1) ?_ ?_ ?_ ?_
    · intro b hb
      rw [p2A_inner, Finset.mem_filter] at hb
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hb.2⟩, b.2⟩
    · exact fun b _ b' _ h ↦ Subtype.ext h
    · intro b hb
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter] at hb
      exact ⟨⟨b, hb.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.1.2⟩, rfl⟩
    · intro b _
      rw [p2O_hw, p2A_dirW]
      congr 1
      have h2 : dir b.1 = ((dir b.1).castPred b.2).castSucc := (Fin.castSucc_castPred _ _).symm
      conv_rhs => rw [h2]
      rw [Fin.snoc_castSucc (α := fun _ ↦ k)]

/-- (Appendix H l.268-274) At `y_4 = 1` "each factor for an edge parallel to the fourth axis splits
into `(1 + z_v)(1 + z_w)`", and the local identity of Appendix G "with vertex weight `t Y_3`": for a
polynomial `R(z)` of degree at most `p` (the product of the remaining edge factors at a vertex, `p`
the degree within the layer) and `q` neighbours in the fourth direction, `CT_z[(1 + t Y_3
z^{-(p+q)}) (1 + z)^q R(z)] = R(0) + t Y_3 [z^p] R(z) = CT_z[(1 + t Y_3 z^{-p}) R(z)]`, the constant
term being taken in Laurent polynomials in `z`. -/
theorem p2O_local_identity {k : Type*} [Field k] (t : k) (y : Fin 3 → k) (p q : ℕ) (R : k[X])
    (hR : R.natDegree ≤ p) :
    (∀ z w : k, 1 + z + w + (1 : k)⁻¹ * z * w = (1 + z) * (1 + w)) ∧
      ((1 + LaurentPolynomial.C (t * ∏ i, y i) * LaurentPolynomial.T (-((p + q : ℕ) : ℤ))) *
          (1 + LaurentPolynomial.T 1) ^ q * toLaurent R).coeff 0 =
        R.coeff 0 + (t * ∏ i, y i) * R.coeff p ∧
      ((1 + LaurentPolynomial.C (t * ∏ i, y i) * LaurentPolynomial.T (-(p : ℤ))) *
          toLaurent R).coeff 0 = R.coeff 0 + (t * ∏ i, y i) * R.coeff p :=
  ⟨fun z w ↦ by rw [inv_one]; ring, p2N_CT_elimination (t * ∏ i, y i) p q R hR⟩

end General

/-! ### The four-dimensional lattices -/

/-- (Appendix H l.269-271) "The unreduced product still contains the powers `z_v^7` and `z_v^8` at a
vertex of degree eight", also at `y_4 = 1`: already at `t = 0` their coefficients are `binom(8, 7) =
8` and `binom(8, 8) = 1`, on a graph without loops and for any bond weights. -/
theorem p2O_unreduced_powers {k Λ B : Type*} [Field k] [Fintype Λ] [DecidableEq Λ] [Fintype B]
    (src dst : B → Λ) (hloop : ∀ b, src b ≠ dst b) (w : B → k) (v : Λ)
    (hv : p2A_deg src dst v = 8) :
    (p2A_PhiL src dst (fun _ ↦ 0) w).coeff ((7 : ℤ) • Pi.single v (1 : ℤ)) = 8 ∧
      (p2A_PhiL src dst (fun _ ↦ 0) w).coeff ((8 : ℤ) • Pi.single v (1 : ℤ)) = 1 := by
  have h7 := p2A_PhiL_coeff_single src dst hloop w v 7
  have h8 := p2A_PhiL_coeff_single src dst hloop w v 8
  rw [hv] at h7 h8
  refine ⟨h7.trans ?_, h8.trans ?_⟩
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]

/-- The reduced graph of the torus: a bond not parallel to the fourth axis joins two vertices of the
same layer, and every vertex has six such ends. -/
theorem p2O_hdeg_torus (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    (∀ b : p2O_horiz (p2A_torusdDir N), p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N) b 3 =
        p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N) b 3) ∧
      ∀ v, p2A_deg (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) v = 6 := by
  constructor
  · rintro ⟨⟨x, i⟩, hi⟩
    change (x + Pi.single i 1 : p2A_TorusSite N) 3 = x 3
    have h3 : (3 : Fin 4) ≠ i := fun h ↦ hi h.symm
    rw [Pi.add_apply, Pi.single_eq_of_ne h3, add_zero]
  · intro v
    -- for a given end there is one bond for each of the three other axes
    have key : ∀ g : Fin 4 → p2A_TorusSite N,
        (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦ b.1.1 = g b.1.2).card = 3 := by
      intro g
      have h : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
          b.1.1 = g b.1.2).card = (Finset.univ.filter fun i : Fin 4 ↦ i ≠ Fin.last 3).card := by
        refine Finset.card_bij (fun b _ ↦ b.1.2) ?_ ?_ ?_
        · exact fun b _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩
        · intro b hb b' hb' h
          rw [Finset.mem_filter] at hb hb'
          refine Subtype.ext (Prod.ext ?_ h)
          rw [hb.2, hb'.2, h]
        · intro i hi
          exact ⟨⟨(g i, i), (Finset.mem_filter.1 hi).2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [h]
      decide
    have h1 : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
        p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N) b = v).card = 3 := key fun _ ↦ v
    have h2 : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
        p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N) b = v).card = 3 := by
      refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_))
        (key fun i ↦ v - Pi.single i 1)
      exact (eq_sub_iff_add_eq (a := b.1.1) (b := v) (c := Pi.single b.1.2 1)).symm
    rw [p2A_deg, h1, h2]

/-- The reduced graph of a finite `V ⊆ ℤ⁴`: a bond not parallel to the fourth axis joins two
vertices of the same layer, and every vertex has at most six such ends. -/
theorem p2O_hdeg_box (V : Finset (Fin 4 → ℤ)) :
    (∀ b : p2O_horiz (p2A_latDir V), (p2O_hdst (p2A_latDst V) (p2A_latDir V) b).1 3 =
        (p2O_hsrc (p2A_latSrc V) (p2A_latDir V) b).1 3) ∧
      ∀ v, p2A_deg (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) v ≤ 6 := by
  constructor
  · rintro ⟨⟨⟨x, i⟩, hb⟩, hi⟩
    change (x + Pi.single i 1 : Fin 4 → ℤ) 3 = x 3
    have h3 : (3 : Fin 4) ≠ i := fun h ↦ hi h.symm
    rw [Pi.add_apply, Pi.single_eq_of_ne h3, add_zero]
  · intro v
    have key : ∀ f : p2O_horiz (p2A_latDir V) → {x // x ∈ V},
        (∀ b b', f b = f b' → b.1.1.2 = b'.1.1.2 → b = b') →
        (Finset.univ.filter fun b ↦ f b = v).card ≤ 3 := by
      intro f hf
      have h : (Finset.univ.filter fun i : Fin 4 ↦ i ≠ Fin.last 3).card = 3 := by decide
      refine le_of_le_of_eq ?_ h
      refine Finset.card_le_card_of_injOn (fun b ↦ b.1.1.2) ?_ ?_
      · exact fun b _ ↦ Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩)
      · intro b hb b' hb' h
        rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
        exact hf b b' (hb.2.trans hb'.2.symm) h
    have h1 := key (p2O_hsrc (p2A_latSrc V) (p2A_latDir V)) fun b b' h hi ↦
      Subtype.ext (p2A_lat_hsrc V b.1 b'.1 hi h)
    have h2 := key (p2O_hdst (p2A_latDst V) (p2A_latDir V)) fun b b' h hi ↦ by
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ hi))
      have h4 : b.1.1.1 + Pi.single b.1.1.2 1 = b'.1.1.1 + Pi.single b'.1.1.2 1 :=
        congrArg Subtype.val h
      rw [hi] at h4
      exact add_right_cancel h4
    rw [p2A_deg]
    omega

/-- **(Appendix H l.264-276) on the four-dimensional torus** with side lengths `N_i`, over any field
`k` with primitive roots of unity of orders nine and seven, for any `t` and any nonzero `y_1, y_2,
y_3`: `T_9 Φ^{(4)} = CT Φ^{(4)}` at `y_4 = 1`; the constant term is the one of the reduced product
`Φ^{red}` (vertex weight `t Y_3`, degrees within the layers, no factors of the fourth direction);
the exponents of `Φ^{red}` have absolute value at most six; `T_7 Φ^{red} = CT Φ^{red}`; and the
common value is `Q_V^{(4)}(t, y_1, y_2, y_3, 1)`. -/
theorem p2O_reduce_trace_torus {k : Type*} [Field k] {ζ₉ ζ₇ : k} (h₉ : IsPrimitiveRoot ζ₉ 9)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : k) (y : Fin 3 → k)
    (hy : ∀ i, y i ≠ 0) :
    p2A_Tq k (p2A_TorusSite N) 9 (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N)
        (p2A_torusdDir N) t (Fin.snoc (α := fun _ ↦ k) y 1)) =
      algebraMap k (p2A_Estar k (p2A_TorusSite N) 9)
        (p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
          (p2A_dirA t (Fin.snoc (α := fun _ ↦ k) y 1))
          (p2A_dirW (p2A_torusdDir N) (Fin.snoc (α := fun _ ↦ k) y 1)))) ∧
    p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
        (p2A_dirA t (Fin.snoc (α := fun _ ↦ k) y 1))
        (p2A_dirW (p2A_torusdDir N) (Fin.snoc (α := fun _ ↦ k) y 1))) =
      p2A_CT (p2A_PhiL (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) (p2A_dirA t y)
        (p2O_hw (p2A_torusdDir N) y)) ∧
    p2A_InBox (fun _ ↦ 6) (p2A_PhiL (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) (p2A_dirA t y)
        (p2O_hw (p2A_torusdDir N) y)) ∧
    p2A_Tq k (p2A_TorusSite N) 7 (p2A_Phi (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) (p2A_dirA t y)
        (p2O_hw (p2A_torusdDir N) y)) =
      algebraMap k (p2A_Estar k (p2A_TorusSite N) 7)
        (p2N_QT N t (Fin.snoc (α := fun _ ↦ k) y 1)) ∧
    p2A_CT (p2A_PhiL (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) (p2A_dirA t y)
        (p2O_hw (p2A_torusdDir N) y)) = p2N_QT N t (Fin.snoc (α := fun _ ↦ k) y 1) := by
  have hne : ∀ i, (Fin.snoc (α := fun _ ↦ k) y 1 : Fin 4 → k) i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.snoc_last]
      exact one_ne_zero
    · rw [Fin.snoc_castSucc (α := fun _ ↦ k)]
      exact hy i
  have h1 := p2A_trace4_general h₉ (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N)
    (p2A_torusd_hsrc N) t _ hne fun v ↦ by rw [p2A_torusd_deg]; norm_num
  have h2 := p2O_CT_reduce (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y
  have hdeg := (p2O_hdeg_torus N).2
  have h3 := h2.symm.trans (h1.2.trans (p2O_glue_QT N t _).symm)
  refine ⟨h1.1, h2, fun r hr v ↦ ?_, ?_, h3⟩
  · refine (p2A_PhiL_inBox _ _ _ _ r hr v).trans ?_
    rw [hdeg v]
  · rw [p2A_Qct h₇ _ _ _ _ fun v ↦ by rw [hdeg v]; norm_num, h3]

/-- **(Appendix H l.264-276) with plus boundary conditions**, for a finite `V ⊆ ℤ⁴` (a box): the
same chain as in `p2O_reduce_trace_torus`; here `d_v` is the degree inside `V`. -/
theorem p2O_reduce_trace_box {k : Type*} [Field k] {ζ₉ ζ₇ : k} (h₉ : IsPrimitiveRoot ζ₉ 9)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V : Finset (Fin 4 → ℤ)) (t : k) (y : Fin 3 → k)
    (hy : ∀ i, y i ≠ 0) :
    p2A_Tq k {x // x ∈ V} 9 (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t
        (Fin.snoc (α := fun _ ↦ k) y 1)) =
      algebraMap k (p2A_Estar k {x // x ∈ V} 9)
        (p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
          (p2A_dirA t (Fin.snoc (α := fun _ ↦ k) y 1))
          (p2A_dirW (p2A_latDir V) (Fin.snoc (α := fun _ ↦ k) y 1)))) ∧
    p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
        (p2A_dirA t (Fin.snoc (α := fun _ ↦ k) y 1))
        (p2A_dirW (p2A_latDir V) (Fin.snoc (α := fun _ ↦ k) y 1))) =
      p2A_CT (p2A_PhiL (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t y) (p2O_hw (p2A_latDir V) y)) ∧
    p2A_InBox (fun _ ↦ 6) (p2A_PhiL (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t y) (p2O_hw (p2A_latDir V) y)) ∧
    p2A_Tq k {x // x ∈ V} 7 (p2A_Phi (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t y) (p2O_hw (p2A_latDir V) y)) =
      algebraMap k (p2A_Estar k {x // x ∈ V} 7)
        (p2N_QB V t (Fin.snoc (α := fun _ ↦ k) y 1)) ∧
    p2A_CT (p2A_PhiL (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t y) (p2O_hw (p2A_latDir V) y)) =
      p2N_QB V t (Fin.snoc (α := fun _ ↦ k) y 1) := by
  have hne : ∀ i, (Fin.snoc (α := fun _ ↦ k) y 1 : Fin 4 → k) i ≠ 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.snoc_last]
      exact one_ne_zero
    · rw [Fin.snoc_castSucc (α := fun _ ↦ k)]
      exact hy i
  have h1 := p2A_trace4_general h₉ (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V)
    (p2A_lat_hsrc V) t _ hne fun v ↦ by have := p2A_lat_deg_le V v; omega
  have h2 := p2O_CT_reduce (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y
  have hdeg := (p2O_hdeg_box V).2
  have h3 := h2.symm.trans (h1.2.trans (p2O_glue_QB V t _).symm)
  refine ⟨h1.1, h2, fun r hr v ↦ ?_, ?_, h3⟩
  · refine (p2A_PhiL_inBox _ _ _ _ r hr v).trans ?_
    exact_mod_cast hdeg v
  · rw [p2A_Qct h₇ _ _ _ _ fun v ↦ by have := hdeg v; omega, h3]

end Ising3D
