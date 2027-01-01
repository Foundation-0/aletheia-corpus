import Ising.PaperII.Arithmetic.IsotropicCoefficients.Trace

set_option autoImplicit false

/-!
# Paper II: the order of the phases after one direction has been eliminated

Source: Section 3, l.51-58: "On a hypercubic lattice of coordination number `2d` this is `2d + 1`,
giving five, seven and nine in two, three and four dimensions, respectively. In the reduction of
appendix G, we may retain seven phases or use five once the vertical edge factors have been
eliminated." The stage P2O states the chain of traces from four to three dimensions (`T_9`, then
`T_7`). Here it is proved in every dimension `d + 1`: every order `q > 2(d + 1)` computes the
constant term of the full product, and every order `q' > 2d` the one of the reduced product.
-/

open Polynomial

namespace Ising3D

/-- The reduced graph of the torus in `d + 1` dimensions: every vertex has `2d` ends of bonds that
are not parallel to the last axis. -/
theorem p2Z_hdeg_torus {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] (v : p2A_TorusSite N) :
    p2A_deg (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
      (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) v = 2 * d := by
  have hd : (Finset.univ.filter fun i : Fin (d + 1) ↦ i ≠ Fin.last d).card = d := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have key : ∀ g : Fin (d + 1) → p2A_TorusSite N,
      (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦ b.1.1 = g b.1.2).card = d := by
    intro g
    have h : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
        b.1.1 = g b.1.2).card =
          (Finset.univ.filter fun i : Fin (d + 1) ↦ i ≠ Fin.last d).card := by
      refine Finset.card_bij (fun b _ ↦ b.1.2) ?_ ?_ ?_
      · exact fun b _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩
      · intro b hb b' hb' h
        rw [Finset.mem_filter] at hb hb'
        refine Subtype.ext (Prod.ext ?_ h)
        rw [hb.2, hb'.2, h]
      · intro i hi
        exact ⟨⟨(g i, i), (Finset.mem_filter.1 hi).2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [h, hd]
  have h1 : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
      p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N) b = v).card = d := key fun _ ↦ v
  have h2 : (Finset.univ.filter fun b : p2O_horiz (p2A_torusdDir N) ↦
      p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N) b = v).card = d := by
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_))
      (key fun i ↦ v - Pi.single i 1)
    exact (eq_sub_iff_add_eq (a := b.1.1) (b := v) (c := Pi.single b.1.2 1)).symm
  rw [p2A_deg, h1, h2, two_mul]

/-- The reduced graph of a finite `V ⊆ ℤ^{d+1}`: every vertex has at most `2d` ends of bonds that
are not parallel to the last axis. -/
theorem p2Z_hdeg_box {d : ℕ} (V : Finset (Fin (d + 1) → ℤ)) (v : {x // x ∈ V}) :
    p2A_deg (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
      (p2O_hdst (p2A_latDst V) (p2A_latDir V)) v ≤ 2 * d := by
  have hd : (Finset.univ.filter fun i : Fin (d + 1) ↦ i ≠ Fin.last d).card = d := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have key : ∀ f : p2O_horiz (p2A_latDir V) → {x // x ∈ V},
      (∀ b b', f b = f b' → b.1.1.2 = b'.1.1.2 → b = b') →
      (Finset.univ.filter fun b ↦ f b = v).card ≤ d := by
    intro f hf
    refine le_of_le_of_eq ?_ hd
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

/-- The couplings `(y_1, …, y_d, 1)` are nonzero. -/
theorem p2Z_snoc_ne_zero {k : Type*} [Field k] {d : ℕ} (y : Fin d → k) (hy : ∀ i, y i ≠ 0)
    (i : Fin (d + 1)) : (Fin.snoc (α := fun _ ↦ k) y 1 : Fin (d + 1) → k) i ≠ 0 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Fin.snoc_last]
    exact one_ne_zero
  · rw [Fin.snoc_castSucc (α := fun _ ↦ k)]
    exact hy i

/-- **(Section 3, l.51-58) on the torus in `d + 1` dimensions.** At `y_{d+1} = 1` every order
`q > 2(d + 1)` gives `T_q Φ^{(d+1)} = Q_V^{(d+1)}(t, y_1, …, y_d, 1)`; once the factors of the edges
parallel to the last axis have been eliminated, every order `q' > 2d` gives the same polynomial,
`T_{q'} Φ^{red} = Q_V^{(d+1)}(t, y_1, …, y_d, 1)`. For `d = 2`: "we may retain seven phases or use
five". -/
theorem p2Z_reduced_orders_torus {k : Type*} [Field k] {d q q' : ℕ} [NeZero q] [NeZero q']
    {ζ ζ' : k} (hζ : IsPrimitiveRoot ζ q) (hq : 2 * (d + 1) < q) (hζ' : IsPrimitiveRoot ζ' q')
    (hq' : 2 * d < q') (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] (t : k) (y : Fin d → k)
    (hy : ∀ i, y i ≠ 0) :
    p2A_Tq k (p2A_TorusSite N) q (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N)
        (p2A_torusdDir N) t (Fin.snoc (α := fun _ ↦ k) y 1)) =
      algebraMap k (p2A_Estar k (p2A_TorusSite N) q)
        (p2N_QT N t (Fin.snoc (α := fun _ ↦ k) y 1)) ∧
    p2A_Tq k (p2A_TorusSite N) q' (p2A_Phi (p2O_hsrc (p2A_torusdSrc N) (p2A_torusdDir N))
        (p2O_hdst (p2A_torusdDst N) (p2A_torusdDir N)) (p2A_dirA t y)
        (p2O_hw (p2A_torusdDir N) y)) =
      algebraMap k (p2A_Estar k (p2A_TorusSite N) q')
        (p2N_QT N t (Fin.snoc (α := fun _ ↦ k) y 1)) := by
  have h1 := p2A_trace4_general hζ (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N)
    (p2A_torusd_hsrc N) t _ (p2Z_snoc_ne_zero y hy) fun v ↦ by rw [p2A_torusd_deg]; exact hq
  have h2 := p2O_CT_reduce (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y
  have h0 := h1.2.trans (p2O_glue_QT N t _).symm
  refine ⟨by rw [h1.1, h0], ?_⟩
  rw [p2A_Qct hζ' _ _ _ _ fun v ↦ by rw [p2Z_hdeg_torus N v]; exact hq', h2.symm.trans h0]

/-- **(Section 3, l.51-58) with plus boundary conditions**, for a finite `V ⊆ ℤ^{d+1}`: the same
two statements as in `p2Z_reduced_orders_torus`. -/
theorem p2Z_reduced_orders_box {k : Type*} [Field k] {d q q' : ℕ} [NeZero q] [NeZero q']
    {ζ ζ' : k} (hζ : IsPrimitiveRoot ζ q) (hq : 2 * (d + 1) < q) (hζ' : IsPrimitiveRoot ζ' q')
    (hq' : 2 * d < q') (V : Finset (Fin (d + 1) → ℤ)) (t : k) (y : Fin d → k)
    (hy : ∀ i, y i ≠ 0) :
    p2A_Tq k {x // x ∈ V} q (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t
        (Fin.snoc (α := fun _ ↦ k) y 1)) =
      algebraMap k (p2A_Estar k {x // x ∈ V} q) (p2N_QB V t (Fin.snoc (α := fun _ ↦ k) y 1)) ∧
    p2A_Tq k {x // x ∈ V} q' (p2A_Phi (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t y) (p2O_hw (p2A_latDir V) y)) =
      algebraMap k (p2A_Estar k {x // x ∈ V} q')
        (p2N_QB V t (Fin.snoc (α := fun _ ↦ k) y 1)) := by
  have h1 := p2A_trace4_general hζ (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V)
    (p2A_lat_hsrc V) t _ (p2Z_snoc_ne_zero y hy) fun v ↦ (p2A_lat_deg_le V v).trans_lt hq
  have h2 := p2O_CT_reduce (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y
  have h0 := h1.2.trans (p2O_glue_QB V t _).symm
  refine ⟨by rw [h1.1, h0], ?_⟩
  rw [p2A_Qct hζ' _ _ _ _ fun v ↦ (p2Z_hdeg_box V v).trans_lt hq', h2.symm.trans h0]

/-- **(Section 3, l.55-57) "we may retain seven phases or use five once the vertical edge factors
have been eliminated"**, for the `a × b × c` box at `y_3 = 1`: the trace with seven phases of the
full product, and the traces with seven and with five phases of the reduced product, are all
`[Q_{ab}^{(2)}(t, y_1, y_2)]^c`. -/
theorem p2Z_seven_or_five {k : Type*} [Field k] {ζ₇ ζ₅ : k} (h₇ : IsPrimitiveRoot ζ₇ 7)
    (h₅ : IsPrimitiveRoot ζ₅ 5) (a b c : ℕ) (t y₁ y₂ : k) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    let V := p2N_box ![a, b, c]
    let R := algebraMap k (p2A_L k {x // x ∈ V}) (p2N_QB (p2N_box ![a, b]) t ![y₁, y₂] ^ c)
    ((p2A_Tq k {x // x ∈ V} 7 (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t
        ![y₁, y₂, 1]) : p2A_Estar k {x // x ∈ V} 7) : p2A_L k {x // x ∈ V}) = R ∧
    ((p2A_Tq k {x // x ∈ V} 7 (p2A_Phi (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t ![y₁, y₂])
        (p2O_hw (p2A_latDir V) ![y₁, y₂])) : p2A_Estar k {x // x ∈ V} 7) :
          p2A_L k {x // x ∈ V}) = R ∧
    ((p2A_Tq k {x // x ∈ V} 5 (p2A_Phi (p2O_hsrc (p2A_latSrc V) (p2A_latDir V))
        (p2O_hdst (p2A_latDst V) (p2A_latDir V)) (p2A_dirA t ![y₁, y₂])
        (p2O_hw (p2A_latDir V) ![y₁, y₂])) : p2A_Estar k {x // x ∈ V} 5) :
          p2A_L k {x // x ∈ V}) = R := by
  intro V R
  have hy : ∀ i, (![y₁, y₂] : Fin 2 → k) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hy₁
    · exact hy₂
  have hs : (Fin.snoc (α := fun _ ↦ k) ![y₁, y₂] 1 : Fin 3 → k) = ![y₁, y₂, 1] := by
    funext i
    fin_cases i <;> rfl
  have e := (p2N_reduce_box_three a b c).1 t y₁ y₂
  have A := p2Z_reduced_orders_box h₇ (by norm_num) h₇ (by norm_num) V t ![y₁, y₂] hy
  have B := p2Z_reduced_orders_box h₇ (by norm_num) h₅ (by norm_num) V t ![y₁, y₂] hy
  rw [hs, e] at A B
  refine ⟨?_, ?_, ?_⟩
  · rw [A.1]; rfl
  · rw [A.2]; rfl
  · rw [B.2]; rfl

end Ising3D
