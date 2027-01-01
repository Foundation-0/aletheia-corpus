import Ising.PaperII.MagneticField.Matchings.GadgetDefs

/-!
# Stage ExAL (local gadget): the local cell analysis of the seven-port gadget

Fix a cell and let `F ⊆ {1, 3, 5, 7, 9, 11, 13}` be the set of its active stubs (the stubs
matched by a physical edge or by a field edge). A set `N` of local edges is a perfect matching of
the labels outside `F` iff every label `α` lies in exactly `1 - [α ∈ F]` edges of `N`. The five
triangle conditions of the gadget (`a₁ + a₃ + b₁ = 0`, `b₁ + a₅ + b₂ = 0`, `b₂ + a₇ + b₃ = 0`,
`b₃ + a₉ + b₄ = 0`, `b₄ + a₁₁ + a₁₃ = 0` in `𝔽₂`, tex l.4026) show:

* such an `N` exists only if `|F|` is even, and it is then the local completion
  `exAL_localMatch F` (`exAL_local_unique`);
* for even `|F|` the local completion is such an `N` (`exAL_local_exists`);
* for `F = ∅` it is the set of the eleven consecutive pairs (`exAL_localMatch_empty`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The set of stubs with prescribed activity bits `b₁, b₃, …, b₁₃` (for the labels
`1, 3, 5, 7, 9, 11, 13`). -/
def exAL_lc_mk (b1 b3 b5 b7 b9 b11 b13 : Bool) : Finset (Fin 22) :=
  (if b1 then {1} else ∅) ∪ (if b3 then {3} else ∅) ∪ (if b5 then {5} else ∅) ∪
    (if b7 then {7} else ∅) ∪ (if b9 then {9} else ∅) ∪ (if b11 then {11} else ∅) ∪
    (if b13 then {13} else ∅)

/-- The seven stub labels are `1, 3, 5, 7, 9, 11, 13`. -/
theorem exAL_lc_stubs_eq : exAL_stubs = {1, 3, 5, 7, 9, 11, 13} := by
  decide

/-- The twenty-six local edges, listed. -/
theorem exAL_lc_localEdges_eq : exAL_localEdges = {s(0, 1), s(2, 3), s(4, 5), s(6, 7),
    s(8, 9), s(10, 11), s(12, 13), s(14, 15), s(16, 17), s(18, 19), s(20, 21), s(0, 2),
    s(0, 14), s(2, 14), s(4, 15), s(4, 16), s(15, 16), s(6, 17), s(6, 18), s(17, 18),
    s(8, 19), s(8, 20), s(19, 20), s(10, 12), s(10, 21), s(12, 21)} := by
  decide

/-- A set of stubs is determined by the activity bits of its seven labels. -/
theorem exAL_lc_repr (F : Finset (Fin 22)) (hF : F ⊆ exAL_stubs) :
    F = exAL_lc_mk (decide ((1 : Fin 22) ∈ F)) (decide ((3 : Fin 22) ∈ F))
      (decide ((5 : Fin 22) ∈ F)) (decide ((7 : Fin 22) ∈ F)) (decide ((9 : Fin 22) ∈ F))
      (decide ((11 : Fin 22) ∈ F)) (decide ((13 : Fin 22) ∈ F)) := by
  ext x
  constructor
  · intro hx
    have hs := hF hx
    rw [exAL_lc_stubs_eq] at hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exAL_lc_mk, hx]
  · intro hx
    simp only [exAL_lc_mk, mem_union] at hx
    rcases hx with (((((h | h) | h) | h) | h) | h) | h <;>
      · split_ifs at h with hb
        · rw [mem_singleton] at h
          subst h
          exact of_decide_eq_true hb
        · exact absurd h (Finset.notMem_empty x)

/-- **Local existence.** If the set `F` of active stubs has even cardinality, the local
completion `exAL_localMatch F` consists of local edges and covers every label outside `F`
exactly once and no label of `F`. -/
theorem exAL_local_exists (F : Finset (Fin 22)) (hF : F ⊆ exAL_stubs) (he : Even F.card) :
    exAL_localMatch F ⊆ exAL_localEdges ∧
      ∀ α : Fin 22,
        ((exAL_localMatch F).filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1 := by
  refine ⟨filter_subset _ _, ?_⟩
  obtain ⟨b1, b3, b5, b7, b9, b11, b13, rfl⟩ :
      ∃ b1 b3 b5 b7 b9 b11 b13 : Bool, F = exAL_lc_mk b1 b3 b5 b7 b9 b11 b13 :=
    ⟨_, _, _, _, _, _, _, exAL_lc_repr F hF⟩
  clear hF
  revert he
  cases b1 <;> cases b3 <;> cases b5 <;> cases b7 <;> cases b9 <;> cases b11 <;> cases b13 <;>
    decide

/-- The indicator `[e ∈ N]` of an edge in a set of edges. -/
def exAL_lc_ind (N : Finset (Sym2 (Fin 22))) (e : Sym2 (Fin 22)) : ℕ :=
  if e ∈ N then 1 else 0

/-- The twenty-two local degree equations in the edge indicators `x` and the label weights `c`:
every label `α` lies in `1 - c α` of the selected local edges, listed stub by stub and triangle
by triangle. -/
def exAL_lc_sys (x : Sym2 (Fin 22) → ℕ) (c : Fin 22 → ℕ) : Prop :=
  x s(0, 1) + c 1 = 1 ∧ x s(2, 3) + c 3 = 1 ∧ x s(4, 5) + c 5 = 1 ∧
  x s(6, 7) + c 7 = 1 ∧ x s(8, 9) + c 9 = 1 ∧ x s(10, 11) + c 11 = 1 ∧
  x s(12, 13) + c 13 = 1 ∧
  x s(0, 2) + x s(0, 14) + x s(0, 1) + c 0 = 1 ∧
  x s(0, 2) + x s(2, 14) + x s(2, 3) + c 2 = 1 ∧
  x s(0, 14) + x s(2, 14) + x s(14, 15) + c 14 = 1 ∧
  x s(4, 15) + x s(4, 16) + x s(4, 5) + c 4 = 1 ∧
  x s(4, 15) + x s(15, 16) + x s(14, 15) + c 15 = 1 ∧
  x s(4, 16) + x s(15, 16) + x s(16, 17) + c 16 = 1 ∧
  x s(6, 17) + x s(6, 18) + x s(6, 7) + c 6 = 1 ∧
  x s(6, 17) + x s(17, 18) + x s(16, 17) + c 17 = 1 ∧
  x s(6, 18) + x s(17, 18) + x s(18, 19) + c 18 = 1 ∧
  x s(8, 19) + x s(8, 20) + x s(8, 9) + c 8 = 1 ∧
  x s(8, 19) + x s(19, 20) + x s(18, 19) + c 19 = 1 ∧
  x s(8, 20) + x s(19, 20) + x s(20, 21) + c 20 = 1 ∧
  x s(10, 12) + x s(10, 21) + x s(10, 11) + c 10 = 1 ∧
  x s(10, 12) + x s(12, 21) + x s(12, 13) + c 12 = 1 ∧
  x s(10, 21) + x s(12, 21) + x s(20, 21) + c 21 = 1

/-- For a set `N` of local edges, the degree of `α` in `N` is the sum of the indicators of the
local edges at `α`. -/
theorem exAL_lc_card_filter (N : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges)
    (α : Fin 22) :
    (N.filter (fun e ↦ α ∈ e)).card =
      ∑ e ∈ exAL_localEdges.filter (fun e ↦ α ∈ e), exAL_lc_ind N e := by
  unfold exAL_lc_ind
  rw [← Finset.card_filter]
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨⟨hN h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩

/-- The degree of a label with three local edges `e₁, e₂, e₃` in a set `N` of local edges. -/
theorem exAL_lc_deg3 (N : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges) (α : Fin 22)
    (e1 e2 e3 : Sym2 (Fin 22))
    (h : exAL_localEdges.filter (fun e ↦ α ∈ e) = {e1, e2, e3}) (h12 : e1 ≠ e2)
    (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) :
    (N.filter (fun e ↦ α ∈ e)).card =
      exAL_lc_ind N e1 + exAL_lc_ind N e2 + exAL_lc_ind N e3 := by
  rw [exAL_lc_card_filter N hN, h, sum_insert (by simp [h12, h13]),
    sum_insert (by simp [h23]), sum_singleton, add_assoc]

/-- The degree of a label with one local edge `e₁` in a set `N` of local edges. -/
theorem exAL_lc_deg1 (N : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges) (α : Fin 22)
    (e1 : Sym2 (Fin 22)) (h : exAL_localEdges.filter (fun e ↦ α ∈ e) = {e1}) :
    (N.filter (fun e ↦ α ∈ e)).card = exAL_lc_ind N e1 := by
  rw [exAL_lc_card_filter N hN, h, sum_singleton]

/-- The degree conditions of a set `N` of local edges are the local equations
`exAL_lc_sys` for its indicators. -/
theorem exAL_lc_sys_of_deg (N : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges)
    (c : Fin 22 → ℕ) (hdeg : ∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + c α = 1) :
    exAL_lc_sys (exAL_lc_ind N) c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have h := hdeg 1
    rwa [exAL_lc_deg1 N hN 1 s(0, 1) (by decide)] at h
  · have h := hdeg 3
    rwa [exAL_lc_deg1 N hN 3 s(2, 3) (by decide)] at h
  · have h := hdeg 5
    rwa [exAL_lc_deg1 N hN 5 s(4, 5) (by decide)] at h
  · have h := hdeg 7
    rwa [exAL_lc_deg1 N hN 7 s(6, 7) (by decide)] at h
  · have h := hdeg 9
    rwa [exAL_lc_deg1 N hN 9 s(8, 9) (by decide)] at h
  · have h := hdeg 11
    rwa [exAL_lc_deg1 N hN 11 s(10, 11) (by decide)] at h
  · have h := hdeg 13
    rwa [exAL_lc_deg1 N hN 13 s(12, 13) (by decide)] at h
  · have h := hdeg 0
    rwa [exAL_lc_deg3 N hN 0 s(0, 2) s(0, 14) s(0, 1) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 2
    rwa [exAL_lc_deg3 N hN 2 s(0, 2) s(2, 14) s(2, 3) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 14
    rwa [exAL_lc_deg3 N hN 14 s(0, 14) s(2, 14) s(14, 15) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 4
    rwa [exAL_lc_deg3 N hN 4 s(4, 15) s(4, 16) s(4, 5) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 15
    rwa [exAL_lc_deg3 N hN 15 s(4, 15) s(15, 16) s(14, 15) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 16
    rwa [exAL_lc_deg3 N hN 16 s(4, 16) s(15, 16) s(16, 17) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 6
    rwa [exAL_lc_deg3 N hN 6 s(6, 17) s(6, 18) s(6, 7) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 17
    rwa [exAL_lc_deg3 N hN 17 s(6, 17) s(17, 18) s(16, 17) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 18
    rwa [exAL_lc_deg3 N hN 18 s(6, 18) s(17, 18) s(18, 19) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 8
    rwa [exAL_lc_deg3 N hN 8 s(8, 19) s(8, 20) s(8, 9) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 19
    rwa [exAL_lc_deg3 N hN 19 s(8, 19) s(19, 20) s(18, 19) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 20
    rwa [exAL_lc_deg3 N hN 20 s(8, 20) s(19, 20) s(20, 21) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 10
    rwa [exAL_lc_deg3 N hN 10 s(10, 12) s(10, 21) s(10, 11) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 12
    rwa [exAL_lc_deg3 N hN 12 s(10, 12) s(12, 21) s(12, 13) (by decide) (by decide) (by decide)
      (by decide)] at h
  · have h := hdeg 21
    rwa [exAL_lc_deg3 N hN 21 s(10, 21) s(12, 21) s(20, 21) (by decide) (by decide) (by decide)
      (by decide)] at h

/-- One triangle of the gadget: if two solutions of the three degree equations of a triangle
agree on the outer edges at two corners, they agree on the three triangle edges and on the outer
edge at the third corner (the parity of that outer edge is forced). -/
theorem exAL_lc_tri {p q r oa ob oc ca cb cc p2 q2 r2 oa2 ob2 oc2 : ℕ}
    (ha : p + q + oa + ca = 1) (hb : p + r + ob + cb = 1) (hc : q + r + oc + cc = 1)
    (ha2 : p2 + q2 + oa2 + ca = 1) (hb2 : p2 + r2 + ob2 + cb = 1) (hc2 : q2 + r2 + oc2 + cc = 1)
    (hoa : oa = oa2) (hob : ob = ob2) :
    p = p2 ∧ q = q2 ∧ r = r2 ∧ oc = oc2 := by
  omega

/-- **Uniqueness of the local solution.** Two solutions of the local equations with the same
label weights agree on every local edge: the triangle `(0, 2, 14)` and the stubs `1, 3` force the
auxiliary edge `(14, 15)`, the triangles `(4, 15, 16)`, `(6, 17, 18)`, `(8, 19, 20)` then force
`(16, 17)`, `(18, 19)`, `(20, 21)` in turn, and the last triangle `(10, 12, 21)` is forced by the
stubs `11, 13`. -/
theorem exAL_lc_sys_unique (x y : Sym2 (Fin 22) → ℕ) (c : Fin 22 → ℕ)
    (hx : exAL_lc_sys x c) (hy : exAL_lc_sys y c) :
    ∀ e ∈ exAL_localEdges, x e = y e := by
  obtain ⟨x1, x3, x5, x7, x9, x11, x13, x0, x2, x14, x4, x15, x16, x6, x17, x18, x8, x19, x20,
    x10, x12, x21⟩ := hx
  obtain ⟨y1, y3, y5, y7, y9, y11, y13, y0, y2, y14, y4, y15, y16, y6, y17, y18, y8, y19, y20,
    y10, y12, y21⟩ := hy
  have e01 := Nat.add_right_cancel (x1.trans y1.symm)
  have e23 := Nat.add_right_cancel (x3.trans y3.symm)
  have e45 := Nat.add_right_cancel (x5.trans y5.symm)
  have e67 := Nat.add_right_cancel (x7.trans y7.symm)
  have e89 := Nat.add_right_cancel (x9.trans y9.symm)
  have e1011 := Nat.add_right_cancel (x11.trans y11.symm)
  have e1213 := Nat.add_right_cancel (x13.trans y13.symm)
  obtain ⟨t1, t2, t3, t4⟩ := exAL_lc_tri x0 x2 x14 y0 y2 y14 e01 e23
  obtain ⟨u1, u2, u3, u4⟩ := exAL_lc_tri x4 x15 x16 y4 y15 y16 e45 t4
  obtain ⟨v1, v2, v3, v4⟩ := exAL_lc_tri x6 x17 x18 y6 y17 y18 e67 u4
  obtain ⟨w1, w2, w3, w4⟩ := exAL_lc_tri x8 x19 x20 y8 y19 y20 e89 v4
  obtain ⟨z1, z2, z3, -⟩ := exAL_lc_tri x10 x12 x21 y10 y12 y21 e1011 e1213
  intro e he
  rw [exAL_lc_localEdges_eq] at he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Two sets of local edges with the same indicators on the local edges are equal. -/
theorem exAL_lc_eq_of_ind (N N2 : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges)
    (hN2 : N2 ⊆ exAL_localEdges)
    (h : ∀ e ∈ exAL_localEdges, exAL_lc_ind N e = exAL_lc_ind N2 e) : N = N2 := by
  ext e
  by_cases he : e ∈ exAL_localEdges
  · have := h e he
    unfold exAL_lc_ind at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  · exact ⟨fun h1 ↦ absurd (hN h1) he, fun h1 ↦ absurd (hN2 h1) he⟩

/-- The parity condition of one triangle of the gadget: if the three corners of a triangle have
weight `0`, the number of selected outer edges at its corners is odd (the three degree equations
add up to `2 (p + q + r) + oa + ob + oc = 3`). -/
theorem exAL_lc_tri_parity {p q r oa ob oc ca cb cc : ℕ}
    (ha : p + q + oa + ca = 1) (hb : p + r + ob + cb = 1) (hc : q + r + oc + cc = 1)
    (hca : ca = 0) (hcb : cb = 0) (hcc : cc = 0) :
    (oa + ob + oc) % 2 = 1 := by
  omega

/-- **Parity.** In a solution of the local equations whose label weights vanish outside the
stubs, the total weight of the seven stubs is even (add the five triangle conditions
`exAL_lc_tri_parity`: every auxiliary edge occurs in two of them). -/
theorem exAL_lc_sys_parity (x : Sym2 (Fin 22) → ℕ) (c : Fin 22 → ℕ) (hx : exAL_lc_sys x c)
    (h0 : c 0 = 0) (h2 : c 2 = 0) (h4 : c 4 = 0) (h6 : c 6 = 0) (h8 : c 8 = 0) (h10 : c 10 = 0)
    (h12 : c 12 = 0) (h14 : c 14 = 0) (h15 : c 15 = 0) (h16 : c 16 = 0) (h17 : c 17 = 0)
    (h18 : c 18 = 0) (h19 : c 19 = 0) (h20 : c 20 = 0) (h21 : c 21 = 0) :
    (c 1 + c 3 + c 5 + c 7 + c 9 + c 11 + c 13) % 2 = 0 := by
  obtain ⟨x1, x3, x5, x7, x9, x11, x13, x0, x2, x14, x4, x15, x16, x6, x17, x18, x8, x19, x20,
    x10, x12, x21⟩ := hx
  have t1 := exAL_lc_tri_parity x0 x2 x14 h0 h2 h14
  have t2 := exAL_lc_tri_parity x4 x15 x16 h4 h15 h16
  have t3 := exAL_lc_tri_parity x6 x17 x18 h6 h17 h18
  have t4 := exAL_lc_tri_parity x8 x19 x20 h8 h19 h20
  have t5 := exAL_lc_tri_parity x10 x12 x21 h10 h12 h21
  clear x0 x2 x14 x4 x15 x16 x6 x17 x18 x8 x19 x20 x10 x12 x21
  clear h0 h2 h4 h6 h8 h10 h12 h14 h15 h16 h17 h18 h19 h20 h21
  omega

/-- The cardinality of a set of stubs is the number of its seven labels it contains. -/
theorem exAL_lc_card_stubs (F : Finset (Fin 22)) (hF : F ⊆ exAL_stubs) :
    F.card = (if (1 : Fin 22) ∈ F then 1 else 0) + (if (3 : Fin 22) ∈ F then 1 else 0) +
      (if (5 : Fin 22) ∈ F then 1 else 0) + (if (7 : Fin 22) ∈ F then 1 else 0) +
      (if (9 : Fin 22) ∈ F then 1 else 0) + (if (11 : Fin 22) ∈ F then 1 else 0) +
      (if (13 : Fin 22) ∈ F then 1 else 0) := by
  have h1 : F = exAL_stubs.filter (fun k ↦ k ∈ F) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hF h, h⟩, fun h ↦ h.2⟩
  rw [congrArg Finset.card h1, Finset.card_filter, exAL_lc_stubs_eq,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

/-- **Local uniqueness and parity.** If a set `N` of local edges covers every label outside the
set `F ⊆ {1, 3, 5, 7, 9, 11, 13}` exactly once and no label of `F`, then `|F|` is even and `N`
is the local completion `exAL_localMatch F`. -/
theorem exAL_local_unique (F : Finset (Fin 22)) (hF : F ⊆ exAL_stubs)
    (N : Finset (Sym2 (Fin 22))) (hN : N ⊆ exAL_localEdges)
    (hdeg : ∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1) :
    N = exAL_localMatch F ∧ Even F.card := by
  have hs := exAL_lc_sys_of_deg N hN (fun α ↦ if α ∈ F then 1 else 0) hdeg
  have hz : ∀ α : Fin 22, α ∉ exAL_stubs → (if α ∈ F then 1 else 0) = 0 :=
    fun α hα ↦ by simp [show α ∉ F from fun h ↦ hα (hF h)]
  have hpar := exAL_lc_sys_parity _ _ hs (hz 0 (by decide)) (hz 2 (by decide))
    (hz 4 (by decide)) (hz 6 (by decide)) (hz 8 (by decide)) (hz 10 (by decide))
    (hz 12 (by decide)) (hz 14 (by decide)) (hz 15 (by decide)) (hz 16 (by decide))
    (hz 17 (by decide)) (hz 18 (by decide)) (hz 19 (by decide)) (hz 20 (by decide))
    (hz 21 (by decide))
  have he : Even F.card := by
    rw [Nat.even_iff, exAL_lc_card_stubs F hF]
    exact hpar
  obtain ⟨hsub, hdeg2⟩ := exAL_local_exists F hF he
  have hs2 := exAL_lc_sys_of_deg _ hsub (fun α ↦ if α ∈ F then 1 else 0) hdeg2
  exact ⟨exAL_lc_eq_of_ind N _ hN hsub (exAL_lc_sys_unique _ _ _ hs hs2), he⟩

/-- With no active stub the local completion is the set of the eleven consecutive pairs. -/
theorem exAL_localMatch_empty : exAL_localMatch ∅ = exAL_refEdges := by
  decide

end Ising3D
