import Ising.PaperII.MagneticField.NormalForms.NfDefs
import Ising.PaperII.MagneticField.NormalForms.Dense

/-!
# Stage ExAM: expansion of the entries of `A_L⁻¹` in slot sums

One expansion step `exAM_ssStep` replaces the first factor of a slot sum, when it is an entry
of `A_L⁻¹`, by all its chains (equations `field:dense-inverse` and `field:rank-one`, in the form
`exAM_entry_expand`), and otherwise moves it to the end of the factor list. This file proves
that a step preserves well-formedness (`exAM_ssStep_WF`) and the value (`exAM_ssStep_val`),
that the full expansion `exAM_ssExpand` does so too (`exAM_ssExpand_WF`, `exAM_ssExpand_val`),
and that no entry of `A_L⁻¹` remains after the full expansion (`exAM_ssExpand_kind`).

The fibre of the slot sum `exAM_ssIns T φ rest a c` consists of the points `Fin.append x w`
with `x` in the fibre of `T` and `w ∈ {0, …, 2n+4}^{6a}` satisfying the lexicographic
conditions; the maps `exAM_xp_enc` (cells to their representatives) and `exAM_xp_dec` identify
these `w` with the insertion configurations `exAM_insSet (2n + 5) a`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Coding of insertion configurations -/

/-- The six natural coordinates of a pair of cells: the representatives of the first cell at
the indices `exAM_c1`, those of the second cell at the indices `exAM_c2`. -/
def exAM_xp_enc6 {L : ℕ} (u : InfraSite L × InfraSite L) (c : Fin 6) : ℕ :=
  if h : (c : ℕ) < 3 then (u.1 ⟨c, h⟩).val else (u.2 ⟨c - 3, by omega⟩).val

/-- The natural coordinates `w ∈ ℕ^{6a}` of a configuration of `a` insertions: the
representatives in `{0, …, L-1}` of the row and column cells. -/
def exAM_xp_enc (L a : ℕ) (z : Fin a → InfraSite L × InfraSite L) : Fin (a * 6) → ℕ :=
  fun k ↦ exAM_xp_enc6 (z (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

/-- The configuration of `a` insertions with natural coordinates `w ∈ ℕ^{6a}` (reduced modulo
`L`). -/
def exAM_xp_dec (L a : ℕ) (w : Fin (a * 6) → ℕ) : Fin a → InfraSite L × InfraSite L :=
  fun j ↦ (fun i ↦ ((w (finProdFinEquiv (j, exAM_c1 i)) : ℕ) : ZMod L),
    fun i ↦ ((w (finProdFinEquiv (j, exAM_c2 i)) : ℕ) : ZMod L))

/-- The coordinates of the first cell. -/
theorem exAM_xp_enc6_c1 {L : ℕ} (u : InfraSite L × InfraSite L) (i : Fin 3) :
    exAM_xp_enc6 u (exAM_c1 i) = (u.1 i).val := by
  have h : ((exAM_c1 i : Fin 6) : ℕ) < 3 := i.2
  simp only [exAM_xp_enc6, h, ↓reduceDIte]
  rfl

/-- The coordinates of the second cell. -/
theorem exAM_xp_enc6_c2 {L : ℕ} (u : InfraSite L × InfraSite L) (i : Fin 3) :
    exAM_xp_enc6 u (exAM_c2 i) = (u.2 i).val := by
  have h : ¬ ((exAM_c2 i : Fin 6) : ℕ) < 3 := by simp [exAM_c2]
  simp only [exAM_xp_enc6, h, ↓reduceDIte]
  congr 2

/-- Coordinate `c` of insertion `j` of the coding. -/
theorem exAM_xp_enc_apply (L a : ℕ) (z : Fin a → InfraSite L × InfraSite L) (j : Fin a)
    (c : Fin 6) : exAM_xp_enc L a z (finProdFinEquiv (j, c)) = exAM_xp_enc6 (z j) c := by
  simp only [exAM_xp_enc, Equiv.symm_apply_apply]

/-- The coordinates of a coding are representatives in `{0, …, L-1}`. -/
theorem exAM_xp_enc_lt (L a : ℕ) [NeZero L] (z : Fin a → InfraSite L × InfraSite L)
    (k : Fin (a * 6)) : exAM_xp_enc L a z k < L := by
  unfold exAM_xp_enc exAM_xp_enc6
  split_ifs
  · exact ZMod.val_lt _
  · exact ZMod.val_lt _

/-- Decoding the coding of a configuration gives the configuration back. -/
theorem exAM_xp_dec_enc (L a : ℕ) [NeZero L] (z : Fin a → InfraSite L × InfraSite L) :
    exAM_xp_dec L a (exAM_xp_enc L a z) = z := by
  funext j
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [exAM_xp_dec, exAM_xp_enc_apply, exAM_xp_enc6_c1, ZMod.natCast_zmod_val]
  · simp only [exAM_xp_dec, exAM_xp_enc_apply, exAM_xp_enc6_c2, ZMod.natCast_zmod_val]

/-- Coding the decoding of coordinates in `{0, …, L-1}` gives the coordinates back. -/
theorem exAM_xp_enc_dec (L a : ℕ) [NeZero L] (w : Fin (a * 6) → ℕ) (hw : ∀ k, w k < L) :
    exAM_xp_enc L a (exAM_xp_dec L a w) = w := by
  funext k
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [exAM_xp_enc_apply]
  unfold exAM_xp_enc6
  split_ifs with h
  · have hc : exAM_c1 ⟨c, h⟩ = c := Fin.ext rfl
    simp only [exAM_xp_dec, hc]
    exact ZMod.val_natCast_of_lt (hw _)
  · have hc : exAM_c2 ⟨c - 3, by omega⟩ = c := Fin.ext (by simp [exAM_c2]; omega)
    simp only [exAM_xp_dec, hc]
    exact ZMod.val_natCast_of_lt (hw _)

/-- For coordinates in `{0, …, L-1}`, the lexicographic comparison of the column cell and the
row cell of insertion `j` is the comparison of the cell keys of the decoded configuration. -/
theorem exAM_xp_cellLt_iff (L a : ℕ) [NeZero L] (w : Fin (a * 6) → ℕ) (hw : ∀ k, w k < L)
    (j : Fin a) :
    exAM_cellLt (fun i ↦ (w (finProdFinEquiv (j, exAM_c2 i)) : ℤ))
        (fun i ↦ (w (finProdFinEquiv (j, exAM_c1 i)) : ℤ)) ↔
      exAL_ckey L (exAM_xp_dec L a w j).2 < exAL_ckey L (exAM_xp_dec L a w j).1 := by
  rw [exAL_ckey_lt_iff_lex]
  simp only [exAM_cellLt, exAM_xp_dec, ZMod.val_natCast_of_lt (hw _), Nat.cast_lt, Nat.cast_inj]

/-! ### Evaluation of the forms and relations of the insertions -/

/-- The torus cell of cell forms pulled back along `cubAN_embL`, at `(n, Fin.append x₁ x₂)`, is
the torus cell of the original forms at `(n, x₁)`. -/
theorem exAM_xp_site_embL {s₁ s₂ : ℕ} (n : ℕ) (f : Fin 3 → cubAM_AffForm (s₁ + 1))
    (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    exAM_site n (fun i ↦ cubAM_formComap (cubAN_embL s₁ s₂) (f i)) (Fin.append x₁ x₂) =
      exAM_site n f x₁ := by
  funext i
  simp only [exAM_site, cubAN_ev_comap_embL]

/-- A factor pulled back along `cubAN_embL` has at `(n, Fin.append x₁ x₂)` the value of the
original factor at `(n, x₁)`. -/
theorem exAM_xp_facVal_embL {s₁ s₂ : ℕ} (p n : ℕ) (φ : exAM_Fac s₁) (x₁ : Fin s₁ → ℕ)
    (x₂ : Fin s₂ → ℕ) :
    exAM_facVal p n (exAM_facComap (cubAN_embL s₁ s₂) φ) (Fin.append x₁ x₂) =
      exAM_facVal p n φ x₁ := by
  rcases φ with ⟨k, lab, src, dst⟩
  cases k <;> simp only [exAM_facVal, exAM_facComap, exAM_xp_site_embL]

/-- The coordinate form of coordinate `c` of insertion `j` evaluates at `(n, Fin.append x w)`
to the coordinate `w_{(j, c)}`. -/
theorem exAM_xp_ev_insX (s a : ℕ) (j : Fin a) (c : Fin 6) (n : ℕ) (x : Fin s → ℕ)
    (w : Fin (a * 6) → ℕ) :
    cubAN_ev (exAM_insX s a j c) n (Fin.append x w) = (w (finProdFinEquiv (j, c)) : ℤ) := by
  rw [exAM_insX, cubAN_ev_form, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right, Pi.single_apply]

/-- `exAM_relCLt` expresses the lexicographic order of the cells. -/
theorem exAM_xp_holds_relCLt {d : ℕ} (c c' : Fin 3 → cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_Holds (exAM_relCLt c c') x ↔
      exAM_cellLt (fun i ↦ cubAM_formEval (c i) x) (fun i ↦ cubAM_formEval (c' i) x) := by
  simp only [exAM_relCLt, exAM_cellLt, cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq]

/-- The relation of `a` insertions at `(n, Fin.append x w)`: every coordinate of `w` is at most
`2n + 4` and in each insertion the column cell precedes the row cell lexicographically. -/
theorem exAM_xp_holds_insRel (s a n : ℕ) (x : Fin s → ℕ) (w : Fin (a * 6) → ℕ) :
    cubAM_Holds (exAM_insRel s a) (Fin.cons n (Fin.append x w)) ↔
      (∀ k, w k ≤ 2 * n + 4) ∧
        ∀ j, exAM_cellLt (fun i ↦ (w (finProdFinEquiv (j, exAM_c2 i)) : ℤ))
          (fun i ↦ (w (finProdFinEquiv (j, exAM_c1 i)) : ℤ)) := by
  have h1 : ∀ (j : Fin a) (c : Fin 6),
      cubAM_formEval (exAM_insX s a j c) (Fin.cons n (Fin.append x w)) =
        (w (finProdFinEquiv (j, c)) : ℤ) := fun j c ↦ exAM_xp_ev_insX s a j c n x w
  have h2 : cubAM_formEval (cubAN_fN2 (s := s + a * 6) 4) (Fin.cons n (Fin.append x w)) =
      4 + 2 * (n : ℤ) := cubAN_ev_fN2 4 n (Fin.append x w)
  simp only [exAM_insRel, cubAM_Holds, cubAN_holds_relFin, cubAN_holds_relLe,
    exAM_xp_holds_relCLt, h1, h2]
  refine and_congr ⟨fun h k ↦ ?_, fun h j c ↦ ?_⟩ Iff.rfl
  · obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective k
    have := h j c
    omega
  · have := h (finProdFinEquiv (j, c))
    omega

/-- The relation of the slot sum `exAM_ssIns T φ rest a c` at `(n, Fin.append x w)`: the
relation of `T` at `(n, x)` and the relation of the insertions. -/
theorem exAM_xp_holds_ins {p : ℕ} (T : exAM_SS p) (φ : exAM_Fac T.s) (rest : List (exAM_Fac T.s))
    (a : ℕ) (c : Finset (Fin (a + 1))) (n : ℕ) (x : Fin T.s → ℕ) (w : Fin (a * 6) → ℕ) :
    cubAM_Holds (exAM_ssIns T φ rest a c).rel (Fin.cons n (Fin.append x w)) ↔
      cubAM_Holds T.rel (Fin.cons n x) ∧ (∀ k, w k ≤ 2 * n + 4) ∧
        ∀ j, exAM_cellLt (fun i ↦ (w (finProdFinEquiv (j, exAM_c2 i)) : ℤ))
          (fun i ↦ (w (finProdFinEquiv (j, exAM_c1 i)) : ℤ)) := by
  have h1 := cubAM_holds_relComap (cubAN_embL T.s (a * 6)) T.rel (Fin.cons n (Fin.append x w))
  rw [cubAN_cons_append_embL] at h1
  exact and_congr h1 (exAM_xp_holds_insRel T.s a n x w)

/-- Every tuple on `Fin (s₁ + s₂)` is a concatenation. -/
theorem exAM_xp_exists_append {s₁ s₂ : ℕ} (y : Fin (s₁ + s₂) → ℕ) :
    ∃ (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ), y = Fin.append x₁ x₂ :=
  ⟨fun i ↦ y (Fin.castAdd s₂ i), fun i ↦ y (Fin.natAdd s₁ i), Fin.append_castAdd_natAdd.symm⟩

/-! ### The endpoints of the links -/

/-- The row vertex of link `j`, at the coding of a configuration `z`, is the row vertex of link
`j` of the chain through `z`. -/
theorem exAM_xp_linkSrc_vtx {s : ℕ} (φ : exAM_Fac s) (a n : ℕ) (x : Fin s → ℕ)
    (z : Fin a → InfraSite (2 * n + 5) × InfraSite (2 * n + 5)) (j : Fin (a + 1)) :
    exAL_cell (2 * n + 5)
        (exAM_site n (exAM_linkSrc φ a j).1 (Fin.append x (exAM_xp_enc (2 * n + 5) a z)))
        (exAM_linkSrc φ a j).2 =
      exAM_chainSrc (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1) z j := by
  cases j using Fin.cases with
  | zero =>
    simp only [exAM_linkSrc, Fin.val_zero, ↓reduceDIte, exAM_chainSrc, Fin.cons_zero,
      exAM_xp_site_embL]
  | succ k =>
    have hk : ¬ ((k.succ : Fin (a + 1)) : ℕ) = 0 := by simp
    have hk' : ∀ h, (⟨((k.succ : Fin (a + 1)) : ℕ) - 1, h⟩ : Fin a) = k :=
      fun h ↦ Fin.ext (by simp)
    simp only [exAM_linkSrc, hk, ↓reduceDIte, exAM_chainSrc, Fin.cons_succ, hk']
    congr 1
    funext i
    simp only [exAM_site, exAM_xp_ev_insX, exAM_xp_enc_apply, exAM_xp_enc6_c2, Int.cast_natCast,
      ZMod.natCast_zmod_val]

/-- The column vertex of link `j`, at the coding of a configuration `z`, is the column vertex
of link `j` of the chain through `z`. -/
theorem exAM_xp_linkDst_vtx {s : ℕ} (φ : exAM_Fac s) (a n : ℕ) (x : Fin s → ℕ)
    (z : Fin a → InfraSite (2 * n + 5) × InfraSite (2 * n + 5)) (j : Fin (a + 1)) :
    exAL_cell (2 * n + 5)
        (exAM_site n (exAM_linkDst φ a j).1 (Fin.append x (exAM_xp_enc (2 * n + 5) a z)))
        (exAM_linkDst φ a j).2 =
      exAM_chainDst (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) z j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [exAM_linkDst, Fin.val_last, ↓reduceDIte, exAM_chainDst, Fin.snoc_last,
      exAM_xp_site_embL]
  | cast k =>
    have hk : ¬ ((k.castSucc : Fin (a + 1)) : ℕ) = a := by
      have := k.2
      simp only [Fin.val_castSucc]
      omega
    have hk' : ∀ h, (⟨((k.castSucc : Fin (a + 1)) : ℕ), h⟩ : Fin a) = k := fun h ↦ Fin.ext rfl
    simp only [exAM_linkDst, hk, ↓reduceDIte, exAM_chainDst, Fin.snoc_castSucc, hk']
    congr 1
    funext i
    simp only [exAM_site, exAM_xp_ev_insX, exAM_xp_enc_apply, exAM_xp_enc6_c1, Int.cast_natCast,
      ZMod.natCast_zmod_val]

/-- The product of the factors of link `j`, at the coding of a configuration `z`, is the link
`j` of the chain through `z`: an entry of `B_L⁻¹`, or the rank-one term `a_{αs} a_{sβ}`. -/
theorem exAM_xp_linkFacs_prod {s : ℕ} (p : ℕ) (φ : exAM_Fac s) (a n : ℕ)
    (c : Finset (Fin (a + 1))) (x : Fin s → ℕ)
    (z : Fin a → InfraSite (2 * n + 5) × InfraSite (2 * n + 5)) (j : Fin (a + 1)) :
    ((exAM_linkFacs φ a c j).map fun ψ ↦
        exAM_facVal p n ψ (Fin.append x (exAM_xp_enc (2 * n + 5) a z))).prod =
      exAM_link p (2 * n + 5) (decide (j ∈ c))
        (exAM_chainSrc (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1) z j)
        (exAM_chainDst (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) z j) := by
  have hs := exAM_xp_linkSrc_vtx φ a n x z j
  have hd := exAM_xp_linkDst_vtx φ a n x z j
  by_cases hj : j ∈ c
  · have hs' := congrArg exAL_label hs
    have hd' := congrArg exAL_label hd
    rw [exAL_label_cell] at hs' hd'
    simp only [exAM_linkFacs, hj, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, exAM_facVal, exAM_link, decide_true, hs', hd']
  · simp only [exAM_linkFacs, hj, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, exAM_facVal, exAM_link, decide_false, Bool.false_eq_true, hs, hd]

/-- The product of the values over a `flatMap` is the product of the products. -/
theorem exAM_xp_prod_flatMap {α β M : Type*} [CommMonoid M] (l : List α) (g : α → List β)
    (f : β → M) :
    ((l.flatMap g).map f).prod = (l.map fun i ↦ ((g i).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-! ### The slot sum of a chain -/

/-- The summand of `exAM_ssIns T φ rest a c` at the coding of a configuration `z`: the summand
of `T` without the factor `φ`, times the chain through `z`. -/
theorem exAM_xp_ssTerm_ins {p : ℕ} (T : exAM_SS p) (φ : exAM_Fac T.s)
    (rest : List (exAM_Fac T.s)) (a : ℕ) (c : Finset (Fin (a + 1))) (n : ℕ) (x : Fin T.s → ℕ)
    (z : Fin a → InfraSite (2 * n + 5) × InfraSite (2 * n + 5)) :
    exAM_ssTerm (exAM_ssIns T φ rest a c) n (Fin.append x (exAM_xp_enc (2 * n + 5) a z)) =
      MvPowerSeries.C T.coef * MvPowerSeries.X 0 ^ T.pv * MvPowerSeries.X 1 ^ T.pq *
          (rest.map fun ψ ↦ exAM_facVal p n ψ x).prod *
        (MvPowerSeries.C ((2 : ZMod (2 ^ p)) ^ a * (-1) ^ c.card) *
          MvPowerSeries.X 1 ^ (a + c.card) *
          ∏ j : Fin (a + 1), exAM_link p (2 * n + 5) (decide (j ∈ c))
            (exAM_chainSrc (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1) z j)
            (exAM_chainDst (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) z j)) := by
  have h1 : ((rest.map (exAM_facComap (cubAN_embL T.s (a * 6)))).map fun ψ ↦
      exAM_facVal p n ψ (Fin.append x (exAM_xp_enc (2 * n + 5) a z))).prod =
      (rest.map fun ψ ↦ exAM_facVal p n ψ x).prod := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun ψ _ ↦ exAM_xp_facVal_embL p n ψ x _
  have h2 : ((((List.finRange (a + 1)).flatMap (exAM_linkFacs φ a c))).map fun ψ ↦
      exAM_facVal p n ψ (Fin.append x (exAM_xp_enc (2 * n + 5) a z))).prod =
      ∏ j : Fin (a + 1), exAM_link p (2 * n + 5) (decide (j ∈ c))
        (exAM_chainSrc (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1) z j)
        (exAM_chainDst (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) z j) := by
    rw [exAM_xp_prod_flatMap, Fin.prod_univ_def]
    congr 1
    exact List.map_congr_left fun j _ ↦ exAM_xp_linkFacs_prod p φ a n c x z j
  unfold exAM_ssTerm
  simp only [exAM_ssIns]
  rw [List.map_append, List.prod_append, h1, h2, map_mul, map_mul, map_mul, pow_add, pow_add,
    pow_add]
  ring

/-- On the fibre of `exAM_ssIns T φ rest a c`, every variable is at most `2n + 4`, provided this
holds on the fibre of `T`. -/
theorem exAM_xp_ins_bound {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (φ : exAM_Fac T.s)
    (rest : List (exAM_Fac T.s)) (a : ℕ) (c : Finset (Fin (a + 1))) (n : ℕ)
    (y : Fin (T.s + a * 6) → ℕ)
    (hy : cubAM_Holds (exAM_ssIns T φ rest a c).rel (Fin.cons n y)) : ∀ i, y i ≤ 2 * n + 4 := by
  obtain ⟨x, w, rfl⟩ := exAM_xp_exists_append y
  obtain ⟨hx, hw, -⟩ := (exAM_xp_holds_ins T φ rest a c n x w).1 hy
  intro i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simpa only [Fin.append_left] using (hT n x hx).1 i
  · simpa only [Fin.append_right] using hw i

/-- The slot sum `exAM_ssIns T φ rest a c` is well formed when `T` is and `φ` and the factors
`rest` are factors of `T`. -/
theorem exAM_xp_ins_WF {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (φ : exAM_Fac T.s)
    (rest : List (exAM_Fac T.s)) (hφ : φ ∈ T.fac) (hrest : ∀ ψ ∈ rest, ψ ∈ T.fac) (a : ℕ)
    (c : Finset (Fin (a + 1))) : exAM_ssWF (exAM_ssIns T φ rest a c) := by
  intro n y hy
  refine ⟨exAM_xp_ins_bound T hT φ rest a c n y hy, ?_⟩
  obtain ⟨x, w, rfl⟩ := exAM_xp_exists_append (s₁ := T.s) (s₂ := a * 6) y
  obtain ⟨hx, hw, -⟩ := (exAM_xp_holds_ins T φ rest a c n x w).1 hy
  obtain ⟨-, hfac⟩ := hT n x hx
  -- bounds of the pulled-back forms and of the insertion coordinates
  have hcomap : ∀ ψ ∈ T.fac, ∀ i,
      (0 ≤ cubAN_ev (cubAM_formComap (cubAN_embL T.s (a * 6)) (ψ.src i)) n (Fin.append x w) ∧
        cubAN_ev (cubAM_formComap (cubAN_embL T.s (a * 6)) (ψ.src i)) n (Fin.append x w) ≤
          2 * n + 4) ∧
      (0 ≤ cubAN_ev (cubAM_formComap (cubAN_embL T.s (a * 6)) (ψ.dst i)) n (Fin.append x w) ∧
        cubAN_ev (cubAM_formComap (cubAN_embL T.s (a * 6)) (ψ.dst i)) n (Fin.append x w) ≤
          2 * n + 4) := by
    intro ψ hψ i
    rw [cubAN_ev_comap_embL, cubAN_ev_comap_embL]
    exact hfac ψ hψ i
  have hins : ∀ (j : Fin a) (d : Fin 6),
      0 ≤ cubAN_ev (exAM_insX T.s a j d) n (Fin.append x w) ∧
        cubAN_ev (exAM_insX T.s a j d) n (Fin.append x w) ≤ 2 * n + 4 := by
    intro j d
    rw [exAM_xp_ev_insX]
    have := hw (finProdFinEquiv (j, d))
    omega
  have hzero : ∀ i : Fin 3,
      0 ≤ cubAN_ev (exAM_zeroCell (T.s + a * 6) i) n (Fin.append x w) ∧
        cubAN_ev (exAM_zeroCell (T.s + a * 6) i) n (Fin.append x w) ≤ 2 * n + 4 := by
    intro i
    have h0 : cubAN_ev (exAM_zeroCell (T.s + a * 6) i) n (Fin.append x w) = 0 :=
      cubAM_formEval_const 0 _
    rw [h0]
    omega
  have hsrc : ∀ (j : Fin (a + 1)) (i : Fin 3),
      0 ≤ cubAN_ev ((exAM_linkSrc φ a j).1 i) n (Fin.append x w) ∧
        cubAN_ev ((exAM_linkSrc φ a j).1 i) n (Fin.append x w) ≤ 2 * n + 4 := by
    intro j i
    unfold exAM_linkSrc
    split_ifs with h
    · exact (hcomap φ hφ i).1
    · exact hins _ _
  have hdst : ∀ (j : Fin (a + 1)) (i : Fin 3),
      0 ≤ cubAN_ev ((exAM_linkDst φ a j).1 i) n (Fin.append x w) ∧
        cubAN_ev ((exAM_linkDst φ a j).1 i) n (Fin.append x w) ≤ 2 * n + 4 := by
    intro j i
    unfold exAM_linkDst
    split_ifs with h
    · exact (hcomap φ hφ i).2
    · exact hins _ _
  have hall : ∀ ψ ∈ rest.map (exAM_facComap (cubAN_embL T.s (a * 6))) ++
      (List.finRange (a + 1)).flatMap (exAM_linkFacs φ a c), ∀ i,
      (0 ≤ cubAN_ev (ψ.src i) n (Fin.append x w) ∧
        cubAN_ev (ψ.src i) n (Fin.append x w) ≤ 2 * n + 4) ∧
      (0 ≤ cubAN_ev (ψ.dst i) n (Fin.append x w) ∧
        cubAN_ev (ψ.dst i) n (Fin.append x w) ≤ 2 * n + 4) := by
    intro ψ hψ i
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hψ
    rcases hψ with ⟨ψ', hψ', rfl⟩ | ⟨j, -, hψ⟩
    · exact hcomap ψ' (hrest ψ' hψ') i
    · unfold exAM_linkFacs at hψ
      split_ifs at hψ with hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl
        · exact ⟨hzero i, hzero i⟩
        · exact ⟨hzero i, hzero i⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        subst hψ
        exact ⟨hsrc j i, hdst j i⟩
  exact hall

/-- The value of the slot sum `exAM_ssIns T φ rest a c`: the sum over the fibre of `T` and over
the insertion configurations of the summand of `T` without `φ` times the chain. -/
theorem exAM_xp_ssVal_ins {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (φ : exAM_Fac T.s)
    (rest : List (exAM_Fac T.s)) (a : ℕ) (c : Finset (Fin (a + 1))) (n : ℕ) :
    exAM_ssVal (exAM_ssIns T φ rest a c) n =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n + 5)).filter
          (fun x ↦ cubAM_Holds T.rel (Fin.cons n x)),
        ∑ z ∈ exAM_insSet (2 * n + 5) a,
          MvPowerSeries.C T.coef * MvPowerSeries.X 0 ^ T.pv * MvPowerSeries.X 1 ^ T.pq *
              (rest.map fun ψ ↦ exAM_facVal p n ψ x).prod *
            (MvPowerSeries.C ((2 : ZMod (2 ^ p)) ^ a * (-1) ^ c.card) *
              MvPowerSeries.X 1 ^ (a + c.card) *
              ∏ j : Fin (a + 1), exAM_link p (2 * n + 5) (decide (j ∈ c))
                (exAM_chainSrc (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1) z j)
                (exAM_chainDst (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) z j)) := by
  have hbox : exAM_ssVal (exAM_ssIns T φ rest a c) n =
      ∑ y ∈ (Fintype.piFinset fun _ : Fin (T.s + a * 6) ↦ range (2 * n + 5)).filter
        (fun y ↦ cubAM_Holds (exAM_ssIns T φ rest a c).rel (Fin.cons n y)),
        exAM_ssTerm (exAM_ssIns T φ rest a c) n y :=
    cubAN_finsum_eq_box _ _ _ fun y hy i ↦ by
      have := exAM_xp_ins_bound T hT φ rest a c n y hy i
      omega
  rw [hbox, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun q ↦ Fin.append q.1 (exAM_xp_enc (2 * n + 5) a q.2))
    (fun y ↦ (fun i ↦ y (Fin.castAdd (a * 6) i),
      exAM_xp_dec (2 * n + 5) a fun i ↦ y (Fin.natAdd T.s i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, z⟩ hq
    simp only [mem_product, mem_filter, Fintype.mem_piFinset, mem_range, exAM_insSet,
      mem_univ, true_and] at hq
    obtain ⟨⟨hb, hx⟩, hz⟩ := hq
    have hlt := exAM_xp_enc_lt (2 * n + 5) a z
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ mem_range.2 ?_,
      (exAM_xp_holds_ins T φ rest a c n x _).2 ⟨hx, fun k ↦ ?_, fun j ↦ ?_⟩⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · simpa only [Fin.append_left] using hb i
      · simpa only [Fin.append_right] using hlt i
    · exact Nat.lt_succ_iff.1 (hlt k)
    · rw [exAM_xp_cellLt_iff _ _ _ hlt, exAM_xp_dec_enc]
      exact hz j
  · intro y hy
    obtain ⟨x, w, rfl⟩ := exAM_xp_exists_append (s₁ := T.s) (s₂ := a * 6) y
    obtain ⟨hb, hy⟩ := mem_filter.1 hy
    have hb := Fintype.mem_piFinset.1 hb
    obtain ⟨hx, hw, hlex⟩ := (exAM_xp_holds_ins T φ rest a c n x w).1 hy
    have e₁ : (fun i ↦ Fin.append x w (Fin.castAdd (a * 6) i)) = x :=
      funext fun i ↦ Fin.append_left x w i
    have e₂ : (fun i ↦ Fin.append x w (Fin.natAdd T.s i)) = w :=
      funext fun i ↦ Fin.append_right x w i
    have hlt : ∀ k, w k < 2 * n + 5 := fun k ↦ by
      have := hw k
      omega
    rw [e₁, e₂]
    refine mem_product.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, hx⟩, ?_⟩
    · simpa only [Fin.append_left] using hb (Fin.castAdd (a * 6) i)
    · simp only [exAM_insSet, mem_filter, mem_univ, true_and]
      exact fun j ↦ (exAM_xp_cellLt_iff _ _ _ hlt j).1 (hlex j)
  · rintro ⟨x, z⟩ _
    have e₁ : (fun i ↦ Fin.append x (exAM_xp_enc (2 * n + 5) a z) (Fin.castAdd (a * 6) i)) =
        x := funext fun i ↦ Fin.append_left x _ i
    have e₂ : (fun i ↦ Fin.append x (exAM_xp_enc (2 * n + 5) a z) (Fin.natAdd T.s i)) =
        exAM_xp_enc (2 * n + 5) a z := funext fun i ↦ Fin.append_right x _ i
    simp only [e₁, e₂, exAM_xp_dec_enc]
  · intro y hy
    obtain ⟨x, w, rfl⟩ := exAM_xp_exists_append (s₁ := T.s) (s₂ := a * 6) y
    obtain ⟨-, hy⟩ := mem_filter.1 hy
    obtain ⟨-, hw, -⟩ := (exAM_xp_holds_ins T φ rest a c n x w).1 hy
    have e₁ : (fun i ↦ Fin.append x w (Fin.castAdd (a * 6) i)) = x :=
      funext fun i ↦ Fin.append_left x w i
    have e₂ : (fun i ↦ Fin.append x w (Fin.natAdd T.s i)) = w :=
      funext fun i ↦ Fin.append_right x w i
    have hlt : ∀ k, w k < 2 * n + 5 := fun k ↦ by
      have := hw k
      omega
    show Fin.append (fun i ↦ Fin.append x w (Fin.castAdd (a * 6) i))
      (exAM_xp_enc (2 * n + 5) a (exAM_xp_dec (2 * n + 5) a fun i ↦
        Fin.append x w (Fin.natAdd T.s i))) = Fin.append x w
    rw [e₁, e₂, exAM_xp_enc_dec _ _ _ hlt]
  · rintro ⟨x, z⟩ _
    exact (exAM_xp_ssTerm_ins T φ rest a c n x z).symm

/-- The value of a well-formed slot sum is the finite sum over the box `{0, …, 2n+4}^s`. -/
theorem exAM_xp_ssVal_eq_sum {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (n : ℕ) :
    exAM_ssVal T n = ∑ x ∈ (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n + 5)).filter
      (fun x ↦ cubAM_Holds T.rel (Fin.cons n x)), exAM_ssTerm T n x := by
  rw [exAM_ssVal]
  exact cubAN_finsum_eq_box _ _ _ fun x hx i ↦ by have := (hT n x hx).1 i; omega

/-! ### One expansion step -/

/-- One expansion step preserves well-formedness. -/
theorem exAM_ssStep_WF (p : ℕ) {T : exAM_SS p} (hT : exAM_ssWF T) :
    ∀ T' ∈ exAM_ssStep p T, exAM_ssWF T' := by
  rcases T with ⟨s, rel, coef, pv, pq, fac⟩
  cases fac with
  | nil =>
    intro T' hT'
    simp only [exAM_ssStep, List.mem_singleton] at hT'
    exact hT' ▸ hT
  | cons φ rest =>
    intro T' hT'
    by_cases hφ : φ.kind = .full
    · simp only [exAM_ssStep, hφ, ↓reduceIte, List.mem_map] at hT'
      obtain ⟨ac, -, hac⟩ := hT'
      exact hac ▸ exAM_xp_ins_WF _ hT φ rest List.mem_cons_self
        (fun ψ hψ ↦ List.mem_cons_of_mem _ hψ) ac.1 ac.2
    · simp only [exAM_ssStep, hφ, ↓reduceIte, List.mem_singleton] at hT'
      subst hT'
      intro n x hx
      obtain ⟨hb, hfac⟩ := hT n x hx
      refine ⟨hb, fun ψ hψ ↦ hfac ψ ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hψ
      rcases hψ with hψ | hψ
      · exact List.mem_cons_of_mem _ hψ
      · rw [hψ]
        exact List.mem_cons_self

/-- One expansion step preserves the value: an entry of `A_L⁻¹` is the sum of its chains
(equations `field:dense-inverse` and `field:rank-one`), with a fixed number of terms and
intermediate coordinates at the chosen precision (tex l.4089). -/
theorem exAM_ssStep_val (p : ℕ) {T : exAM_SS p} (hT : exAM_ssWF T) (n : ℕ) :
    exAM_famVal (exAM_ssStep p T) n = exAM_ssVal T n := by
  rcases T with ⟨s, rel, coef, pv, pq, fac⟩
  cases fac with
  | nil => simp [exAM_ssStep, exAM_famVal]
  | cons φ rest =>
    by_cases hφ : φ.kind = .full
    · simp only [exAM_ssStep, hφ, ↓reduceIte, exAM_famVal, List.map_map]
      rw [Finset.sum_map_toList]
      simp only [Function.comp_apply]
      rw [Finset.sum_congr rfl fun ac _ ↦ exAM_xp_ssVal_ins _ hT φ rest ac.1 ac.2 n,
        Finset.sum_comm, exAM_xp_ssVal_eq_sum _ hT]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hE := exAM_entry_expand p (2 * n + 5)
        (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1)
        (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2)
      have hterm : exAM_ssTerm ⟨s, rel, coef, pv, pq, φ :: rest⟩ n x =
          MvPowerSeries.C coef * MvPowerSeries.X 0 ^ pv * MvPowerSeries.X 1 ^ pq *
              (rest.map fun ψ ↦ exAM_facVal p n ψ x).prod *
            (exAL_Ap p (2 * n + 5))⁻¹ (exAL_cell (2 * n + 5) (exAM_site n φ.src x) φ.lab.1)
              (exAL_cell (2 * n + 5) (exAM_site n φ.dst x) φ.lab.2) := by
        simp only [exAM_ssTerm, List.map_cons, List.prod_cons, exAM_facVal, hφ]
        ring
      rw [hterm, hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ac _ ↦ ?_
      rw [Finset.mul_sum]
    · simp only [exAM_ssStep, hφ, ↓reduceIte, exAM_famVal, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, exAM_ssVal]
      refine finsum_mem_congr rfl fun x _ ↦ ?_
      simp only [exAM_ssTerm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      ring

/-! ### The full expansion -/

/-- The value of a `flatMap` of lists of slot sums is the sum of the values of the lists. -/
theorem exAM_xp_famVal_flatMap {p : ℕ} {α : Type*} (l : List α) (g : α → List (exAM_SS p))
    (n : ℕ) : exAM_famVal (l.flatMap g) n = (l.map fun a ↦ exAM_famVal (g a) n).sum := by
  induction l with
  | nil => simp [exAM_famVal]
  | cons a l ih =>
    simp only [exAM_famVal] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Iterated expansion steps preserve well-formedness. -/
theorem exAM_xp_iter_WF (p : ℕ) (k : ℕ) (F : List (exAM_SS p)) (hF : ∀ T ∈ F, exAM_ssWF T) :
    ∀ T' ∈ (fun F : List (exAM_SS p) ↦ F.flatMap (exAM_ssStep p))^[k] F, exAM_ssWF T' := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ fun T' hT' ↦ ?_
    obtain ⟨T, hT, hT'⟩ := List.mem_flatMap.1 hT'
    exact exAM_ssStep_WF p (hF T hT) T' hT'

/-- Iterated expansion steps preserve the value of a list of well-formed slot sums. -/
theorem exAM_xp_iter_val (p : ℕ) (k : ℕ) (F : List (exAM_SS p)) (hF : ∀ T ∈ F, exAM_ssWF T)
    (n : ℕ) :
    exAM_famVal ((fun F : List (exAM_SS p) ↦ F.flatMap (exAM_ssStep p))^[k] F) n =
      exAM_famVal F n := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    · rw [exAM_xp_famVal_flatMap, exAM_famVal]
      congr 1
      exact List.map_congr_left fun T hT ↦ exAM_ssStep_val p (hF T hT) n
    · intro T' hT'
      obtain ⟨T, hT, hT'⟩ := List.mem_flatMap.1 hT'
      exact exAM_ssStep_WF p (hF T hT) T' hT'

/-- The full expansion preserves well-formedness. -/
theorem exAM_ssExpand_WF (p : ℕ) {T : exAM_SS p} (hT : exAM_ssWF T) :
    ∀ T' ∈ exAM_ssExpand p T, exAM_ssWF T' :=
  exAM_xp_iter_WF p _ [T] fun T' hT' ↦ by
    rw [List.mem_singleton] at hT'
    exact hT' ▸ hT

/-- The full expansion preserves the value. -/
theorem exAM_ssExpand_val (p : ℕ) {T : exAM_SS p} (hT : exAM_ssWF T) (n : ℕ) :
    exAM_famVal (exAM_ssExpand p T) n = exAM_ssVal T n := by
  have h := exAM_xp_iter_val p T.fac.length [T] (fun T' hT' ↦ by
    rw [List.mem_singleton] at hT'
    exact hT' ▸ hT) n
  rw [exAM_ssExpand, h]
  simp [exAM_famVal]

/-! ### No entry of `A_L⁻¹` remains -/

/-- The invariant of the expansion: the factor list is a list of `m` factors (not yet treated)
followed by factors that are not entries of `A_L⁻¹`. -/
def exAM_xp_inv {p : ℕ} (m : ℕ) (T : exAM_SS p) : Prop :=
  ∃ l₁ l₂ : List (exAM_Fac T.s), T.fac = l₁ ++ l₂ ∧ l₁.length = m ∧
    ∀ φ ∈ l₂, φ.kind ≠ .full

/-- The factors of a link are not entries of `A_L⁻¹`. -/
theorem exAM_xp_linkFacs_kind {s : ℕ} (φ : exAM_Fac s) (a : ℕ) (c : Finset (Fin (a + 1)))
    (j : Fin (a + 1)) : ∀ ψ ∈ exAM_linkFacs φ a c j, ψ.kind ≠ .full := by
  intro ψ hψ
  unfold exAM_linkFacs at hψ
  split_ifs at hψ with hj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    subst hψ
    simp

/-- One expansion step treats one factor, for a slot sum given by its fields with the factor
list `l₁ ++ l₂`, where `l₁` has `m + 1` factors and `l₂` contains no entry of `A_L⁻¹`. -/
theorem exAM_xp_inv_step_mk (p m s : ℕ) (rel : cubAM_AffRel (s + 1)) (coef : ZMod (2 ^ p))
    (pv pq : ℕ) (l₁ l₂ : List (exAM_Fac s)) (hlen : l₁.length = m + 1)
    (hl₂ : ∀ φ ∈ l₂, φ.kind ≠ .full) :
    ∀ T' ∈ exAM_ssStep p ⟨s, rel, coef, pv, pq, l₁ ++ l₂⟩, exAM_xp_inv m T' := by
  cases l₁ with
  | nil => simp at hlen
  | cons φ l₁ =>
    have hlen' : l₁.length = m := by simpa using hlen
    intro T' hT'
    by_cases hφ : φ.kind = .full
    · simp only [exAM_ssStep, List.cons_append, hφ, ↓reduceIte, List.mem_map] at hT'
      obtain ⟨ac, -, hac⟩ := hT'
      rw [← hac]
      have e : (l₁ ++ l₂).map (exAM_facComap (cubAN_embL s (ac.1 * 6))) ++
          (List.finRange (ac.1 + 1)).flatMap (exAM_linkFacs φ ac.1 ac.2) =
          l₁.map (exAM_facComap (cubAN_embL s (ac.1 * 6))) ++
            (l₂.map (exAM_facComap (cubAN_embL s (ac.1 * 6))) ++
              (List.finRange (ac.1 + 1)).flatMap (exAM_linkFacs φ ac.1 ac.2)) := by
        rw [List.map_append, List.append_assoc]
      have h2 : ∀ ψ ∈ l₂.map (exAM_facComap (cubAN_embL s (ac.1 * 6))) ++
          (List.finRange (ac.1 + 1)).flatMap (exAM_linkFacs φ ac.1 ac.2),
          ψ.kind ≠ .full := by
        intro ψ hψ
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hψ
        rcases hψ with ⟨ψ', hψ', rfl⟩ | ⟨j, -, hψ⟩
        · exact hl₂ ψ' hψ'
        · exact exAM_xp_linkFacs_kind φ ac.1 ac.2 j ψ hψ
      have h1 : (l₁.map (exAM_facComap (cubAN_embL s (ac.1 * 6)))).length = m := by
        rw [List.length_map, hlen']
      exact ⟨_, _, e, h1, h2⟩
    · simp only [exAM_ssStep, List.cons_append, hφ, ↓reduceIte, List.mem_singleton] at hT'
      rw [hT']
      have h2 : ∀ ψ ∈ l₂ ++ [φ], ψ.kind ≠ .full := by
        intro ψ hψ
        simp only [List.mem_append, List.mem_singleton] at hψ
        rcases hψ with hψ | rfl
        · exact hl₂ ψ hψ
        · exact hφ
      exact ⟨l₁, l₂ ++ [φ], List.append_assoc l₁ l₂ [φ], hlen', h2⟩

/-- One expansion step treats one factor: the invariant with `m + 1` untreated factors gives
the invariant with `m` untreated factors for every member of the step. -/
theorem exAM_xp_inv_step (p m : ℕ) {T : exAM_SS p} (hT : exAM_xp_inv (m + 1) T) :
    ∀ T' ∈ exAM_ssStep p T, exAM_xp_inv m T' := by
  rcases T with ⟨s, rel, coef, pv, pq, fac⟩
  obtain ⟨l₁, l₂, hfac, hlen, hl₂⟩ := hT
  have hfac' : fac = l₁ ++ l₂ := hfac
  rw [hfac']
  exact exAM_xp_inv_step_mk p m s rel coef pv pq l₁ l₂ hlen hl₂

/-- After `k` iterated expansion steps of slot sums with `k` untreated factors, no untreated
factor remains. -/
theorem exAM_xp_inv_iter (p : ℕ) (k : ℕ) (F : List (exAM_SS p))
    (hF : ∀ T ∈ F, exAM_xp_inv k T) :
    ∀ T' ∈ (fun F : List (exAM_SS p) ↦ F.flatMap (exAM_ssStep p))^[k] F, exAM_xp_inv 0 T' := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ fun T' hT' ↦ ?_
    obtain ⟨T, hT, hT'⟩ := List.mem_flatMap.1 hT'
    exact exAM_xp_inv_step p k (hF T hT) T' hT'

/-- After the full expansion no entry of `A_L⁻¹` remains: every factor is an entry of `B_L⁻¹`
or an onsite entry. -/
theorem exAM_ssExpand_kind (p : ℕ) (T : exAM_SS p) :
    ∀ T' ∈ exAM_ssExpand p T, ∀ φ ∈ T'.fac, φ.kind ≠ .full := by
  intro T' hT' φ hφ
  have h := exAM_xp_inv_iter p T.fac.length [T] (fun T₀ hT₀ ↦ by
    rw [List.mem_singleton] at hT₀
    subst hT₀
    exact ⟨T₀.fac, [], by simp, rfl, by simp⟩) T' hT'
  obtain ⟨l₁, l₂, hfac, hlen, hl₂⟩ := h
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  rw [hfac, List.nil_append] at hφ
  exact hl₂ φ hφ

end Ising3D
