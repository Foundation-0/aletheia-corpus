import Ising.PaperII.Automata.NormalForms.Definitions

/-!
# Stage AN: basic lemmas on the normal-form data

Evaluation lemmas for the affine forms and relations of `CubANDefs` (slot cells, wrap
conditions, endpoint comparisons), the behaviour of the variable embeddings used by products of
Green slot sums, and the conversion of the `finsum` over a fibre into a finite box sum.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Evaluation of slot forms -/

/-- The coordinate form `x_{(a,i)}` evaluates to the coordinate `i` of the cell of slot `a`. -/
theorem cubAN_ev_cX (m : ℕ) (a : Fin m) (i : Fin 3) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAN_ev (cubAN_cX m a i) n x = cubAN_cells m x a i := by
  rw [cubAN_cX, cubAN_ev_form]
  simp [Pi.single_apply, cubAN_cells]

/-- The cell form of endpoint `b` of slot `a` evaluates to `cubAN_endCellZ`. -/
theorem cubAN_ev_cellForm (m : ℕ) (τ : cubAN_ST) (a : Fin m) (b : Fin 2) (i : Fin 3) (n : ℕ)
    (x : Fin (m * 3) → ℕ) :
    cubAN_ev (cubAN_cellForm m τ a b i) n x = cubAN_endCellZ n τ (cubAN_cells m x a) b i := by
  rw [cubAN_cellForm, cubAN_ev_form]
  simp [Pi.single_apply, cubAN_cells, cubAN_endCellZ]
  ring

/-- The form `2n + c` evaluates to `c + 2n`. -/
theorem cubAN_ev_fN2 {s : ℕ} (c : ℤ) (n : ℕ) (x : Fin s → ℕ) :
    cubAN_ev (cubAN_fN2 c) n x = c + 2 * n := by
  rw [cubAN_fN2, cubAN_ev_form]
  simp

/-- The wrap relation of slot `a` holds iff its cell satisfies the wrap condition. -/
theorem cubAN_holds_wrapRel (m : ℕ) (τ : cubAN_ST) (a : Fin m) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAM_Holds (cubAN_wrapRel m τ a) (Fin.cons n x) ↔
      cubAN_wrapOK n τ (cubAN_cells m x a) := by
  rcases τ with q | ⟨j, w⟩
  · simp [cubAN_wrapRel, cubAN_wrapOK]
  · have h1 := cubAN_ev_cX m a j n x
    have h2 := cubAN_ev_fN2 (s := m * 3) 1 n x
    have h3 := cubAN_ev_fN2 (s := m * 3) 2 n x
    unfold cubAN_ev at h1 h2 h3
    cases w
    · simp only [cubAN_wrapRel, cubAN_wrapOK, cubAN_holds_relLe, h1, h2]
      omega
    · simp only [cubAN_wrapRel, cubAN_wrapOK, cubAN_holds_relEq, h1, h3]
      omega

/-- The vertex with the cell forms of endpoint `b` of slot `a` is `cubAN_endVtx`. -/
theorem cubAN_cell_site_cellForm (m : ℕ) (τ : cubAN_ST) (a : Fin m) (b : Fin 2) (n : ℕ)
    (x : Fin (m * 3) → ℕ) :
    cubAK_cell (2 * n + 3) (cubAN_site n (cubAN_cellForm m τ a b) x) (cubAN_endLab τ b) =
      cubAN_endVtx n τ (cubAN_cells m x a) b := by
  unfold cubAN_endVtx cubAN_site
  congr 1
  funext i
  rw [cubAN_ev_cellForm]

/-- The comparison relation of two endpoints, in terms of their integer cells and labels. -/
theorem cubAN_holds_endLt (m : ℕ) (τ : Fin m → cubAN_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAM_Holds (cubAN_endLt m τ a b a' b') (Fin.cons n x) ↔
      cubAN_lexLt (cubAN_endCellZ n (τ a) (cubAN_cells m x a) b) (cubAN_endLab (τ a) b)
        (cubAN_endCellZ n (τ a') (cubAN_cells m x a') b') (cubAN_endLab (τ a') b') := by
  rw [cubAN_endLt, cubAN_holds_relVLt]
  have h : ∀ (a : Fin m) (b : Fin 2), (fun i ↦ cubAM_formEval (cubAN_cellForm m (τ a) a b i)
      (Fin.cons n x)) = cubAN_endCellZ n (τ a) (cubAN_cells m x a) b := by
    intro a b
    funext i
    exact cubAN_ev_cellForm m (τ a) a b i n x
  rw [h, h]

/-- The equality relation of two endpoints, in terms of their integer cells and labels. -/
theorem cubAN_holds_endEq (m : ℕ) (τ : Fin m → cubAN_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAM_Holds (cubAN_endEq m τ a b a' b') (Fin.cons n x) ↔
      (∀ i, cubAN_endCellZ n (τ a) (cubAN_cells m x a) b i =
        cubAN_endCellZ n (τ a') (cubAN_cells m x a') b' i) ∧
      cubAN_endLab (τ a) b = cubAN_endLab (τ a') b' := by
  rw [cubAN_endEq, cubAN_holds_relVEq]
  have h : ∀ (a : Fin m) (b : Fin 2) (i : Fin 3),
      cubAM_formEval (cubAN_cellForm m (τ a) a b i) (Fin.cons n x) =
        cubAN_endCellZ n (τ a) (cubAN_cells m x a) b i :=
    fun a b i ↦ cubAN_ev_cellForm m (τ a) a b i n x
  simp only [h]

/-! ### Variable embeddings of products -/

/-- Reading `(n, Fin.append x₁ x₂)` along `cubAN_embL` gives `(n, x₁)`. -/
theorem cubAN_cons_append_embL (s₁ s₂ n : ℕ) (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    (fun i ↦ (Fin.cons n (Fin.append x₁ x₂) : Fin (s₁ + s₂ + 1) → ℕ) (cubAN_embL s₁ s₂ i)) =
      Fin.cons n x₁ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [cubAN_embL, Fin.append_left]

/-- Reading `(n, Fin.append x₁ x₂)` along `cubAN_embR` gives `(n, x₂)`. -/
theorem cubAN_cons_append_embR (s₁ s₂ n : ℕ) (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    (fun i ↦ (Fin.cons n (Fin.append x₁ x₂) : Fin (s₁ + s₂ + 1) → ℕ) (cubAN_embR s₁ s₂ i)) =
      Fin.cons n x₂ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [cubAN_embR, Fin.append_right]

/-- A form pulled back along `cubAN_embL` evaluates at `(n, Fin.append x₁ x₂)` as at `(n, x₁)`. -/
theorem cubAN_ev_comap_embL {s₁ s₂ : ℕ} (f : cubAM_AffForm (s₁ + 1)) (n : ℕ) (x₁ : Fin s₁ → ℕ)
    (x₂ : Fin s₂ → ℕ) :
    cubAN_ev (cubAM_formComap (cubAN_embL s₁ s₂) f) n (Fin.append x₁ x₂) = cubAN_ev f n x₁ := by
  rw [cubAN_ev, cubAM_formEval_comap, cubAN_cons_append_embL, cubAN_ev]

/-- A form pulled back along `cubAN_embR` evaluates at `(n, Fin.append x₁ x₂)` as at `(n, x₂)`. -/
theorem cubAN_ev_comap_embR {s₁ s₂ : ℕ} (f : cubAM_AffForm (s₂ + 1)) (n : ℕ) (x₁ : Fin s₁ → ℕ)
    (x₂ : Fin s₂ → ℕ) :
    cubAN_ev (cubAM_formComap (cubAN_embR s₁ s₂) f) n (Fin.append x₁ x₂) = cubAN_ev f n x₂ := by
  rw [cubAN_ev, cubAM_formEval_comap, cubAN_cons_append_embR, cubAN_ev]

/-- The relation of a product holds at `(n, Fin.append x₁ x₂)` iff both relations hold. -/
theorem cubAN_holds_ssMul (T₁ T₂ : cubAN_SS) (n : ℕ) (x₁ : Fin T₁.s → ℕ) (x₂ : Fin T₂.s → ℕ) :
    cubAM_Holds (cubAN_ssMul T₁ T₂).rel (Fin.cons n (Fin.append x₁ x₂)) ↔
      cubAM_Holds T₁.rel (Fin.cons n x₁) ∧ cubAM_Holds T₂.rel (Fin.cons n x₂) := by
  have h1 := cubAM_holds_relComap (cubAN_embL T₁.s T₂.s) T₁.rel (Fin.cons n (Fin.append x₁ x₂))
  have h2 := cubAM_holds_relComap (cubAN_embR T₁.s T₂.s) T₂.rel (Fin.cons n (Fin.append x₁ x₂))
  rw [cubAN_cons_append_embL] at h1
  rw [cubAN_cons_append_embR] at h2
  exact and_congr h1 h2

/-! ### Fibre sums as box sums -/

/-- A `finsum` over a set of tuples contained in a box `{0, …, B-1}^s` is the finite box sum. -/
theorem cubAN_finsum_eq_box {s : ℕ} {M : Type*} [AddCommMonoid M] (P : (Fin s → ℕ) → Prop)
    [DecidablePred P] (f : (Fin s → ℕ) → M) (B : ℕ) (hP : ∀ x, P x → ∀ i, x i < B) :
    ∑ᶠ x ∈ {x | P x}, f x = ∑ x ∈ (Fintype.piFinset fun _ ↦ range B).filter P, f x := by
  have hset : {x : Fin s → ℕ | P x} = ↑((Fintype.piFinset fun _ ↦ range B).filter P) := by
    ext x
    simp only [Set.mem_ofPred_eq, coe_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨fun hx ↦ ⟨hP x hx, hx⟩, fun hx ↦ hx.2⟩
  rw [hset, finsum_mem_coe_finset]

/-- The value of a well-formed Green slot sum is the finite sum over the box `{0, …, 2n+2}^s`. -/
theorem cubAN_ssVal_eq_sum (T : cubAN_SS) (hT : cubAN_ssWF T) (n : ℕ) :
    cubAN_ssVal T n = ∑ x ∈ (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n + 3)).filter
      (fun x ↦ cubAM_Holds T.rel (Fin.cons n x)), cubAN_ssTerm T n x := by
  rw [cubAN_ssVal]
  exact cubAN_finsum_eq_box _ _ _ fun x hx i ↦ by have := (hT n x hx).1 i; omega

end Ising3D
