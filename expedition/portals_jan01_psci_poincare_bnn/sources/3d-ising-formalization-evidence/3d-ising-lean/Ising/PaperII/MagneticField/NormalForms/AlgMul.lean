import Ising.PaperII.MagneticField.NormalForms.NfDefs

/-!
# Stage ExAM: the multiplicative algebra of slot sums and the expansion of equation
`field:logder-correction` by weights

Slot sums (`exAM_SS p`) form a multiplicative system over `R_p⟦v, q⟧ = (ℤ/2^p)⟦v, q⟧`: the unit
`exAM_ssOne p` has value `1`, a scalar multiple `exAM_ssScale c T` has value `c · T`, and the
product `exAM_ssMul T₁ T₂` (concatenated variables, conjoined relations, concatenated factors)
has value `T₁ · T₂`, provided the factors are well formed (`exAM_ssWF`). The same identities
hold for lists of slot sums (`exAM_famVal`, `exAM_famMul`, `exAM_famProd`, `exAM_famScale`).

The key identity is the factorisation of the summand of a product at a concatenated point
`Fin.append x₁ x₂` (`exAM_am_ssTerm_mul`); the value identity then follows by transporting the
box sum over `ℕ^{s₁ + s₂}` to a sum over pairs.

The last statement `exAM_lhs_decomp` regroups the truncated expansion of `𝒟P_L/P_L` of stage
ExAL (`exAL_ld_truncate`) by the weight list of the corrections: for a fixed weight list the
sum over the corrections factorises into a product of the weight parts `exAM_ser`
(`exAM_am_regroup`, `exAM_am_factor`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Summands of products -/

/-- The torus cell of cell forms pulled back along `cubAN_embL`, at `(n, Fin.append x₁ x₂)`, is
the torus cell of the original forms at `(n, x₁)`. -/
theorem exAM_am_site_embL {s₁ s₂ : ℕ} (n : ℕ) (f : Fin 3 → cubAM_AffForm (s₁ + 1))
    (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    exAM_site n (fun i ↦ cubAM_formComap (cubAN_embL s₁ s₂) (f i)) (Fin.append x₁ x₂) =
      exAM_site n f x₁ := by
  funext i
  simp only [exAM_site, cubAN_ev_comap_embL]

/-- The torus cell of cell forms pulled back along `cubAN_embR`, at `(n, Fin.append x₁ x₂)`, is
the torus cell of the original forms at `(n, x₂)`. -/
theorem exAM_am_site_embR {s₁ s₂ : ℕ} (n : ℕ) (f : Fin 3 → cubAM_AffForm (s₂ + 1))
    (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    exAM_site n (fun i ↦ cubAM_formComap (cubAN_embR s₁ s₂) (f i)) (Fin.append x₁ x₂) =
      exAM_site n f x₂ := by
  funext i
  simp only [exAM_site, cubAN_ev_comap_embR]

/-- A factor pulled back along `cubAN_embL` has at `(n, Fin.append x₁ x₂)` the value of the
original factor at `(n, x₁)`. -/
theorem exAM_am_facVal_embL (p n : ℕ) {s₁ s₂ : ℕ} (φ : exAM_Fac s₁) (x₁ : Fin s₁ → ℕ)
    (x₂ : Fin s₂ → ℕ) :
    exAM_facVal p n (exAM_facComap (cubAN_embL s₁ s₂) φ) (Fin.append x₁ x₂) =
      exAM_facVal p n φ x₁ := by
  obtain ⟨k, lab, src, dst⟩ := φ
  cases k <;> simp only [exAM_facVal, exAM_facComap, exAM_am_site_embL]

/-- A factor pulled back along `cubAN_embR` has at `(n, Fin.append x₁ x₂)` the value of the
original factor at `(n, x₂)`. -/
theorem exAM_am_facVal_embR (p n : ℕ) {s₁ s₂ : ℕ} (φ : exAM_Fac s₂) (x₁ : Fin s₁ → ℕ)
    (x₂ : Fin s₂ → ℕ) :
    exAM_facVal p n (exAM_facComap (cubAN_embR s₁ s₂) φ) (Fin.append x₁ x₂) =
      exAM_facVal p n φ x₂ := by
  obtain ⟨k, lab, src, dst⟩ := φ
  cases k <;> simp only [exAM_facVal, exAM_facComap, exAM_am_site_embR]

/-- The summand of a product at a concatenated point is the product of the summands:
`term(T₁ T₂)(n, Fin.append x₁ x₂) = term(T₁)(n, x₁) · term(T₂)(n, x₂)`. -/
theorem exAM_am_ssTerm_mul {p : ℕ} (T₁ T₂ : exAM_SS p) (n : ℕ) (x₁ : Fin T₁.s → ℕ)
    (x₂ : Fin T₂.s → ℕ) :
    exAM_ssTerm (exAM_ssMul T₁ T₂) n (Fin.append x₁ x₂) =
      exAM_ssTerm T₁ n x₁ * exAM_ssTerm T₂ n x₂ := by
  simp only [exAM_ssTerm, exAM_ssMul, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, exAM_am_facVal_embL, exAM_am_facVal_embR, map_mul, pow_add]
  ring

/-- The relation of a product holds at `(n, Fin.append x₁ x₂)` iff both relations hold. -/
theorem exAM_am_holds_ssMul {p : ℕ} (T₁ T₂ : exAM_SS p) (n : ℕ) (x₁ : Fin T₁.s → ℕ)
    (x₂ : Fin T₂.s → ℕ) :
    cubAM_Holds (exAM_ssMul T₁ T₂).rel (Fin.cons n (Fin.append x₁ x₂)) ↔
      cubAM_Holds T₁.rel (Fin.cons n x₁) ∧ cubAM_Holds T₂.rel (Fin.cons n x₂) := by
  have h1 := cubAM_holds_relComap (cubAN_embL T₁.s T₂.s) T₁.rel (Fin.cons n (Fin.append x₁ x₂))
  have h2 := cubAM_holds_relComap (cubAN_embR T₁.s T₂.s) T₂.rel (Fin.cons n (Fin.append x₁ x₂))
  rw [cubAN_cons_append_embL] at h1
  rw [cubAN_cons_append_embR] at h2
  exact and_congr h1 h2

/-- The value of a well-formed slot sum is the finite sum over the box `{0, …, 2n+4}^s`. -/
theorem exAM_am_ssVal_eq_sum {p : ℕ} (T : exAM_SS p) (hT : exAM_ssWF T) (n : ℕ) :
    exAM_ssVal T n = ∑ x ∈ (Fintype.piFinset fun _ : Fin T.s ↦ range (2 * n + 5)).filter
      (fun x ↦ cubAM_Holds T.rel (Fin.cons n x)), exAM_ssTerm T n x := by
  rw [exAM_ssVal]
  exact cubAN_finsum_eq_box _ _ _ fun x hx i ↦ by have := (hT n x hx).1 i; omega

/-! ### The unit and scalar multiples -/

/-- The unit slot sum is well formed. -/
theorem exAM_ssWF_one (p : ℕ) : exAM_ssWF (exAM_ssOne p) := by
  intro n x _
  exact ⟨fun i ↦ i.elim0, fun φ hφ ↦ absurd hφ List.not_mem_nil⟩

/-- The unit slot sum has value `1`. -/
theorem exAM_ssVal_one (p n : ℕ) : exAM_ssVal (exAM_ssOne p) n = 1 := by
  have hset : {x : Fin (exAM_ssOne p).s → ℕ |
      cubAM_Holds (exAM_ssOne p).rel (Fin.cons n x)} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ cubAM_holds_relTrue _
  have : Unique (Fin (exAM_ssOne p).s → ℕ) := inferInstanceAs (Unique (Fin 0 → ℕ))
  rw [exAM_ssVal, hset, finsum_mem_univ, finsum_unique]
  simp [exAM_ssTerm, exAM_ssOne]

/-- A scalar multiple of a well-formed slot sum is well formed. -/
theorem exAM_ssWF_scale {p : ℕ} (c : ZMod (2 ^ p)) {T : exAM_SS p} (hT : exAM_ssWF T) :
    exAM_ssWF (exAM_ssScale c T) :=
  fun n x hx ↦ hT n x hx

/-- The summand of a scalar multiple `c T` is `c` times the summand of `T`. -/
theorem exAM_am_ssTerm_scale {p : ℕ} (c : ZMod (2 ^ p)) (T : exAM_SS p) (n : ℕ)
    (x : Fin T.s → ℕ) :
    exAM_ssTerm (exAM_ssScale c T) n x = MvPowerSeries.C c * exAM_ssTerm T n x := by
  simp only [exAM_ssTerm, exAM_ssScale, map_mul, mul_assoc]

/-- The value of a scalar multiple. -/
theorem exAM_ssVal_scale {p : ℕ} (c : ZMod (2 ^ p)) {T : exAM_SS p} (hT : exAM_ssWF T)
    (n : ℕ) : exAM_ssVal (exAM_ssScale c T) n = MvPowerSeries.C c * exAM_ssVal T n := by
  rw [exAM_am_ssVal_eq_sum _ (exAM_ssWF_scale c hT), exAM_am_ssVal_eq_sum _ hT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ exAM_am_ssTerm_scale c T n x

/-! ### Products -/

/-- The product of two well-formed slot sums is well formed. -/
theorem exAM_ssWF_mul {p : ℕ} {T₁ T₂ : exAM_SS p} (h₁ : exAM_ssWF T₁) (h₂ : exAM_ssWF T₂) :
    exAM_ssWF (exAM_ssMul T₁ T₂) := by
  intro n x hx
  obtain ⟨x₁, x₂, rfl⟩ := cubAN_am_exists_append (s₁ := T₁.s) (s₂ := T₂.s) x
  obtain ⟨hx₁, hx₂⟩ := (exAM_am_holds_ssMul T₁ T₂ n x₁ x₂).1 hx
  obtain ⟨hb₁, hc₁⟩ := h₁ n x₁ hx₁
  obtain ⟨hb₂, hc₂⟩ := h₂ n x₂ hx₂
  refine ⟨fun i ↦ ?_, fun φ hφ i ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [Fin.append_left] using hb₁ i
    · simpa only [Fin.append_right] using hb₂ i
  · rcases List.mem_append.1 hφ with h | h
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 h
      simpa only [exAM_ssMul, exAM_facComap, cubAN_ev_comap_embL] using hc₁ ψ hψ i
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 h
      simpa only [exAM_ssMul, exAM_facComap, cubAN_ev_comap_embR] using hc₂ ψ hψ i

/-- The value of a product of well-formed slot sums is the product of the values. -/
theorem exAM_ssVal_mul {p : ℕ} {T₁ T₂ : exAM_SS p} (h₁ : exAM_ssWF T₁) (h₂ : exAM_ssWF T₂)
    (n : ℕ) : exAM_ssVal (exAM_ssMul T₁ T₂) n = exAM_ssVal T₁ n * exAM_ssVal T₂ n := by
  rw [exAM_am_ssVal_eq_sum _ (exAM_ssWF_mul h₁ h₂), exAM_am_ssVal_eq_sum _ h₁,
    exAM_am_ssVal_eq_sum _ h₂, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun y ↦ Fin.append y.1 y.2)
    (fun x ↦ (fun i ↦ x (Fin.castAdd T₂.s i), fun i ↦ x (Fin.natAdd T₁.s i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hy
    simp only [mem_product, mem_filter, Fintype.mem_piFinset] at hy
    obtain ⟨⟨hb₁, hx₁⟩, hb₂, hx₂⟩ := hy
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_,
      (exAM_am_holds_ssMul T₁ T₂ n x₁ x₂).2 ⟨hx₁, hx₂⟩⟩
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [Fin.append_left] using hb₁ i
    · simpa only [Fin.append_right] using hb₂ i
  · intro x hx
    obtain ⟨x₁, x₂, rfl⟩ := cubAN_am_exists_append (s₁ := T₁.s) (s₂ := T₂.s) x
    obtain ⟨hb, hx⟩ := mem_filter.1 hx
    have hb := Fintype.mem_piFinset.1 hb
    obtain ⟨hx₁, hx₂⟩ := (exAM_am_holds_ssMul T₁ T₂ n x₁ x₂).1 hx
    have e₁ : (fun i ↦ Fin.append x₁ x₂ (Fin.castAdd T₂.s i)) = x₁ :=
      funext fun i ↦ Fin.append_left x₁ x₂ i
    have e₂ : (fun i ↦ Fin.append x₁ x₂ (Fin.natAdd T₁.s i)) = x₂ :=
      funext fun i ↦ Fin.append_right x₁ x₂ i
    rw [e₁, e₂]
    refine mem_product.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, hx₁⟩,
      mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, hx₂⟩⟩
    · simpa only [Fin.append_left] using hb (Fin.castAdd T₂.s i)
    · simpa only [Fin.append_right] using hb (Fin.natAdd T₁.s i)
  · rintro ⟨x₁, x₂⟩ _
    exact Prod.ext (funext fun i ↦ Fin.append_left x₁ x₂ i)
      (funext fun i ↦ Fin.append_right x₁ x₂ i)
  · intro x _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨x₁, x₂⟩ _
    exact (exAM_am_ssTerm_mul T₁ T₂ n x₁ x₂).symm

/-! ### Lists of slot sums -/

/-- The value of a concatenation of lists. -/
theorem exAM_famVal_append {p : ℕ} (F G : List (exAM_SS p)) (n : ℕ) :
    exAM_famVal (F ++ G) n = exAM_famVal F n + exAM_famVal G n := by
  simp only [exAM_famVal, List.map_append, List.sum_append]

/-- The value of `T :: F` is `T + F`. -/
theorem exAM_am_famVal_cons {p : ℕ} (T : exAM_SS p) (F : List (exAM_SS p)) (n : ℕ) :
    exAM_famVal (T :: F) n = exAM_ssVal T n + exAM_famVal F n := by
  simp only [exAM_famVal, List.map_cons, List.sum_cons]

/-- The value of a `flatMap`. -/
theorem exAM_famVal_flatMap {p : ℕ} {α : Type*} (l : List α) (g : α → List (exAM_SS p))
    (n : ℕ) : exAM_famVal (l.flatMap g) n = (l.map fun a ↦ exAM_famVal (g a) n).sum := by
  induction l with
  | nil => simp [exAM_famVal]
  | cons a l ih => rw [List.flatMap_cons, exAM_famVal_append, ih, List.map_cons, List.sum_cons]

/-- Products of well-formed lists are well formed. -/
theorem exAM_famWF_mul {p : ℕ} {F₁ F₂ : List (exAM_SS p)} (h₁ : ∀ T ∈ F₁, exAM_ssWF T)
    (h₂ : ∀ T ∈ F₂, exAM_ssWF T) : ∀ T ∈ exAM_famMul F₁ F₂, exAM_ssWF T := by
  intro T hT
  obtain ⟨T₁, hT₁, hT⟩ := List.mem_flatMap.1 hT
  obtain ⟨T₂, hT₂, rfl⟩ := List.mem_map.1 hT
  exact exAM_ssWF_mul (h₁ T₁ hT₁) (h₂ T₂ hT₂)

/-- The value of a product of well-formed lists. -/
theorem exAM_famVal_mul {p : ℕ} {F₁ F₂ : List (exAM_SS p)} (h₁ : ∀ T ∈ F₁, exAM_ssWF T)
    (h₂ : ∀ T ∈ F₂, exAM_ssWF T) (n : ℕ) :
    exAM_famVal (exAM_famMul F₁ F₂) n = exAM_famVal F₁ n * exAM_famVal F₂ n := by
  induction F₁ with
  | nil => simp [exAM_famMul, exAM_famVal]
  | cons T₁ F₁ ih =>
    have hT₁ := h₁ T₁ List.mem_cons_self
    have ih := ih fun T hT ↦ h₁ T (List.mem_cons_of_mem _ hT)
    have hrow : exAM_famVal (F₂.map (exAM_ssMul T₁)) n =
        exAM_ssVal T₁ n * exAM_famVal F₂ n := by
      rw [exAM_famVal, exAM_famVal, List.map_map, ← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun T₂ hT₂ ↦ exAM_ssVal_mul hT₁ (h₂ T₂ hT₂) n
    rw [exAM_famMul, List.flatMap_cons, exAM_famVal_append, hrow, ← exAM_famMul, ih,
      exAM_am_famVal_cons]
    ring

/-- Finite products of well-formed lists are well formed. -/
theorem exAM_famWF_prod {p : ℕ} (ℓ : ℕ) (F : Fin ℓ → List (exAM_SS p))
    (h : ∀ i, ∀ T ∈ F i, exAM_ssWF T) : ∀ T ∈ exAM_famProd ℓ F, exAM_ssWF T := by
  induction ℓ with
  | zero =>
    intro T hT
    rw [exAM_famProd, List.mem_singleton] at hT
    exact hT ▸ exAM_ssWF_one p
  | succ ℓ ih =>
    rw [exAM_famProd]
    exact exAM_famWF_mul (h 0) (ih (Fin.tail F) fun i ↦ h i.succ)

/-- The value of a finite product of well-formed lists. -/
theorem exAM_famVal_prod {p : ℕ} (ℓ : ℕ) (F : Fin ℓ → List (exAM_SS p))
    (h : ∀ i, ∀ T ∈ F i, exAM_ssWF T) (n : ℕ) :
    exAM_famVal (exAM_famProd ℓ F) n = ∏ i, exAM_famVal (F i) n := by
  induction ℓ with
  | zero => simp [exAM_famProd, exAM_famVal, exAM_ssVal_one]
  | succ ℓ ih =>
    rw [exAM_famProd, exAM_famVal_mul (h 0) (exAM_famWF_prod ℓ (Fin.tail F) fun i ↦ h i.succ),
      ih (Fin.tail F) (fun i ↦ h i.succ), Fin.prod_univ_succ]
    rfl

/-- Scalar multiples of well-formed lists are well formed. -/
theorem exAM_famWF_scale {p : ℕ} (c : ZMod (2 ^ p)) {F : List (exAM_SS p)}
    (h : ∀ T ∈ F, exAM_ssWF T) : ∀ T ∈ exAM_famScale c F, exAM_ssWF T := by
  intro T hT
  obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
  exact exAM_ssWF_scale c (h T' hT')

/-- The value of a scalar multiple of a well-formed list. -/
theorem exAM_famVal_scale {p : ℕ} (c : ZMod (2 ^ p)) {F : List (exAM_SS p)}
    (h : ∀ T ∈ F, exAM_ssWF T) (n : ℕ) :
    exAM_famVal (exAM_famScale c F) n = MvPowerSeries.C c * exAM_famVal F n := by
  rw [exAM_famVal, exAM_famVal, exAM_famScale, List.map_map, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun T hT ↦ exAM_ssVal_scale c (h T hT) n

/-! ### Regrouping by weights -/

/-- Regrouping of a truncated sum over tuples by the weight list: the sum over `x₀ ∈ A` of
weight `< p` and over `xs ∈ A^ℓ` of weights in `[1, p)` with total weight `< p` is the sum
over the weight lists `w ∈ exAM_wset p ℓ` of the sums over the tuples of weights exactly `w`. -/
theorem exAM_am_regroup {α M : Type*} [AddCommMonoid M] (A : Finset α) (wt : α → ℕ)
    (p ℓ : ℕ) (f : α → (Fin ℓ → α) → M) :
    ∑ x₀ ∈ A.filter (fun x ↦ wt x < p),
        ∑ xs ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ A.filter fun x ↦ 1 ≤ wt x ∧ wt x < p).filter
          (fun xs ↦ wt x₀ + ∑ j, wt (xs j) < p), f x₀ xs =
      ∑ w ∈ exAM_wset p ℓ, ∑ x₀ ∈ A.filter (fun x ↦ wt x = w 0),
        ∑ xs ∈ Fintype.piFinset (fun j : Fin ℓ ↦ A.filter fun x ↦ wt x = w j.succ),
          f x₀ xs := by
  classical
  set r : Finset (α × (Fin ℓ → α)) :=
    ((A.filter fun x ↦ wt x < p) ×ˢ
      Fintype.piFinset fun _ : Fin ℓ ↦ A.filter fun x ↦ 1 ≤ wt x ∧ wt x < p).filter
      (fun y ↦ wt y.1 + ∑ j, wt (y.2 j) < p) with hr
  set g : α × (Fin ℓ → α) → (Fin (ℓ + 1) → ℕ) :=
    fun y ↦ Fin.cons (wt y.1) (fun j ↦ wt (y.2 j)) with hg
  have hmem : ∀ y : α × (Fin ℓ → α), y ∈ r ↔ (y.1 ∈ A ∧ wt y.1 < p) ∧
      (∀ j, y.2 j ∈ A ∧ 1 ≤ wt (y.2 j) ∧ wt (y.2 j) < p) ∧
      wt y.1 + ∑ j, wt (y.2 j) < p := by
    intro y
    simp only [hr, mem_filter, mem_product, Fintype.mem_piFinset, and_assoc]
  have h1 : ∑ x₀ ∈ A.filter (fun x ↦ wt x < p),
      ∑ xs ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ A.filter fun x ↦ 1 ≤ wt x ∧ wt x < p).filter
        (fun xs ↦ wt x₀ + ∑ j, wt (xs j) < p), f x₀ xs = ∑ y ∈ r, f y.1 y.2 := by
    refine (sum_finset_product' r _ _ fun y ↦ ?_).symm
    rw [hmem]
    simp only [mem_filter, Fintype.mem_piFinset, and_assoc]
  have hmaps : ∀ y ∈ r, g y ∈ exAM_wset p ℓ := by
    intro y hy
    obtain ⟨⟨-, h0⟩, hj, hs⟩ := (hmem y).1 hy
    rw [exAM_wset, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [hg, Fin.cons_zero, mem_range] using h0
      · simpa only [hg, Fin.cons_succ, mem_range] using (hj j).2.2
    · simpa only [hg, Fin.cons_succ] using (hj j).2.1
    · rw [Fin.sum_univ_succ]
      simpa only [hg, Fin.cons_zero, Fin.cons_succ] using hs
  rw [h1, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [exAM_wset, mem_filter, Fintype.mem_piFinset] at hw
  obtain ⟨hw0, hw1, hws⟩ := hw
  refine sum_finset_product' _ _ _ fun y ↦ ?_
  rw [mem_filter, hmem, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨⟨hA, -⟩, hj, -⟩, hgy⟩
    refine ⟨⟨hA, ?_⟩, fun j ↦ mem_filter.2 ⟨(hj j).1, ?_⟩⟩
    · have := congrFun hgy 0
      simpa only [hg, Fin.cons_zero] using this
    · have := congrFun hgy j.succ
      simpa only [hg, Fin.cons_succ] using this
  · rintro ⟨⟨hA, h0⟩, hj⟩
    have hj' : ∀ j, y.2 j ∈ A ∧ wt (y.2 j) = w j.succ := fun j ↦ mem_filter.1 (hj j)
    have hgy : g y = w := by
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [hg, Fin.cons_zero] using h0
      · simpa only [hg, Fin.cons_succ] using (hj' j).2
    refine ⟨⟨⟨hA, ?_⟩, fun j ↦ ⟨(hj' j).1, ?_, ?_⟩, ?_⟩, hgy⟩
    · rw [h0]
      exact mem_range.1 (hw0 0)
    · rw [(hj' j).2]
      exact hw1 j
    · rw [(hj' j).2]
      exact mem_range.1 (hw0 j.succ)
    · rw [Fin.sum_univ_succ] at hws
      rw [h0, sum_congr rfl fun j _ ↦ (hj' j).2]
      exact hws

/-- Factorisation of the terms of a fixed weight list `w`: the product of the numerator part
of weight `w₀` and of the correction parts of weights `w₁, …, w_ℓ`, with the sign `(-1)^ℓ`, is
the sum of the terms `exAL_logderTerm` over the distinguished edges and the corrections of
weights exactly `w`. -/
theorem exAM_am_factor (p L : ℕ) [NeZero L] (i : Fin 2) (ℓ : ℕ) (w : Fin (ℓ + 1) → ℕ) :
    (-1) ^ ℓ * (exAM_ser p L (some i) (w 0) * ∏ j : Fin ℓ, exAM_ser p L none (w j.succ)) =
      ∑ e₀ ∈ exAL_dslot L i, ∑ x₀ ∈ (exAL_corrAll L).filter (fun x ↦ exAL_wt x = w 0),
        ∑ xs ∈ Fintype.piFinset
            (fun j : Fin ℓ ↦ (exAL_corrAll L).filter fun x ↦ exAL_wt x = w j.succ),
          exAL_logderTerm p L ℓ e₀ x₀ xs := by
  simp only [exAM_ser]
  rw [prod_univ_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun e₀ _ ↦ ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x₀ _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun xs _ ↦ ?_
  rw [exAL_logderTerm, mul_assoc]

/-- **Equation `field:logder-correction` by weights** (tex l.4056-4060): for `L ≥ 3`, in
`R_p⟦v, q⟧`, `𝒟P_L/P_L` is the sum over `ℓ < p` and over the weight lists `(w₀, …, w_ℓ)` of
`(-1)^ℓ` times the numerator part of weight `w₀` (one distinguished edge) times the correction
parts of weights `w₁, …, w_ℓ ≥ 1`; different factors have independent matching choices. -/
theorem exAM_lhs_decomp (p L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      ∑ c ∈ (range p).sigma (exAM_wset p),
        (-1) ^ c.1 * (exAM_ser p L (some i) (c.2 0) *
          ∏ j : Fin c.1, exAM_ser p L none (c.2 j.succ)) := by
  rw [exAL_ld_truncate hL p i, sum_sigma]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [sum_congr rfl fun w _ ↦ exAM_am_factor p L i ℓ w,
    Finset.sum_comm (s := exAM_wset p ℓ)]
  refine sum_congr rfl fun e₀ _ ↦ ?_
  exact exAM_am_regroup (exAL_corrAll L) exAL_wt p ℓ fun x₀ xs ↦ exAL_logderTerm p L ℓ e₀ x₀ xs

end Ising3D
