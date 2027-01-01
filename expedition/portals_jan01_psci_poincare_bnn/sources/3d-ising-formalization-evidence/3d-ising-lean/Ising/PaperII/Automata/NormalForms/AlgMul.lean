import Ising.PaperII.Automata.NormalForms.Basic

/-!
# Stage AN: the multiplicative algebra of Green slot sums

Green slot sums (`cubAN_SS`) form a multiplicative system: the unit `cubAN_ssOne` has value `1`,
`cubAN_ssX` has value `z`, an integer multiple `cubAN_ssScale c T` has value `c · T`, and the
product `cubAN_ssMul T₁ T₂` (concatenated variables, conjoined relations, concatenated Green
entries) has value `T₁ · T₂`, provided the factors are well formed (`cubAN_ssWF`). The same
identities hold for lists of Green slot sums (`cubAN_famVal`, `cubAN_famMul`, `cubAN_famProd`,
`cubAN_famScale`), together with the bookkeeping of the numbers of variables and Green entries.

The key identity is the factorisation of the summand of a product at a concatenated point
`Fin.append x₁ x₂` (`cubAN_am_ssTerm_mul`); the value identity then follows by transporting the
box sum over `ℕ^{s₁ + s₂}` to a sum over pairs.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Summands of products -/

/-- The torus cell of cell forms pulled back along `cubAN_embL`, at `(n, Fin.append x₁ x₂)`, is
the torus cell of the original forms at `(n, x₁)`. -/
theorem cubAN_am_site_embL {s₁ s₂ : ℕ} (n : ℕ) (f : Fin 3 → cubAM_AffForm (s₁ + 1))
    (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    cubAN_site n (fun i ↦ cubAM_formComap (cubAN_embL s₁ s₂) (f i)) (Fin.append x₁ x₂) =
      cubAN_site n f x₁ := by
  funext i
  simp only [cubAN_site, cubAN_ev_comap_embL]

/-- The torus cell of cell forms pulled back along `cubAN_embR`, at `(n, Fin.append x₁ x₂)`, is
the torus cell of the original forms at `(n, x₂)`. -/
theorem cubAN_am_site_embR {s₁ s₂ : ℕ} (n : ℕ) (f : Fin 3 → cubAM_AffForm (s₂ + 1))
    (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ) :
    cubAN_site n (fun i ↦ cubAM_formComap (cubAN_embR s₁ s₂) (f i)) (Fin.append x₁ x₂) =
      cubAN_site n f x₂ := by
  funext i
  simp only [cubAN_site, cubAN_ev_comap_embR]

/-- The summand of a product at a concatenated point is the product of the summands:
`term(T₁ T₂)(n, Fin.append x₁ x₂) = term(T₁)(n, x₁) · term(T₂)(n, x₂)`. -/
theorem cubAN_am_ssTerm_mul (T₁ T₂ : cubAN_SS) (n : ℕ) (x₁ : Fin T₁.s → ℕ)
    (x₂ : Fin T₂.s → ℕ) :
    cubAN_ssTerm (cubAN_ssMul T₁ T₂) n (Fin.append x₁ x₂) =
      cubAN_ssTerm T₁ n x₁ * cubAN_ssTerm T₂ n x₂ := by
  simp only [cubAN_ssTerm, cubAN_ssMul]
  erw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, cubAN_am_site_embL, cubAN_am_site_embR]
  push_cast
  ring

/-- Every tuple on `Fin (s₁ + s₂)` is a concatenation. -/
theorem cubAN_am_exists_append {s₁ s₂ : ℕ} (x : Fin (s₁ + s₂) → ℕ) :
    ∃ (x₁ : Fin s₁ → ℕ) (x₂ : Fin s₂ → ℕ), x = Fin.append x₁ x₂ :=
  ⟨fun i ↦ x (Fin.castAdd s₂ i), fun i ↦ x (Fin.natAdd s₁ i), Fin.append_castAdd_natAdd.symm⟩

/-! ### Well-formedness -/

/-- The unit Green slot sum is well formed. -/
theorem cubAN_ssWF_one : cubAN_ssWF cubAN_ssOne := by
  intro n x _
  exact ⟨fun i ↦ i.elim0, fun a ↦ a.elim0⟩

/-- The Green slot sum `z` is well formed. -/
theorem cubAN_ssWF_X : cubAN_ssWF cubAN_ssX := by
  intro n x _
  exact ⟨fun i ↦ i.elim0, fun a ↦ a.elim0⟩

/-- Integer multiples of well-formed Green slot sums are well formed. -/
theorem cubAN_ssWF_scale (c : ℤ) {T : cubAN_SS} (hT : cubAN_ssWF T) :
    cubAN_ssWF (cubAN_ssScale c T) :=
  fun n x hx ↦ hT n x hx

/-- Products of well-formed Green slot sums are well formed. -/
theorem cubAN_ssWF_mul {T₁ T₂ : cubAN_SS} (h₁ : cubAN_ssWF T₁) (h₂ : cubAN_ssWF T₂) :
    cubAN_ssWF (cubAN_ssMul T₁ T₂) := by
  intro n x hx
  obtain ⟨x₁, x₂, rfl⟩ := cubAN_am_exists_append (s₁ := T₁.s) (s₂ := T₂.s) x
  obtain ⟨hx₁, hx₂⟩ := (cubAN_holds_ssMul T₁ T₂ n x₁ x₂).1 hx
  obtain ⟨hb₁, hc₁⟩ := h₁ n x₁ hx₁
  obtain ⟨hb₂, hc₂⟩ := h₂ n x₂ hx₂
  refine ⟨fun i ↦ ?_, fun a i ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [Fin.append_left] using hb₁ i
    · simpa only [Fin.append_right] using hb₂ i
  · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) a
    · simpa only [cubAN_ssMul, Fin.append_left, cubAN_ev_comap_embL] using hc₁ a i
    · simpa only [cubAN_ssMul, Fin.append_right, cubAN_ev_comap_embR] using hc₂ a i

/-! ### Values -/

/-- The value of a Green slot sum without variables or Green entries, with true relation and
coefficient `1`: the single summand `z^e`. -/
theorem cubAN_am_ssVal_const (n e : ℕ) :
    cubAN_ssVal ⟨0, cubAM_relTrue 1, 1, e, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩ n =
      PowerSeries.X ^ e := by
  simp only [cubAN_ssVal, cubAM_holds_relTrue, Set.ofPred_true, finsum_mem_univ]
  rw [finsum_unique]
  simp [cubAN_ssTerm]

/-- The unit Green slot sum has value `1`. -/
theorem cubAN_ssVal_one (n : ℕ) : cubAN_ssVal cubAN_ssOne n = 1 :=
  (cubAN_am_ssVal_const n 0).trans (pow_zero _)

/-- The Green slot sum `cubAN_ssX` has value `z`. -/
theorem cubAN_ssVal_X (n : ℕ) : cubAN_ssVal cubAN_ssX n = PowerSeries.X :=
  (cubAN_am_ssVal_const n 1).trans (pow_one _)

/-- The summand of an integer multiple `c T` is `c` times the summand of `T`. -/
theorem cubAN_am_ssTerm_scale (c : ℤ) (T : cubAN_SS) (n : ℕ) (x : Fin T.s → ℕ) :
    cubAN_ssTerm (cubAN_ssScale c T) n x = (c : PowerSeries ℤ) * cubAN_ssTerm T n x := by
  unfold cubAN_ssTerm
  show ((c * T.coef : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ T.e * _ = _
  rw [Int.cast_mul]
  simp only [mul_assoc]
  rfl

/-- The value of an integer multiple. -/
theorem cubAN_ssVal_scale (c : ℤ) {T : cubAN_SS} (hT : cubAN_ssWF T) (n : ℕ) :
    cubAN_ssVal (cubAN_ssScale c T) n = (c : PowerSeries ℤ) * cubAN_ssVal T n := by
  rw [cubAN_ssVal_eq_sum _ (cubAN_ssWF_scale c hT), cubAN_ssVal_eq_sum _ hT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ cubAN_am_ssTerm_scale c T n x

/-- The value of a product of well-formed Green slot sums is the product of the values. -/
theorem cubAN_ssVal_mul {T₁ T₂ : cubAN_SS} (h₁ : cubAN_ssWF T₁) (h₂ : cubAN_ssWF T₂) (n : ℕ) :
    cubAN_ssVal (cubAN_ssMul T₁ T₂) n = cubAN_ssVal T₁ n * cubAN_ssVal T₂ n := by
  rw [cubAN_ssVal_eq_sum _ (cubAN_ssWF_mul h₁ h₂), cubAN_ssVal_eq_sum _ h₁,
    cubAN_ssVal_eq_sum _ h₂, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ Fin.append p.1 p.2)
    (fun x ↦ (fun i ↦ x (Fin.castAdd T₂.s i), fun i ↦ x (Fin.natAdd T₁.s i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hp
    simp only [mem_product, mem_filter, Fintype.mem_piFinset] at hp
    obtain ⟨⟨hb₁, hx₁⟩, hb₂, hx₂⟩ := hp
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_,
      (cubAN_holds_ssMul T₁ T₂ n x₁ x₂).2 ⟨hx₁, hx₂⟩⟩
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [Fin.append_left] using hb₁ i
    · simpa only [Fin.append_right] using hb₂ i
  · intro x hx
    obtain ⟨x₁, x₂, rfl⟩ := cubAN_am_exists_append (s₁ := T₁.s) (s₂ := T₂.s) x
    obtain ⟨hb, hx⟩ := mem_filter.1 hx
    have hb := Fintype.mem_piFinset.1 hb
    obtain ⟨hx₁, hx₂⟩ := (cubAN_holds_ssMul T₁ T₂ n x₁ x₂).1 hx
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
    exact (cubAN_am_ssTerm_mul T₁ T₂ n x₁ x₂).symm

/-! ### Families -/

/-- The value of a concatenation of families is the sum of the values. -/
theorem cubAN_am_famVal_append (F G : List cubAN_SS) (n : ℕ) :
    cubAN_famVal (F ++ G) n = cubAN_famVal F n + cubAN_famVal G n := by
  simp only [cubAN_famVal, List.map_append, List.sum_append]

/-- The value of `T :: F` is `T + F`. -/
theorem cubAN_am_famVal_cons (T : cubAN_SS) (F : List cubAN_SS) (n : ℕ) :
    cubAN_famVal (T :: F) n = cubAN_ssVal T n + cubAN_famVal F n := by
  simp only [cubAN_famVal, List.map_cons, List.sum_cons]

/-- Products of well-formed families are well formed. -/
theorem cubAN_famWF_mul {F₁ F₂ : List cubAN_SS} (h₁ : ∀ T ∈ F₁, cubAN_ssWF T)
    (h₂ : ∀ T ∈ F₂, cubAN_ssWF T) : ∀ T ∈ cubAN_famMul F₁ F₂, cubAN_ssWF T := by
  intro T hT
  obtain ⟨T₁, hT₁, hT⟩ := List.mem_flatMap.1 hT
  obtain ⟨T₂, hT₂, rfl⟩ := List.mem_map.1 hT
  exact cubAN_ssWF_mul (h₁ T₁ hT₁) (h₂ T₂ hT₂)

/-- The value of the product of two well-formed families is the product of the values. -/
theorem cubAN_famVal_mul {F₁ F₂ : List cubAN_SS} (h₁ : ∀ T ∈ F₁, cubAN_ssWF T)
    (h₂ : ∀ T ∈ F₂, cubAN_ssWF T) (n : ℕ) :
    cubAN_famVal (cubAN_famMul F₁ F₂) n = cubAN_famVal F₁ n * cubAN_famVal F₂ n := by
  induction F₁ with
  | nil => simp [cubAN_famMul, cubAN_famVal]
  | cons T₁ F₁ ih =>
    have hT₁ := h₁ T₁ List.mem_cons_self
    have ih := ih fun T hT ↦ h₁ T (List.mem_cons_of_mem _ hT)
    have hrow : cubAN_famVal (F₂.map (cubAN_ssMul T₁)) n =
        cubAN_ssVal T₁ n * cubAN_famVal F₂ n := by
      rw [cubAN_famVal, cubAN_famVal, List.map_map, ← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun T₂ hT₂ ↦ cubAN_ssVal_mul hT₁ (h₂ T₂ hT₂) n
    rw [cubAN_famMul, List.flatMap_cons, cubAN_am_famVal_append, hrow, ← cubAN_famMul, ih,
      cubAN_am_famVal_cons]
    ring

/-- Finite products of well-formed families are well formed. -/
theorem cubAN_famWF_prod (ℓ : ℕ) (F : Fin ℓ → List cubAN_SS)
    (h : ∀ i, ∀ T ∈ F i, cubAN_ssWF T) : ∀ T ∈ cubAN_famProd ℓ F, cubAN_ssWF T := by
  induction ℓ with
  | zero =>
    intro T hT
    rw [cubAN_famProd, List.mem_singleton] at hT
    exact hT ▸ cubAN_ssWF_one
  | succ ℓ ih =>
    rw [cubAN_famProd]
    exact cubAN_famWF_mul (h 0) (ih (Fin.tail F) fun i ↦ h i.succ)

/-- The value of a finite product of well-formed families is the product of the values. -/
theorem cubAN_famVal_prod (ℓ : ℕ) (F : Fin ℓ → List cubAN_SS)
    (h : ∀ i, ∀ T ∈ F i, cubAN_ssWF T) (n : ℕ) :
    cubAN_famVal (cubAN_famProd ℓ F) n = ∏ i, cubAN_famVal (F i) n := by
  induction ℓ with
  | zero => simp [cubAN_famProd, cubAN_famVal, cubAN_ssVal_one]
  | succ ℓ ih =>
    rw [cubAN_famProd, cubAN_famVal_mul (h 0) (cubAN_famWF_prod ℓ (Fin.tail F) fun i ↦ h i.succ),
      ih (Fin.tail F) (fun i ↦ h i.succ), Fin.prod_univ_succ]
    rfl

/-- Integer multiples of well-formed families are well formed. -/
theorem cubAN_famWF_scale (c : ℤ) {F : List cubAN_SS} (h : ∀ T ∈ F, cubAN_ssWF T) :
    ∀ T ∈ cubAN_famScale c F, cubAN_ssWF T := by
  intro T hT
  obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
  exact cubAN_ssWF_scale c (h T' hT')

/-- The value of an integer multiple of a well-formed family. -/
theorem cubAN_famVal_scale (c : ℤ) {F : List cubAN_SS} (h : ∀ T ∈ F, cubAN_ssWF T) (n : ℕ) :
    cubAN_famVal (cubAN_famScale c F) n = (c : PowerSeries ℤ) * cubAN_famVal F n := by
  rw [cubAN_famVal, cubAN_famVal, cubAN_famScale, List.map_map, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun T hT ↦ cubAN_ssVal_scale c (h T hT) n

/-- Green-entry and variable counts of finite products: the number of Green entries is at most
the sum of the bounds of the factors, and `s = 3 g` is preserved. -/
theorem cubAN_famProd_g (ℓ : ℕ) (F : Fin ℓ → List cubAN_SS) (B : Fin ℓ → ℕ)
    (h : ∀ i, ∀ T ∈ F i, T.g ≤ B i ∧ T.s = 3 * T.g) :
    ∀ T ∈ cubAN_famProd ℓ F, T.g ≤ ∑ i, B i ∧ T.s = 3 * T.g := by
  induction ℓ with
  | zero =>
    intro T hT
    rw [cubAN_famProd, List.mem_singleton] at hT
    subst hT
    exact ⟨Nat.zero_le _, rfl⟩
  | succ ℓ ih =>
    intro T hT
    rw [cubAN_famProd] at hT
    obtain ⟨T₁, hT₁, hT⟩ := List.mem_flatMap.1 hT
    obtain ⟨T₂, hT₂, rfl⟩ := List.mem_map.1 hT
    obtain ⟨hg₁, hs₁⟩ := h 0 T₁ hT₁
    obtain ⟨hg₂, hs₂⟩ := ih (Fin.tail F) (fun i ↦ B i.succ) (fun i ↦ h i.succ) T₂ hT₂
    rw [Fin.sum_univ_succ]
    show T₁.g + T₂.g ≤ _ ∧ T₁.s + T₂.s = 3 * (T₁.g + T₂.g)
    omega

/-- Integer multiples do not change the counts. -/
theorem cubAN_famScale_mem {c : ℤ} {F : List cubAN_SS} {T : cubAN_SS}
    (hT : T ∈ cubAN_famScale c F) : ∃ T' ∈ F, T.g = T'.g ∧ T.s = T'.s := by
  obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
  exact ⟨T', hT', rfl, rfl⟩

end Ising3D
