module

public import AbcConjecture.Foundations.Tiling.WeightedTensorLaws

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling

open Classical in
def chi (p : Prop) : ℚ := if p then 1 else 0

theorem chi_pos {p : Prop} (h : p) : chi p = 1 := ite_eq_left h
theorem chi_neg {p : Prop} (h : ¬p) : chi p = 0 := ite_eq_right h
theorem chi_ne_zero {p : Prop} : chi p ≠ 0 ↔ p := by simp [chi]
theorem ite_eq_chi_mul {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = chi p * c := by
  by_cases h : p <;> simp [chi, h]
theorem chi_and (p q : Prop) : chi (p ∧ q) = chi p * chi q := by
  by_cases h : p <;> by_cases h' : q <;> simp [chi, h, h']
theorem chi_forall {J : Type} [Fintype J] (p : J → Prop) : chi (∀ j, p j) = ∏ j, chi (p j) := by
  classical
  simp only [chi, Fintype.prod_boole]
  congr
theorem sum_chi_mul {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, chi (j = a) * f j = f a := by
  classical
  simp [chi]
theorem sum_chi_mul' {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, chi (a = j) * f j = f a := by
  classical
  simp [chi]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → E2} {y' : V' → E2}

def LocAt (y : V → E2) (y' : V' → E2) (z : E2) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def localKernelSubmonoid (X : V → Type) (X' : V' → Type) (y : V → E2) (y' : V' → E2) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, LocAt y y' z K}

theorem LocAt.mem {z : E2} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : LocAt y y' z K) : K ∈ localKernelSubmonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem mul_mem_localKernelSubmonoid {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y') (h' : K' ∈ localKernelSubmonoid X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ localKernelSubmonoid X X' y y' := mul_mem h h'

theorem prod_mem_localKernelSubmonoid {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ localKernelSubmonoid X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ localKernelSubmonoid X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem const_mem_localKernelSubmonoid (c : ℚ) : (fun _ _ => c) ∈ localKernelSubmonoid X X' y y' :=
  LocAt.mem (z := 0) fun _ _ _ _ _ _ => rfl

theorem indicator_mem_localKernelSubmonoid {J : Type} [Finite J] (z : J → E2) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, LocAt y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => chi (P x x')) ∈ localKernelSubmonoid X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, chi_forall]
  exact prod_mem_localKernelSubmonoid _ fun j _ => LocAt.mem (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem comp_mem_localKernelSubmonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y') {w : W → E2} {w' : W' → E2}
    (σ : E2 → E2) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ localKernelSubmonoid Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact LocAt.mem (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v hv => hφ v _ _ (hv ▸ h₁)) fun v hv => hφ' v _ _ (hv ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_localKernelSubmonoid h h'

theorem swap_mem_localKernelSubmonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y') :
    (fun x' x => K x x') ∈ localKernelSubmonoid X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact LocAt.mem (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_localKernelSubmonoid h h'

theorem exists_prod_locAt_of_mem_localKernelSubmonoid {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelSubmonoid X X' y y') (Z : Finset E2) {z₀ : E2}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : E2 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, LocAt y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, LocAt y y' z K →
      ∃ A : E2 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, LocAt y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases hZ : z ∈ Z
    · exact single K z hZ hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v hv => absurd (hv ▸ hy v) hZ) fun v hv => absurd (hv ▸ hy' v) hZ
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem mem_localKernelSubmonoid_iff [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ localKernelSubmonoid X X' y y' ↔ ∃ S : Sites ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := exists_prod_locAt_of_mem_localKernelSubmonoid h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset E2), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v hv => h₁ v (Subtype.ext hv))
                fun v hv => h₂ v (Subtype.ext hv) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact prod_mem_localKernelSubmonoid _ fun z _ => LocAt.mem (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v hv => h₁ v (hv ▸ S.hp v)) fun v hv => h₂ v (hv ▸ S.hp' v)

theorem sites_iff [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : Sites ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ localKernelSubmonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, mem_localKernelSubmonoid_iff.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := mem_localKernelSubmonoid_iff.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem WeightedPlacedTensor.step_of_ker {a b : WeightedPlacedTensor} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ localKernelSubmonoid a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.tot x ≤ b.tot x') :
    a.Step b := by
  obtain ⟨S, h, h'⟩ := (sites_iff (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.tot x ≤ b.tot x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem WeightedPlacedTensor.Img.ne_zero {a b : WeightedPlacedTensor} (h : a.Img b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem WeightedPlacedTensor.ex_eq_of_img (F : Flat) (G : ℝ) {a b : WeightedPlacedTensor} (h : a.Img b) (h' : b.Img a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.ne_zero hb h0
    simp only [WeightedPlacedTensor.ex, h0, hb, ite_true]
  · have hb := h.ne_zero h0
    simp only [WeightedPlacedTensor.ex, h0, hb, ite_false, le_antisymm (h.rv_le_of_img F h0) (h'.rv_le_of_img F hb)]

theorem reflTransGen_pi {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end AbcFoundations.Tiling
