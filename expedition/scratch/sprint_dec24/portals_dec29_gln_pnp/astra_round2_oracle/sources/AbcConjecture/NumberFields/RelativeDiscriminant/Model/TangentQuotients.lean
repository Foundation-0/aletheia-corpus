import AbcConjecture.NumberFields.RelativeDiscriminant.Model.Statements

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate
variable {F : Type} [Field F]

namespace TangentQuotientsOf

theorem evalAt_eq_aeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst, aeval_subst]

theorem quotOfSize_mono (hB : BoundedLaws) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded_zero (hB : BoundedLaws) {τ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded_pderiv (hB : BoundedLaws) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded g P) (i : τ) :
    Bounded (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded_rename (hB : BoundedLaws) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded g P)
    (f : τ → τ') : Bounded g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded_ite (hB : BoundedLaws) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded_zero hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : Locus σ r) {c₀ : 𝓛.γ → F}

def systemX : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def rightX (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def systemW : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def rightW (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem eq_zero_of_tangent {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (hAt : At 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJ
  have hdet : J.det ≠ 0 := by
    have h := hAt.jacobian_ne
    rw [jacobian, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have hv : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hJ, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem bounded_systemX (hB : BoundedLaws) {g : ℕ} (hS : 𝓛.Size g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (systemX 𝓛 a l) := by
  rcases a with j | i
  · simp only [systemX, Matrix.of_apply, Sum.elim_inl]
    exact bounded_ite hB _ _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_rightX (hB : BoundedLaws) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) : Bounded (2 * g) (rightX 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite hB _ _
  · exact bounded_zero hB _

omit [Fintype σ] in
theorem bounded_systemW (hB : BoundedLaws) {g : ℕ} (hS : 𝓛.Size g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (systemW 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [systemW, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded_ite hB _ _
    · simp only [systemW, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded_rename hB (bounded_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact bounded_zero hB _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_rightW (hB : BoundedLaws) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (rightW 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded_ite hB _ _
  · exact bounded_zero hB _

theorem solves_systemX (hAt : At 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (systemX 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (rightX 𝓛 i a) := by
  rcases a with j | i'
  · simp [systemX, rightX, apply_ite, hAt.dual i j]
  · simpa [systemX, rightX, evalAt_eq_aeval] using hAt.tangent i i'

theorem unique_systemX (hAt : At 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (systemX 𝓛 a l) * u l = 0) : u = 0 := by
  refine eq_zero_of_tangent 𝓛 hAt u (fun j => ?_) (fun i => ?_)
  · simpa [systemX, apply_ite] using hu (.inl j)
  · simpa only [systemX, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem solves_systemW (hAt : At 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (systemW 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (rightW 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [systemW, rightW, apply_ite, hAt.dual' k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hne : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (hAt.tangent' k).2 j hj
      simp only [evalAt_eq_aeval] at h
      simp only [systemW, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [rightW, hne, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [systemW, rightW, evalAt_eq_aeval] using (hAt.tangent' k).1 i'

theorem unique_systemW (hAt : At 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (systemW 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine hAt.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [systemW, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [systemW, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type, Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact eq_zero_of_tangent 𝓛 hAt u (fun j => congrFun hσ j)
    (fun i => by simpa only [systemW, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end TangentQuotientsOf

open TangentQuotientsOf in
theorem tangentQuotientsOf : TangentQuotientsOf := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS hAt l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤ tangentSize (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, tangentSize]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (systemX 𝓛) (rightX 𝓛 i)
      (V i) (bounded_systemX hB hS) (bounded_rightX hB g i) (unique_systemX hAt) (solves_systemX hAt i) l)
  · exact quotOfSize_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (systemW 𝓛) (rightW 𝓛 k)
      (A k) (bounded_systemW hB hS) (bounded_rightW hB g k) (unique_systemW hAt) (solves_systemW hAt k) l)

end AbcNumberFields.Relative.Model
