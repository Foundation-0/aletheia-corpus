import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra

noncomputable section
namespace GaussianFoundations.Existence.Model
open Function ComplexConjugate Set
open scoped ComplexOrder
variable {A Γ G ι : Type} [Group Γ] [Group G] {φ : Γ → ℂ}

theorem posSemidef_of_local {K : A → A → ℂ} (h : ∀ s : Finset A, ∃ M : Matrix A A ℂ, M.PosSemidef ∧ ∀ a ∈ s, ∀ b ∈ s, K a b = M a b) :
    (Matrix.of K).PosSemidef := by
  classical
  refine ⟨Matrix.ext fun a b => ?_, fun x => ?_⟩
  · obtain ⟨M, p, e⟩ := h {a, b}
    simpa [e] using p.1.apply a b
  · obtain ⟨M, p, e⟩ := h x.support
    exact (p.2 x).trans_eq (Finset.sum_congr rfl fun a h => Finset.sum_congr rfl fun b k => by simp [e a h b k])

theorem posSemidef_prod {K : ι → A → A → ℂ} (h : ∀ i, (Matrix.of (K i)).PosSemidef) (s : Finset ι) : (Matrix.of fun a b => ∏ i ∈ s, K i a b).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => exact Matrix.PosSemidef.one.submatrix fun _ : A => ()
  | cons i s _ k => simp only [Finset.prod_cons]; exact (h i).hadamard k

theorem posSemidef_extend (P : Subgroup Γ) (z : ∀ a ∉ P, φ a = 0) (p : (Matrix.of fun a b : P => φ (a.1⁻¹ * b)).PosSemidef) :
    (Matrix.of fun a b => φ (a⁻¹ * b)).PosSemidef := by
  classical
  convert (Matrix.PosSemidef.one.submatrix (QuotientGroup.mk (s := P))).hadamard
    (p.submatrix fun a : Γ => ⟨(a : Γ ⧸ P).out⁻¹ * a, QuotientGroup.eq.1 (by simp)⟩)
  ext a b
  by_cases e : (a : Γ ⧸ P) = b
  · simp [e, mul_assoc, Matrix.one_apply]
  · simp [e, z _ (mt QuotientGroup.eq.2 e)]

structure IsCharacter (φ : Γ → ℂ) : Prop where
  one : φ 1 = 1
  comm (a b) : φ (a * b) = φ (b * a)
  pos : (Matrix.of fun a b => φ (a⁻¹ * b)).PosSemidef

theorem isCharacter_τ [TracialVonNeumannAlgebra A] (o : τ (1 : A) = 1) (u : Γ →* A) (s : ∀ a, star (u a) = u a⁻¹) : IsCharacter fun a => τ (u a) := by
  refine ⟨by simpa, by simp only [map_mul]; exact fun _ _ => τ_comm _ _, ?_⟩
  simp only [map_mul, ← s, ← inner_toL2]
  exact posSemidef_of_form (by simp) fun s c => by rw [form_inner, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

theorem IsCharacter.exists_tracial (c : IsCharacter φ) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (u : Γ →* N), (∀ a, star (u a) = u a⁻¹) ∧ (∀ a, τ (u a) = φ a) ∧ ∀ x, Spans (range u) x := by
  let _ : StarMul Γ := { star := Inv.inv, star_involutive := inv_inv, star_mul := mul_inv_rev }
  have e (a : Γ) : star a = a⁻¹ := rfl
  obtain ⟨N, T, u, s, h⟩ := exists_hull φ c.comm c.pos fun x => ⟨1, by simp [e, mul_assoc]⟩
  exact ⟨N, T, u, fun a => (s a).symm, h⟩

variable (ι Γ) in
def finitary : Subgroup (ι → Γ) where
  carrier := {h | (mulSupport h).Finite}
  one_mem' := by simp
  mul_mem' h k := (h.union k).subset (mulSupport_mul _ _)
  inv_mem' := by simp

open Classical in
def tensorChar (χ : ι → Γ → ℂ) (h : ι → Γ) : ℂ := if h ∈ finitary Γ ι then ∏ᶠ i, χ i (h i) else 0

theorem tensorChar_eq {χ : ι → Γ → ℂ} (c : ∀ i, IsCharacter (χ i)) {h : ι → Γ} (s : Finset ι) (l : ∀ i ∉ s, h i = 1) :
    tensorChar χ h = ∏ i ∈ s, χ i (h i) := by
  have : h ∈ finitary Γ ι := s.finite_toSet.subset (mulSupport_subset_iff'.2 l)
  simp only [tensorChar, this, ite_true]
  exact finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_iff'.2 fun i m => by rw [l i m, (c i).one])

theorem eventually_finitary {h : ι → Γ} (m : h ∈ finitary Γ ι) : ∀ᶠ s : Finset ι in .atTop, ∀ i ∉ s, h i = 1 :=
  (Filter.eventually_ge_atTop (Finite.toFinset m)).mono fun _ l => mulSupport_subset_iff'.1 (Finite.toFinset_subset.1 l)

theorem isCharacter_tensor {χ : ι → Γ → ℂ} (c : ∀ i, IsCharacter (χ i)) : IsCharacter (tensorChar χ) := by
  refine ⟨tensorChar_eq c ∅ (by simp), fun a b => ?_, posSemidef_extend (finitary Γ ι) (by simp +contextual [tensorChar]) (posSemidef_of_local fun s => ?_)⟩
  · have : a * b ∈ finitary Γ ι ↔ b * a ∈ finitary Γ ι := iff_of_eq (congrArg Set.Finite (Set.ext fun i => (mul_eq_one_comm (a := a i)).not))
    classical exact if_congr this (finprod_congr fun i => (c i).comm _ _) rfl
  · obtain ⟨t, e⟩ := (s.eventually_all.2 fun a _ => eventually_finitary a.2).exists
    exact ⟨_, posSemidef_prod (fun i => (c i).pos.submatrix fun a : finitary Γ ι => a.1 i) t, fun a h b k =>
      tensorChar_eq c t fun i m => by simp [e a h i m, e b k i m]⟩

open Classical in
theorem IsCharacter.crossed (c : IsCharacter φ) (α : G →* MulAut Γ) (e : ∀ g a, φ (α g a) = φ a) :
    IsCharacter fun a : Γ ⋊[α] G => if a.right = 1 then φ a.left else 0 := by
  refine ⟨by simp [c.one], fun a b => if_ctx_congr mul_eq_one_comm (fun (h : b.right * a.right = 1) => ?_) fun _ => rfl,
    posSemidef_extend (φ := fun a : Γ ⋊[α] G => if a.right = 1 then φ a.left else 0) SemidirectProduct.rightHom.ker (by simp +contextual) ?_⟩
  · rw [← e b.right, SemidirectProduct.mul_left, map_mul, ← MulAut.mul_apply, ← map_mul α, h, c.comm]; simp
  · convert c.pos.submatrix fun a : (SemidirectProduct.rightHom (φ := α)).ker => a.1.left
    ext ⟨a, h : a.right = 1⟩ ⟨b, k : b.right = 1⟩
    simp [h, k]; rfl

end GaussianFoundations.Existence.Model
