module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

def act {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def oplus {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem act_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : act W t x k = ∑ i, t k i • x i := rfl
theorem act_mul_eq [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    act W (s * t) = act W s ∘ₗ act W t := by
  ext1 x; funext m
  simp only [act_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem act_act [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act W s (act W t x) = act W (s * t) x := by rw [act_mul_eq]; rfl
@[simp] theorem act_one_eq [Fintype ι] [DecidableEq ι] : act W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply, Matrix.one_apply]
@[simp] theorem act_zero_eq [Fintype ι] : act W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply]
theorem act_add_eq [Fintype ι] (s t : Matrix κ ι R) : act W (s + t) = act W s + act W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply, add_smul, Finset.sum_add_distrib]
theorem act_neg_eq [Fintype ι] (t : Matrix κ ι R) : act W (-t) = -act W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply]
theorem act_sub_eq [Fintype ι] (s t : Matrix κ ι R) : act W (s - t) = act W s - act W t := by
  rw [sub_eq_add_neg, act_add_eq, act_neg_eq, sub_eq_add_neg]
theorem act_smul_eq [Fintype ι] (c : R) (t : Matrix κ ι R) : act W (c • t) = c • act W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply, Finset.smul_sum, mul_smul]
theorem act_zero [Fintype ι] (x : ι → W) : act W (0 : Matrix κ ι R) x = 0 := by rw [act_zero_eq]; rfl
theorem act_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : act W (s + t) x = act W s x + act W t x := by
  rw [act_add_eq]; rfl
theorem act_neg [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : act W (-t) x = -act W t x := by rw [act_neg_eq]; rfl
theorem act_sub [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : act W (s - t) x = act W s x - act W t x := by
  rw [act_sub_eq]; rfl
theorem act_smul [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : act W (c • t) x = c • act W t x := by
  rw [act_smul_eq]; rfl
theorem act_one [Fintype ι] [DecidableEq ι] (x : ι → W) : act W (1 : Matrix ι ι R) x = x := by rw [act_one_eq]; rfl
theorem act_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act W (s * t) x = act W s (act W t x) := (act_act s t x).symm
theorem act_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    act W (Matrix.fromRows s t) x = Sum.elim (act W s x) (act W t x) := by
  funext k; cases k <;> simp [act_apply]
theorem act_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    act W (Matrix.fromCols s t) x = act W s (fun i => x (.inl i)) + act W t fun k => x (.inr k) := by
  funext k; simp [act_apply, Fintype.sum_sum_type]
theorem act_fromBlocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : act W (Matrix.fromBlocks a b c d) x =
      Sum.elim (act W a (fun i => x (.inl i)) + act W b fun k => x (.inr k))
        (act W c (fun i => x (.inl i)) + act W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [act_apply, Fintype.sum_sum_type]
theorem act_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    act W (t.submatrix f e) x = act W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [act_apply, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def sel (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem act_sel_eq_funLeft [Fintype ι] (f : κ → ι) : act W (sel R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [act_apply, Finset.sum_eq_single (f k) (fun i _ h => by simp [sel, h]) (by simp)]
  simp [sel, LinearMap.funLeft_apply]
theorem act_sel_apply_eq_comp [Fintype ι] (f : κ → ι) (x : ι → W) : act W (sel R f) x = x ∘ f := by
  rw [act_sel_eq_funLeft]; rfl
theorem sel_mul_sel_eq_sel_comp [Fintype κ] (g : μ → κ) (f : κ → ι) : sel R g * sel R f = sel R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [sel, h]) (by simp)]
  simp [sel]
theorem sel_id_eq_one [DecidableEq ι] : sel R (id : ι → ι) = 1 := by
  ext i j; simp [sel, Matrix.one_apply, eq_comm]
theorem selectionMatrix_map₄ {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (sel R f).map φ = sel S f := by
  ext k i; simp [sel, apply_ite φ]
theorem mem_oplus_iff {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ oplus A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end AbcFoundations
