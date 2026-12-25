/-
The squarefree Koszul complex. Coefficients live in the squarefree algebra
`ℝ[x₁,…,xₙ]/(x₁²,…,xₙ²)`, modelled as functions on sets of variables, and cochains
are alternating maps on a space of formal symbols. The main result is the degree
estimate `exact_of_lt_rank`: cohomology vanishes when the exterior degree plus the
coefficient degree is below the rank of the list of linear forms.
-/
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic

namespace Conjectures.SwitchingMainEigenvalues

open AlternatingMap Finset

variable {n : ℕ}

/-- The squarefree algebra in `n` variables, as coefficient functions. -/
abbrev A (n : ℕ) := Finset (Fin n) → ℝ

/-- Linear forms in `n` variables. -/
abbrev F (n : ℕ) := Fin n → ℝ

/-- Multiplication by a linear form in the squarefree algebra. -/
def mul : F n →ₗ[ℝ] A n →ₗ[ℝ] A n :=
  LinearMap.mk₂ ℝ (fun u a M => ∑ i ∈ M, u i * a (M.erase i))
    (fun u v a => by ext M; simp [add_mul, sum_add_distrib])
    (fun c u a => by ext M; simp [mul_sum, mul_assoc])
    (fun u a b => by ext M; simp [mul_add, sum_add_distrib])
    (fun c u a => by ext M; simp [mul_sum, mul_left_comm])

lemma mul_apply (u : F n) (a : A n) (M : Finset (Fin n)) :
    mul u a M = ∑ i ∈ M, u i * a (M.erase i) := rfl

lemma mul_comm' (u v : F n) (a : A n) : mul u (mul v a) = mul v (mul u a) := by
  ext M
  simp only [mul_apply, mul_sum]
  rw [sum_comm' (t' := M) (s' := fun j => M.erase j)]
  · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [erase_right_comm]
    ring
  · intro i j
    simp only [mem_erase]
    tauto

/-- Cochains of exterior degree `p` on the symbol space `W`. -/
abbrev C (W : Type*) [AddCommGroup W] [Module ℝ W] (n p : ℕ) := W [⋀^Fin p]→ₗ[ℝ] A n

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V] {p q : ℕ}

/-- `w ↦ β w · ω`. -/
def act (β : W →ₗ[ℝ] F n) (ω : C W n p) : W →ₗ[ℝ] C W n p where
  toFun w := (mul (β w)).compAlternatingMap ω
  map_add' x y := by ext v M; simp
  map_smul' c x := by ext v M; simp

/-- The Koszul differential for the forms `β`. -/
def D (β : W →ₗ[ℝ] F n) (ω : C W n p) : C W n (p + 1) :=
  alternatizeUncurryFin (act β ω)

lemma D_apply (β : W →ₗ[ℝ] F n) (ω : C W n p) (v : Fin (p + 1) → W) :
    D β ω v = ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) • mul (β (v i)) (ω (i.removeNth v)) := by
  rw [D, alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

@[simp] lemma D_zero (β : W →ₗ[ℝ] F n) : D β (0 : C W n p) = 0 := by
  ext v M
  simp [D_apply]

lemma D_add (β : W →ₗ[ℝ] F n) (ω θ : C W n p) : D β (ω + θ) = D β ω + D β θ := by
  ext v M
  simp [D_apply, sum_add_distrib]

lemma D_sub (β : W →ₗ[ℝ] F n) (ω θ : C W n p) : D β (ω - θ) = D β ω - D β θ := by
  rw [eq_sub_iff_add_eq, ← D_add, sub_add_cancel]

lemma D_smul (β : W →ₗ[ℝ] F n) (c : ℝ) (ω : C W n p) : D β (c • ω) = c • D β ω := by
  ext v M
  simp [D_apply, mul_sum, mul_left_comm]

lemma D_D (β : W →ₗ[ℝ] F n) (ω : C W n p) : D β (D β ω) = 0 := by
  let f : W →ₗ[ℝ] W →ₗ[ℝ] C W n p := LinearMap.mk₂ ℝ
    (fun x y => (mul (β x)).compAlternatingMap ((mul (β y)).compAlternatingMap ω))
    (fun x y z => by ext v M; simp)
    (fun c x y => by ext v M; simp)
    (fun x y z => by ext v M; simp)
    (fun c x y => by ext v M; simp)
  have h := alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := f) (fun x y => by
      ext v : 1
      exact mul_comm' (β x) (β y) (ω v))
  rw [← h]
  unfold D
  congr 1
  refine LinearMap.ext fun x => ?_
  change (mul (β x)).compAlternatingMap (alternatizeUncurryFin (act β ω)) =
    alternatizeUncurryFin (f x)
  ext v : 1
  simp only [LinearMap.compAlternatingMap_apply, alternatizeUncurryFin_apply, map_sum,
    map_zsmul]
  rfl

lemma D_comp (β : W →ₗ[ℝ] F n) (ω : C W n p) (π : V →ₗ[ℝ] W) :
    (D β ω).compLinearMap π = D (β ∘ₗ π) (ω.compLinearMap π) := by
  ext v : 1
  simp only [compLinearMap_apply, D_apply]
  rfl

lemma D_curryLeft (β : W →ₗ[ℝ] F n) (ω : C W n (p + 1)) (z : W) :
    (D β ω).curryLeft z = (mul (β z)).compAlternatingMap ω - D β (ω.curryLeft z) := by
  ext v : 1
  rw [curryLeft_apply_apply, sub_apply, D_apply, D_apply, Fin.sum_univ_succ,
    sub_eq_add_neg]
  congr 1
  · simp [Fin.removeNth_zero]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : (i.succ).removeNth (Matrix.vecCons z v) = Matrix.vecCons z (i.removeNth v) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Fin.removeNth_apply]
      · simp [Fin.removeNth_apply, Matrix.vecCons]
    rw [h, curryLeft_apply_apply]
    simp [pow_succ]

/-- Exterior multiplication by the coordinate functional `f`. -/
def wedge (f : W →ₗ[ℝ] ℝ) (ω : C W n p) : C W n (p + 1) :=
  alternatizeUncurryFin (f.smulRight ω)

lemma wedge_apply (f : W →ₗ[ℝ] ℝ) (ω : C W n p) (v : Fin (p + 1) → W) :
    wedge f ω v = ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) • f (v i) • ω (i.removeNth v) := by
  rw [wedge, alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

@[simp] lemma wedge_zero (f : W →ₗ[ℝ] ℝ) : wedge f (0 : C W n p) = 0 := by
  ext v M
  simp [wedge_apply]

lemma wedge_add (f : W →ₗ[ℝ] ℝ) (ω θ : C W n p) : wedge f (ω + θ) = wedge f ω + wedge f θ := by
  ext v M
  simp [wedge_apply, sum_add_distrib]

lemma wedge_wedge (f : W →ₗ[ℝ] ℝ) (ω : C W n p) : wedge f (wedge f ω) = 0 := by
  let g : W →ₗ[ℝ] W →ₗ[ℝ] C W n p := LinearMap.mk₂ ℝ
    (fun x y => (f x * f y) • ω)
    (fun x y z => by rw [map_add, add_mul, add_smul])
    (fun c x y => by rw [map_smul, smul_eq_mul, mul_assoc, mul_smul])
    (fun x y z => by rw [map_add, mul_add, add_smul])
    (fun c x y => by rw [map_smul, smul_eq_mul, mul_left_comm, mul_smul])
  have h := alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := g) (fun x y => by
      change (f x * f y) • ω = (f y * f x) • ω
      rw [mul_comm])
  rw [← h]
  unfold wedge
  congr 1
  ext x v : 2
  simp only [LinearMap.smulRight_apply, LinearMap.coe_comp, Function.comp_apply,
    alternatizeUncurryFinLM_apply]
  change _ = (alternatizeUncurryFin (g x)) v
  have : g x = f x • f.smulRight ω := by
    ext y : 1
    exact mul_smul _ _ _
  rw [this, alternatizeUncurryFin_smul]

lemma D_wedge (β : W →ₗ[ℝ] F n) (f : W →ₗ[ℝ] ℝ) (ω : C W n p) :
    D β (wedge f ω) = - wedge f (D β ω) := by
  let g : W →ₗ[ℝ] W →ₗ[ℝ] C W n p := LinearMap.mk₂ ℝ
    (fun x y => f y • act β ω x + f x • act β ω y)
    (fun x y z => by simp only [map_add, smul_add, add_smul]; abel)
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, smul_add, mul_smul, smul_comm c (f y)])
    (fun x y z => by simp only [map_add, smul_add, add_smul]; abel)
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, smul_add, mul_smul, smul_comm c (f x)])
  have h := alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := g) (fun x y => by
      exact add_comm (G := C W n p) _ _)
  have h1 : act β (wedge f ω) + f.smulRight (D β ω) = alternatizeUncurryFinLM ∘ₗ g := by
    refine LinearMap.ext fun x => ?_
    have hg : g x = f.smulRight (act β ω x) + f x • act β ω := rfl
    have hw : (mul (β x)).compAlternatingMap (wedge f ω) = wedge f (act β ω x) := by
      ext v : 1
      rw [LinearMap.compAlternatingMap_apply, wedge_apply, wedge_apply, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      rfl
    change (mul (β x)).compAlternatingMap (wedge f ω) + f x • D β ω = alternatizeUncurryFin (g x)
    rw [hg, alternatizeUncurryFin_add, alternatizeUncurryFin_smul, hw]
    rfl
  rw [eq_neg_iff_add_eq_zero, ← h, ← h1, alternatizeUncurryFin_add]
  rfl

lemma curryLeft_wedge (f : W →ₗ[ℝ] ℝ) (ω : C W n (p + 1)) (z : W) :
    (wedge f ω).curryLeft z = f z • ω - wedge f (ω.curryLeft z) := by
  ext v : 1
  rw [curryLeft_apply_apply, sub_apply, wedge_apply, wedge_apply,
    Fin.sum_univ_succ, sub_eq_add_neg]
  congr 1
  · simp [Fin.removeNth_zero]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : (i.succ).removeNth (Matrix.vecCons z v) = Matrix.vecCons z (i.removeNth v) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Fin.removeNth_apply]
      · simp [Fin.removeNth_apply, Matrix.vecCons]
    rw [h, curryLeft_apply_apply]
    simp [pow_succ]

/-- Expanding an alternating form at `aᵢ + cᵢ z`: at most one `z` survives. -/
lemma map_add_smul_same (z : W) : ∀ (p : ℕ) (ω : C W n p) (a : Fin p → W) (c : Fin p → ℝ),
    ω (fun i => a i + c i • z) = ω a + ∑ i, c i • ω (Function.update a i z) := by
  intro p
  induction p with
  | zero =>
    intro ω a c
    simp only [univ_eq_empty, sum_empty, add_zero]
    congr 1
    exact Subsingleton.elim _ _
  | succ p ih =>
    intro ω a c
    have hcons : ∀ (x : W) (t : Fin p → W), ω (Fin.cons x t) = ω.curryLeft x t := fun x t => rfl
    have e1 : (fun i => a i + c i • z) =
        Fin.cons (a 0 + c 0 • z) (fun i => Fin.tail a i + Fin.tail c i • z) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.tail]
    have e0 : ω a = ω.curryLeft (a 0) (Fin.tail a) := by
      rw [← hcons, Fin.cons_self_tail]
    have es : ∀ i : Fin p, ω (Function.update a i.succ z) =
        ω.curryLeft (a 0) (Function.update (Fin.tail a) i z) := by
      intro i
      rw [← hcons]
      congr 1
      conv_lhs => rw [← Fin.cons_self_tail a, ← Fin.cons_update]
    have ez : ω (Function.update a 0 z) = ω.curryLeft z (Fin.tail a) := by
      rw [← hcons]
      congr 1
      conv_lhs => rw [← Fin.cons_self_tail a, Fin.update_cons_zero]
    have hz : ∀ i : Fin p, ω.curryLeft z (Function.update (Fin.tail a) i z) = 0 := by
      intro i
      rw [← hcons]
      exact ω.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    rw [e1, hcons, map_add, map_smul, add_apply, smul_apply,
      ih, ih, Fin.sum_univ_succ, e0, ez]
    simp only [es, hz, smul_zero, sum_const_zero, add_zero, Fin.tail]
    abel

lemma map_update_eq (ω : C W n (p + 1)) (z : W) (a : Fin (p + 1) → W) (i : Fin (p + 1)) :
    ω (Function.update a i z) = (-1 : ℝ) ^ (i : ℕ) • ω (Matrix.vecCons z (i.removeNth a)) := by
  have h : Function.update a i z = i.insertNth z (i.removeNth a) :=
    (Fin.insertNth_removeNth i z a).symm
  rw [h, map_insertNth, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

/-- Splitting a cochain along the symbol `z`. -/
lemma decomp (f : W →ₗ[ℝ] ℝ) (z : W) (ω : C W n (p + 1)) :
    ω = ω.compLinearMap (LinearMap.id - f.smulRight z) +
      wedge f ((ω.curryLeft z).compLinearMap (LinearMap.id - f.smulRight z)) := by
  set π : W →ₗ[ℝ] W := LinearMap.id - f.smulRight z with hπ
  ext v : 1
  have hv : (fun i => π (v i) + f (v i) • z) = v := by
    funext i
    simp [hπ]
  have hω := map_add_smul_same z (p + 1) ω (fun i => π (v i)) (fun i => f (v i))
  rw [hv] at hω
  rw [hω, add_apply, wedge_apply, compLinearMap_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_update_eq, smul_comm]
  congr 2

/-! ### Coefficient degree and exactness -/

/-- The cochain has all coefficients in degree `q`. -/
def Homog (q : ℕ) (ω : C W n p) : Prop := ∀ v M, M.card ≠ q → ω v M = 0

/-- `ω` of coefficient degree `q` is the differential of a cochain of degree `q - 1`
(and is zero in exterior degree `0`). -/
def Bdry (β : W →ₗ[ℝ] F n) (q : ℕ) : (p : ℕ) → C W n p → Prop
  | 0, ω => ω = 0
  | p + 1, ω => ∃ η : C W n p, D β η = ω ∧ ∀ v M, M.card + 1 ≠ q → η v M = 0

/-- The complex for `β` is exact in exterior degree `p` and coefficient degree `q`. -/
def Exact (β : W →ₗ[ℝ] F n) (p q : ℕ) : Prop :=
  ∀ ω : C W n p, Homog q ω → D β ω = 0 → Bdry β q p ω

/-! ### The coordinate forms -/

/-- Derivative with respect to the variable `j`. -/
def lower (j : Fin n) : A n →ₗ[ℝ] A n where
  toFun a M := if j ∈ M then 0 else a (insert j M)
  map_add' a b := by ext M; by_cases h : j ∈ M <;> simp [h]
  map_smul' c a := by ext M; by_cases h : j ∈ M <;> simp [h]

lemma lower_apply (j : Fin n) (a : A n) (M : Finset (Fin n)) :
    lower j a M = if j ∈ M then 0 else a (insert j M) := rfl

/-- The sign `+1` if `j ∉ M` and `-1` if `j ∈ M`. -/
def sig (j : Fin n) (M : Finset (Fin n)) : ℝ := if j ∈ M then -1 else 1

lemma lower_mul (j : Fin n) (u : F n) (a : A n) (M : Finset (Fin n)) :
    lower j (mul u a) M = mul u (lower j a) M + u j * (sig j M * a M) := by
  rw [lower_apply, sig]
  by_cases h : j ∈ M
  · rw [ite_eq_left h, ite_eq_left h, mul_apply, sum_eq_single_of_mem j h]
    · rw [lower_apply, ite_eq_right (notMem_erase j M), insert_erase h]
      ring
    · intro i _ hij
      rw [lower_apply, ite_eq_left (mem_erase.2 ⟨Ne.symm hij, h⟩), mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, mul_apply, mul_apply, sum_insert h, erase_insert h, one_mul,
      add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hij : j ≠ i := fun e => h (e ▸ hi)
    rw [lower_apply, ite_eq_right (fun hm => h (mem_of_mem_erase hm)), erase_insert_of_ne hij]

/-- The `j`th coordinate form. -/
abbrev e (j : Fin n) : F n := Pi.single j 1

lemma e_self (j : Fin n) : e j j = 1 := Pi.single_eq_same _ _

lemma e_ne {i j : Fin n} (h : i ≠ j) : e j i = 0 := Pi.single_eq_of_ne h _

lemma lower_mul_e (j : Fin n) (a : A n) (M : Finset (Fin n)) :
    lower j (mul (e j) a) M = if j ∈ M then 0 else a M := by
  rw [lower_apply]
  split_ifs with h
  · rfl
  · rw [mul_apply, sum_eq_single_of_mem j (mem_insert_self _ _)]
    · rw [erase_insert h, e_self, one_mul]
    · intro i _ hij
      rw [e_ne hij, zero_mul]

/-- The contracting homotopy. -/
def hom (ω : C (F n) n (p + 1)) : C (F n) n p :=
  ∑ j, (lower j).compAlternatingMap (ω.curryLeft (e j))

lemma hom_apply (ω : C (F n) n (p + 1)) (v : Fin p → F n) (M : Finset (Fin n)) :
    hom ω v M = ∑ j, lower j (ω (Matrix.vecCons (e j) v)) M := by
  rw [hom, _root_.sum_apply, Finset.sum_apply]
  simp [curryLeft_apply_apply]

lemma hom_add (ω θ : C (F n) n (p + 1)) : hom (ω + θ) = hom ω + hom θ := by
  ext v M
  simp [hom_apply, sum_add_distrib]

lemma hom_smul (c : ℝ) (ω : C (F n) n (p + 1)) : hom (c • ω) = c • hom ω := by
  ext v M
  simp [hom_apply, mul_sum]

lemma hom_homog {ω : C (F n) n (p + 1)} (hω : Homog q ω) (v : Fin p → F n)
    (M : Finset (Fin n)) (hM : M.card + 1 ≠ q) : hom ω v M = 0 := by
  rw [hom_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [lower_apply]
  split_ifs with h
  · rfl
  · exact hω _ _ (by rwa [card_insert_of_notMem h])

lemma D_homog (β : W →ₗ[ℝ] F n) (η : C W n p) (q : ℕ)
    (hη : ∀ v M, M.card + 1 ≠ q → η v M = 0) : Homog q (D β η) := by
  intro v M hM
  rw [D_apply, Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, mul_apply, sum_eq_zero, smul_zero]
  intro j hj
  rw [hη _ _ (by rwa [card_erase_add_one hj]), mul_zero]

/-- The Laplacian is diagonal on coordinate tuples. -/
lemma laplacian (ω : C (F n) n (p + 1)) (k : Fin (p + 1) → Fin n)
    (M : Finset (Fin n)) :
    hom (D LinearMap.id ω) (fun i => e (k i)) M + D LinearMap.id (hom ω) (fun i => e (k i)) M
      = ((∑ j : Fin n, if j ∈ M then (0 : ℝ) else 1) - ∑ i, sig (k i) M)
        * ω (fun i => e (k i)) M := by
  set v : Fin (p + 1) → F n := fun i => e (k i) with hv
  have h1 : ∀ j : Fin n, lower j (D LinearMap.id ω (Matrix.vecCons (e j) v)) M =
      (if j ∈ M then 0 else ω v M) -
      lower j (D LinearMap.id (ω.curryLeft (e j)) v) M := by
    intro j
    rw [← curryLeft_apply_apply, D_curryLeft, sub_apply, map_sub, Pi.sub_apply,
      LinearMap.compAlternatingMap_apply, LinearMap.id_apply, lower_mul_e]
  have h2 : ∀ j : Fin n, lower j (D LinearMap.id (ω.curryLeft (e j)) v) M =
      (∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) *
        mul (v i) (lower j (ω (Matrix.vecCons (e j) (i.removeNth v)))) M) +
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) *
        (v i j * (sig j M * ω (Matrix.vecCons (e j) (i.removeNth v)) M)) := by
    intro j
    rw [D_apply, map_sum, Finset.sum_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, LinearMap.id_apply, lower_mul, curryLeft_apply_apply,
      smul_eq_mul, mul_add]
  have h3 : D LinearMap.id (hom ω) v M =
      ∑ j : Fin n, ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) *
        mul (v i) (lower j (ω (Matrix.vecCons (e j) (i.removeNth v)))) M := by
    rw [D_apply, sum_comm, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    have : hom ω (i.removeNth v) =
        ∑ j, lower j (ω (Matrix.vecCons (e j) (i.removeNth v))) := by
      ext N
      rw [hom_apply, Finset.sum_apply]
    rw [LinearMap.id_apply, this, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
  have h4 : ∑ j : Fin n, ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) *
        (v i j * (sig j M * ω (Matrix.vecCons (e j) (i.removeNth v)) M))
      = ∑ i, sig (k i) M * ω v M := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (k i) (mem_univ _)]
    · have : ω v = (-1 : ℝ) ^ (i : ℕ) • ω (Matrix.vecCons (e (k i)) (i.removeNth v)) := by
        rw [← map_update_eq]
        congr 1
        exact (Function.update_eq_self i v).symm
      rw [this]
      simp only [hv, e_self, Pi.smul_apply, smul_eq_mul]
      ring
    · intro j _ hj
      simp [hv, e_ne hj]
  rw [hom_apply, sum_congr rfl fun j _ => h1 j, sum_sub_distrib,
    sum_congr rfl fun j _ => h2 j, sum_add_distrib, h3, h4, sub_mul, sum_mul, sum_mul]
  have : ∀ j : Fin n, (if j ∈ M then (0 : ℝ) else 1) * ω v M = if j ∈ M then 0 else ω v M := by
    intro j
    split_ifs <;> simp
  rw [sum_congr rfl fun j _ => this j]
  ring

lemma exact_id (p q : ℕ) (h : p + q < n) : Exact (LinearMap.id : F n →ₗ[ℝ] F n) p q := by
  intro ω hω hD
  cases p with
  | zero =>
    change ω = 0
    ext v M : 2
    rw [zero_apply, Pi.zero_apply]
    by_cases hM : M.card = q
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ M := by
        by_contra hc
        push Not at hc
        have : M = univ := eq_univ_of_forall hc
        rw [this, card_univ, Fintype.card_fin] at hM
        omega
      have h0 := congrFun (DFunLike.congr_fun hD (fun _ => e j)) (insert j M)
      rw [D_apply, Fin.sum_univ_one] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, LinearMap.id_apply,
        zero_apply, Pi.zero_apply] at h0
      rw [mul_apply, sum_eq_single_of_mem j (mem_insert_self _ _)] at h0
      · rw [erase_insert hj, e_self, one_mul] at h0
        have hv : (Fin.removeNth (0 : Fin 1) fun _ => e j) = v := Subsingleton.elim _ _
        rwa [hv] at h0
      · intro i _ hij
        rw [e_ne hij, zero_mul]
    · exact hω v M hM
  | succ p =>
    let Z : Submodule ℝ (C (F n) n (p + 1)) :=
      { carrier := {θ | Homog q θ ∧ D LinearMap.id θ = 0}
        add_mem' := fun {a b} ha hb =>
          ⟨fun v M hM => by simp [ha.1 v M hM, hb.1 v M hM], by rw [D_add, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨fun v M _ => by simp, D_zero _⟩
        smul_mem' := fun c a ha =>
          ⟨fun v M hM => by simp [ha.1 v M hM], by rw [D_smul, ha.2, smul_zero]⟩ }
    let L : Z →ₗ[ℝ] Z :=
      { toFun := fun θ => ⟨D LinearMap.id (hom θ.1),
          D_homog _ _ _ (fun v M hM => hom_homog θ.2.1 v M hM), D_D _ _⟩
        map_add' := fun a b => by
          ext1
          change D _ (hom (a.1 + b.1)) = D _ (hom a.1) + D _ (hom b.1)
          rw [hom_add, D_add]
        map_smul' := fun c a => by
          ext1
          change D _ (hom (c • a.1)) = c • D _ (hom a.1)
          rw [hom_smul, D_smul] }
    have : FiniteDimensional ℝ (C (F n) n (p + 1)) :=
      FiniteDimensional.of_injective
        (LinearMap.mk ⟨fun θ : C (F n) n (p + 1) => θ.toMultilinearMap, fun _ _ => rfl⟩
          (fun _ _ => rfl))
        (fun a b hab => AlternatingMap.coe_multilinearMap_injective hab)
    have inj : Function.Injective L := by
      intro a b hab
      have hab' : D LinearMap.id (hom a.1) = D LinearMap.id (hom b.1) :=
        congrArg Subtype.val hab
      obtain ⟨θ, hθ1, h0⟩ : ∃ θ : Z, θ.1 = a.1 - b.1 ∧ D LinearMap.id (hom θ.1) = 0 := by
        refine ⟨⟨a.1 - b.1, fun v M hM => ?_, ?_⟩, rfl, ?_⟩
        · simp [a.2.1 v M hM, b.2.1 v M hM]
        · rw [D_sub, a.2.2, b.2.2, sub_self]
        · have : hom (a.1 - b.1) = hom a.1 - hom b.1 := by
            rw [eq_sub_iff_add_eq, ← hom_add, sub_add_cancel]
          change D LinearMap.id (hom (a.1 - b.1)) = 0
          rw [this, D_sub, hab', sub_self]
      apply Subtype.ext
      rw [← sub_eq_zero, ← hθ1]
      refine (Pi.basisFun ℝ (Fin n)).ext_alternating fun k hk => ?_
      have hk' : (fun i => (Pi.basisFun ℝ (Fin n)) (k i)) = fun i => e (k i) := by
        funext i
        exact Pi.basisFun_apply ℝ (Fin n) (k i)
      rw [hk']
      ext M
      change θ.1 (fun i => e (k i)) M = 0
      by_cases hM : M.card = q
      · have hl := laplacian θ.1 k M
        have z : hom (0 : C (F n) n (p + 1 + 1)) = 0 := by
          ext v N
          simp [hom_apply]
        rw [θ.2.2, h0, z] at hl
        simp only [zero_apply, Pi.zero_apply, add_zero] at hl
        refine (mul_eq_zero.1 hl.symm).resolve_left (ne_of_gt ?_)
        have c1 : (∑ j : Fin n, if j ∈ M then (0 : ℝ) else 1) = (n : ℝ) - q := by
          have : ∀ j : Fin n, (if j ∈ M then (0 : ℝ) else 1) = 1 - if j ∈ M then 1 else 0 := by
            intro j
            split_ifs <;> simp
          rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_boole]
          simp [hM]
        have c2 : ∑ i : Fin (p + 1), sig (k i) M ≤ (p : ℝ) + 1 := by
          calc ∑ i : Fin (p + 1), sig (k i) M ≤ ∑ _i : Fin (p + 1), (1 : ℝ) :=
                sum_le_sum fun i _ => by unfold sig; split_ifs <;> norm_num
            _ = (p : ℝ) + 1 := by simp
        have c3 : (p : ℝ) + 1 + q < n := by exact_mod_cast h
        rw [c1]
        linarith
      · exact θ.2.1 _ _ hM
    have surj : Function.Surjective L := (LinearMap.injective_iff_surjective (K := ℝ) (V := Z) (f := L)).1 inj
    obtain ⟨θ, hθ⟩ := surj ⟨ω, hω, hD⟩
    exact ⟨hom θ.1, congrArg Subtype.val hθ, fun v M hM => hom_homog θ.2.1 v M hM⟩

/-! ### Changing the list of forms -/

lemma exact_equiv (β : W →ₗ[ℝ] F n) (g : V ≃ₗ[ℝ] W) (p q : ℕ) (h : Exact β p q) :
    Exact (β ∘ₗ (g : V →ₗ[ℝ] W)) p q := by
  intro ω hω hD
  set ω' : C W n p := ω.compLinearMap (g.symm : W →ₗ[ℝ] V) with hω'
  have back : ω = ω'.compLinearMap (g : V →ₗ[ℝ] W) := by
    ext v : 1
    simp [hω']
  have hD' : D β ω' = 0 := by
    have : β = (β ∘ₗ (g : V →ₗ[ℝ] W)) ∘ₗ (g.symm : W →ₗ[ℝ] V) := by
      ext x : 1
      simp
    rw [this, hω', ← D_comp, hD]
    ext v
    simp
  have hH : Homog q ω' := fun v M hM => hω _ M hM
  have := h ω' hH hD'
  cases p with
  | zero =>
    change ω = 0
    change ω' = 0 at this
    rw [back, this]
    ext v
    simp
  | succ p =>
    obtain ⟨η, hη, hηq⟩ := this
    refine ⟨η.compLinearMap (g : V →ₗ[ℝ] W), ?_, fun v M hM => hηq _ M hM⟩
    rw [← D_comp, hη, ← back]

lemma D_sub_smulRight (β : W →ₗ[ℝ] F n) (f : W →ₗ[ℝ] ℝ) (u : F n) (ω : C W n p) :
    D (β - f.smulRight u) ω = D β ω - wedge f ((mul u).compAlternatingMap ω) := by
  ext v : 1
  rw [sub_apply, D_apply, D_apply, wedge_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [smul_sub]

/-- Dropping one independent form (a mapping cone argument). -/
lemma exact_restrict {H : Type*} [AddCommGroup H] [Module ℝ H] (β : W →ₗ[ℝ] F n)
    (ι : H →ₗ[ℝ] W) (π : W →ₗ[ℝ] H) (f : W →ₗ[ℝ] ℝ) (z : W)
    (hπι : π ∘ₗ ι = LinearMap.id) (hfι : f ∘ₗ ι = 0) (hfz : f z = 1)
    (hιπ : ι ∘ₗ π = LinearMap.id - f.smulRight z) (r : ℕ)
    (hβ : ∀ p q, p + q < r → Exact β p q) :
    ∀ q p, p + q + 1 < r → Exact (β ∘ₗ ι) p q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q IH =>
    intro p hpq ω hω hD
    have cid : ∀ (m : ℕ) (θ : C H n m), (θ.compLinearMap π).compLinearMap ι = θ := by
      intro m θ
      ext v : 1
      have : ∀ x, π (ι x) = x := fun x => LinearMap.congr_fun hπι x
      simp [this]
    have wzero : ∀ (m : ℕ) (θ : C W n m), (wedge f θ).compLinearMap ι = 0 := by
      intro m θ
      ext v : 1
      have : ∀ x, f (ι x) = 0 := fun x => LinearMap.congr_fun hfι x
      simp [wedge_apply, this]
    set Ω : C W n (p + 1) := wedge f (ω.compLinearMap π) with hΩ
    have hβ' : (β ∘ₗ ι) ∘ₗ π = β - f.smulRight (β z) := by
      rw [LinearMap.comp_assoc, hιπ]
      ext x : 1
      simp
    have hDω : D β (ω.compLinearMap π)
        = wedge f ((mul (β z)).compAlternatingMap (ω.compLinearMap π)) := by
      have h1 : D ((β ∘ₗ ι) ∘ₗ π) (ω.compLinearMap π) = 0 := by
        rw [← D_comp, hD]
        ext v
        simp
      rw [hβ', D_sub_smulRight, sub_eq_zero] at h1
      exact h1
    have hDΩ : D β Ω = 0 := by
      rw [hΩ, D_wedge, hDω, wedge_wedge, neg_zero]
    have hΩq : Homog q Ω := by
      intro v M hM
      rw [hΩ, wedge_apply, Finset.sum_apply]
      refine sum_eq_zero fun i _ => ?_
      simp [hω _ M hM]
    obtain ⟨Φ, hΦ, hΦq⟩ := hβ (p + 1) q (by omega) Ω hΩq hDΩ
    set α : C H n p := Φ.compLinearMap ι with hα
    have hDα : D (β ∘ₗ ι) α = 0 := by
      rw [hα, ← D_comp, hΦ, hΩ, wzero]
    have hαB : Bdry (β ∘ₗ ι) (q - 1) p α ∧ (q = 0 → α = 0) := by
      cases q with
      | zero =>
        have : α = 0 := by
          ext v M : 2
          exact hΦq _ M (by omega)
        refine ⟨?_, fun _ => this⟩
        cases p with
        | zero => exact this
        | succ p => exact ⟨0, by rw [D_zero, this], fun v M _ => by simp⟩
      | succ q =>
        refine ⟨IH q (by omega) p (by omega) α (fun v M hM => ?_) hDα, fun h => by omega⟩
        exact hΦq _ M (by omega)
    cases p with
    | zero =>
      change ω = 0
      have h1 : ω = (mul (β z)).compAlternatingMap α := by
        have h2 : (Ω.curryLeft z).compLinearMap ι = ω := by
          have : Ω.curryLeft z = ω.compLinearMap π := by
            ext v : 1
            rw [curryLeft_apply_apply, hΩ, wedge_apply, Fin.sum_univ_one]
            simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hfz]
            congr 1
          rw [this, cid]
        have h3 : (Ω.curryLeft z).compLinearMap ι = (mul (β z)).compAlternatingMap α := by
          ext v : 1
          rw [compLinearMap_apply, curryLeft_apply_apply, ← hΦ, D_apply, Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
            LinearMap.compAlternatingMap_apply, hα, compLinearMap_apply]
          congr 2
        rw [← h2, h3]
      have : α = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact hαB.2 h
        · exact hαB.1
      rw [h1, this]
      ext v
      simp
    | succ p =>
      set γ : C H n p := (Φ.curryLeft z).compLinearMap ι with hγ
      have h1 : ω = (mul (β z)).compAlternatingMap α - D (β ∘ₗ ι) γ := by
        have h2 : (Ω.curryLeft z).compLinearMap ι = ω := by
          rw [hΩ, curryLeft_wedge, hfz, one_smul]
          ext v : 1
          rw [compLinearMap_apply, sub_apply, ← compLinearMap_apply,
            cid, ← compLinearMap_apply (wedge f _), wzero, zero_apply, sub_zero]
        rw [← h2, ← hΦ, D_curryLeft]
        ext v : 1
        rw [compLinearMap_apply, sub_apply, sub_apply, hγ,
          ← D_comp]
        rfl
      have hγq : ∀ v M, M.card + 1 ≠ q → γ v M = 0 := fun v M hM => hΦq _ M hM
      obtain ⟨δ, hδ, hδq⟩ : ∃ δ : C H n p, D (β ∘ₗ ι) δ = (mul (β z)).compAlternatingMap α ∧
          ∀ v M, M.card + 1 ≠ q → δ v M = 0 := by
        cases q with
        | zero =>
          refine ⟨0, ?_, fun v M _ => by simp⟩
          rw [hαB.2 rfl, D_zero]
          ext v
          simp
        | succ q =>
          obtain ⟨ε, hε, hεq⟩ := hαB.1
          refine ⟨(mul (β z)).compAlternatingMap ε, ?_, fun v M hM => ?_⟩
          · rw [← hε]
            ext v : 1
            rw [LinearMap.compAlternatingMap_apply, D_apply, D_apply, map_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [LinearMap.compAlternatingMap_apply, map_smul, mul_comm']
          · rw [LinearMap.compAlternatingMap_apply, mul_apply]
            refine sum_eq_zero fun j hj => ?_
            have hc := card_erase_add_one hj
            rw [hεq _ _ (by omega), mul_zero]
      refine ⟨δ - γ, ?_, fun v M hM => ?_⟩
      · rw [D_sub, hδ, ← h1]
      · simp [hδq v M hM, hγq v M hM]

lemma exact_injective (d : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (β : W →ₗ[ℝ] F n), Function.Injective β →
    Module.finrank ℝ W + d = n → ∀ p q, p + q < Module.finrank ℝ W → Exact β p q := by
  induction d with
  | zero =>
    intro W _ _ _ β hβ hd p q hpq
    have hdim : Module.finrank ℝ W = Module.finrank ℝ (F n) := by
      rw [Module.finrank_fin_fun]
      omega
    let g := LinearMap.linearEquivOfInjective β hβ hdim
    have : β = LinearMap.id ∘ₗ (g : W →ₗ[ℝ] F n) := by
      ext x : 1
      rfl
    rw [this]
    exact exact_equiv _ g p q (exact_id p q (by omega))
  | succ d ih =>
    intro W _ _ _ β hβ hd p q hpq
    have hlt : Module.finrank ℝ (LinearMap.range β) < Module.finrank ℝ (F n) := by
      rw [LinearMap.finrank_range_of_inj hβ, Module.finrank_fin_fun]
      omega
    have hne : LinearMap.range β ≠ ⊤ := by
      intro h
      rw [h, finrank_top] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨z, hz⟩ : ∃ z, z ∉ LinearMap.range β := by
      by_contra hc
      push Not at hc
      exact hne (Submodule.eq_top_iff'.2 hc)
    let β' : W × ℝ →ₗ[ℝ] F n := β.coprod (LinearMap.toSpanSingleton ℝ (F n) z)
    have hβ' : Function.Injective β' := by
      refine (injective_iff_map_eq_zero β').2 ?_
      rintro ⟨x, t⟩ h
      have h' : β x + t • z = 0 := by simpa [β'] using h
      by_cases ht : t = 0
      · subst ht
        rw [zero_smul, add_zero] at h'
        have : x = 0 := hβ (by rw [h', _root_.map_zero])
        simp [this]
      · refine absurd ?_ hz
        refine ⟨(-t⁻¹) • x, ?_⟩
        rw [map_smul, eq_neg_of_add_eq_zero_left h', smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ ht, one_smul]
    have hfin : Module.finrank ℝ (W × ℝ) = Module.finrank ℝ W + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have IH := ih (W × ℝ) β' hβ' (by omega)
    have := exact_restrict β' (LinearMap.inl ℝ W ℝ) (LinearMap.fst ℝ W ℝ) (LinearMap.snd ℝ W ℝ)
      (0, 1) (by ext x; simp) (by ext x; simp) rfl (by ext x <;> simp)
      (Module.finrank ℝ (W × ℝ)) IH q p (by omega)
    have e : β' ∘ₗ LinearMap.inl ℝ W ℝ = β := by
      ext x : 1
      simp [β']
    rwa [e] at this

/-- The degree estimate, for an arbitrary list of forms of rank `rank β`. -/
theorem exact_of_lt_rank (k : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (β : W →ₗ[ℝ] F n), Module.finrank ℝ (LinearMap.ker β) = k →
    ∀ p q, p + q < Module.finrank ℝ (LinearMap.range β) → Exact β p q := by
  induction k with
  | zero =>
    intro W _ _ _ β hk p q hpq
    have hβ : Function.Injective β := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.finrank_eq_zero.1 hk
    rw [LinearMap.finrank_range_of_inj hβ] at hpq
    have hle := LinearMap.finrank_le_finrank_of_injective hβ
    rw [Module.finrank_fin_fun] at hle
    exact exact_injective (n - Module.finrank ℝ W) W β hβ (by omega) p q hpq
  | succ k ih =>
    intro W _ _ _ β hk p q hpq
    have hne : LinearMap.ker β ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hk
      omega
    obtain ⟨z, hzk, hz0⟩ := (LinearMap.ker β).exists_mem_ne_zero_of_ne_bot hne
    rw [LinearMap.mem_ker] at hzk
    obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℝ] ℝ, f z = 1 := by
      obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℝ W, g z ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hz0 ((Module.forall_dual_apply_eq_zero_iff ℝ z).1 hc)
      exact ⟨(g z)⁻¹ • g, by simp [hg]⟩
    let H := LinearMap.ker f
    let ι : H →ₗ[ℝ] W := H.subtype
    let π : W →ₗ[ℝ] H := (LinearMap.id - f.smulRight z).codRestrict H (fun x => by
      simp [H, hf])
    have hιπ : ι ∘ₗ π = LinearMap.id - f.smulRight z := by
      ext x : 1
      rfl
    have hβπ : (β ∘ₗ ι) ∘ₗ π = β := by
      rw [LinearMap.comp_assoc, hιπ]
      ext x : 1
      simp [hzk]
    have hrange : LinearMap.range (β ∘ₗ ι) = LinearMap.range β := by
      refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
      conv_lhs => rw [← hβπ]
      exact LinearMap.range_comp_le_range _ _
    have hker : Module.finrank ℝ (LinearMap.ker (β ∘ₗ ι)) = k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker β
      have h2 := LinearMap.finrank_range_add_finrank_ker (β ∘ₗ ι)
      have h3 := LinearMap.finrank_range_add_finrank_ker f
      have hf1 : LinearMap.range f = ⊤ := by
        refine LinearMap.range_eq_top.2 fun t => ⟨t • z, by simp [hf]⟩
      rw [hf1, finrank_top, Module.finrank_self] at h3
      rw [hrange] at h2
      change 1 + Module.finrank ℝ H = _ at h3
      omega
    have IH : ∀ p q, p + q < Module.finrank ℝ (LinearMap.range β) → Exact (β ∘ₗ ι) p q := by
      intro p q h
      exact ih H (β ∘ₗ ι) hker p q (by rwa [hrange])
    intro ω hω hD
    have pull : ∀ (m : ℕ) (θ : C H n m), D β (θ.compLinearMap π)
        = (D (β ∘ₗ ι) θ).compLinearMap π := by
      intro m θ
      rw [D_comp, hβπ]
    have push_π : ∀ (m : ℕ) (θ : C W n m), (θ.compLinearMap ι).compLinearMap π
        = θ.compLinearMap (LinearMap.id - f.smulRight z) := by
      intro m θ
      rw [← hιπ]
      rfl
    have hDα : D (β ∘ₗ ι) (ω.compLinearMap ι) = 0 := by
      rw [← D_comp, hD]
      ext v
      simp
    have hα := IH p q hpq (ω.compLinearMap ι) (fun v M hM => hω _ M hM) hDα
    cases p with
    | zero =>
      change ω = 0
      change ω.compLinearMap ι = 0 at hα
      ext v : 1
      have : v = ι ∘ (fun i : Fin 0 => (0 : H)) := Subsingleton.elim _ _
      rw [this]
      exact DFunLike.congr_fun hα _
    | succ p =>
      set γ : C H n p := (ω.curryLeft z).compLinearMap ι with hγ
      have hDγ : D (β ∘ₗ ι) γ = 0 := by
        have h1 : D β (ω.curryLeft z) = 0 := by
          have h2 := D_curryLeft β ω z
          rw [hD, hzk] at h2
          have h3 : (mul (0 : F n)).compAlternatingMap ω = 0 := by
            ext v
            simp
          rw [h3, zero_sub] at h2
          have h4 : (0 : C W n (p + 1 + 1)).curryLeft z = 0 := by
            rw [curryLeft_zero]
            rfl
          rw [h4] at h2
          exact neg_eq_zero.1 h2.symm
        rw [hγ, ← D_comp, h1]
        ext v
        simp
      have hγB := IH p q (by omega) γ (fun v M hM => hω _ M hM) hDγ
      obtain ⟨α0, hα0, hα0q⟩ := hα
      obtain ⟨γ0, hγ0q, hγ0⟩ : ∃ γ0 : C W n p, D β γ0 = - wedge f (γ.compLinearMap π)
          ∧ ∀ v M, M.card + 1 ≠ q → γ0 v M = 0 := by
        cases p with
        | zero =>
          change γ = 0 at hγB
          refine ⟨0, ?_, fun v M _ => by simp⟩
          have : γ.compLinearMap π = 0 := by
            rw [hγB]
            ext v
            simp
          rw [D_zero, this, wedge_zero, neg_zero]
        | succ p =>
          obtain ⟨δ, hδ, hδq⟩ := hγB
          refine ⟨wedge f (δ.compLinearMap π), ?_, fun v M hM => ?_⟩
          · rw [D_wedge, pull, hδ]
          · rw [wedge_apply, Finset.sum_apply]
            refine sum_eq_zero fun i _ => ?_
            simp [hδq _ M hM]
      refine ⟨α0.compLinearMap π - γ0, ?_, fun v M hM => ?_⟩
      · rw [D_sub, pull, hα0, hγ0q, sub_neg_eq_add, hγ, push_π, push_π]
        exact (decomp f z ω).symm
      · rw [sub_apply, Pi.sub_apply, compLinearMap_apply, hα0q _ M hM,
          hγ0 _ M hM, sub_zero]

end Conjectures.SwitchingMainEigenvalues
