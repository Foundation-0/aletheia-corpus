import PCurvature.TraceFormula.DeterminantalWeights.JordanDecomposition
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

namespace PCurvatureTheory.Trace.Weights

open Matrix

variable {R K J ι : Type*} [CommRing R] [Field K] [Algebra K R] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem engel [Nonempty ι] (W : Submodule K (Matrix ι ι K)) (lie : ∀ y ∈ W, ∀ z ∈ W, y * z - z * y ∈ W) (nil : ∀ y ∈ W, IsNilpotent y) :
    ∃ v ≠ 0, ∀ y ∈ W, y *ᵥ v = 0 := by
  let L : LieSubalgebra K (Matrix ι ι K) := ⟨W, fun hy hz => lie _ hy _ hz⟩
  have : LieModule.IsNilpotent L (ι → K) := (LieModule.isNilpotent_iff_forall' (R := K)).2 fun y => (nil y y.2).map toLinAlgEquiv'
  have := LieModule.nontrivial_max_triv_of_isNilpotent K L (ι → K)
  obtain ⟨v, hv⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L (ι → K))
  exact ⟨v, by simpa using hv, fun y hy => v.2 ⟨y, hy⟩⟩

def stab (c : (J → ι) → K) : Submodule K (J → Matrix ι ι K) := LinearMap.ker (vecMulBilin K K c ∘ₗ sumMap)

def form : LinearMap.BilinForm K (J → Matrix ι ι K) :=
  (LinearMap.mul K _).compr₂ (∑ j, traceLinearMap ι K K ∘ₗ LinearMap.proj j)

def radical (c : (J → ι) → K) : Submodule K (J → Matrix ι ι K) := stab c ⊓ form.orthogonal (stab c)

variable {c : (J → ι) → K} {y z : J → Matrix ι ι K}

theorem mem_stab : y ∈ stab c ↔ c ᵥ* tensorSum y = 0 := .rfl

theorem form_apply (y z : J → Matrix ι ι K) : form y z = ∑ j, (y j * z j).trace := by simp [form]

theorem form_comm (y z : J → Matrix ι ι K) : form y z = form z y := by simp only [form_apply, trace_mul_comm (y _)]

theorem bracket_mem_stab (hy : y ∈ stab c) (hz : z ∈ stab c) : y * z - z * y ∈ stab c := by
  rw [mem_stab] at *
  rw [← sumMap_apply, map_sub]
  simp [← tensorSum_bracket, vecMul_sub, ← vecMul_vecMul, hy, hz]

theorem bracket_mem_radical (hy : y ∈ stab c) (hz : z ∈ radical c) : y * z - z * y ∈ radical c := by
  refine ⟨bracket_mem_stab hy hz.1, fun w hw => Eq.trans ?_ (hz.2 _ (bracket_mem_stab hw hy))⟩
  simp only [form_apply, Pi.sub_apply, Pi.mul_apply, mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (w _) (z _)]

theorem vecMul_scalars (c : (J → ι) → K) (a : J → K) : c ᵥ* tensorSum (fun j => scalar ι (a j)) = (∑ j, a j) • c := by
  ext
  simp [tensorSum_diagonal, vecMul_diagonal, mul_comm]

theorem nilpotent_of_radical [CharZero K] [IsAlgClosed K] (hy : y ∈ radical c) (j : J) : IsNilpotent (y j) := by
  have p j := (nonempty_jordan (y j)).some
  refine (p j).nilpotent fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  have mem := eigen_of_sum p (c := c) (χ := 0) (fun x => f x) (by simp) (by simpa using mem_stab.1 hy.1)
  have zero := congrArg f ((form_comm _ _).trans (hy.2 _ (mem_stab.2 (mem.trans (by simp)))))
  have sq (x : K) : f (x * f x) = f x * f x := by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul]
  simp only [form_apply, Jordan.trace_mul_fn, map_sum, sq, map_zero, ← Fintype.sum_prod_type'] at zero
  exact (Finset.sum_mul_self_eq_zero_iff _ _).1 zero (j, i) (Finset.mem_univ _)

theorem map_mul_const (l : Module.Dual K R) (A : Matrix ι ι R) (B : Matrix ι ι K) : (A * B.map (algebraMap K R)).map l = A.map l * B := by
  ext
  simp [mul_apply, mul_comm (A _ _), ← Algebra.smul_def, mul_comm (B _ _)]

theorem map_const_mul (l : Module.Dual K R) (A : Matrix ι ι R) (B : Matrix ι ι K) : (B.map (algebraMap K R) * A).map l = B * A.map l := by
  ext
  simp [mul_apply, ← Algebra.smul_def]

theorem ext_dual {A B : Matrix ι ι R} (h : ∀ l : Module.Dual K R, A.map l = B.map l) : A = B :=
  ext fun i j => Module.eval_apply_injective K (LinearMap.ext fun l => congrFun₂ (h l) i j)

structure Point (R : Type*) [CommRing R] [Algebra K R] (c : (J → ι) → K) where
  (γ δ : J → Matrix ι ι R)
  mul (j) : γ j * δ j = 1
  fix : (algebraMap K R ∘ c) ᵥ* tensor γ = algebraMap K R ∘ c

namespace Point

variable (g : Point R c) (l : Module.Dual K R)

def inv : Point R c := ⟨g.δ, g.γ, fun j => mul_eq_one_comm.1 (g.mul j), by
  simpa [tensor_inverse g.mul] using congrArg (· ᵥ* tensor g.δ) g.fix.symm⟩

def conj (y : J → Matrix ι ι K) : J → Matrix ι ι K := fun j => (g.δ j * (y j).map (algebraMap K R) * g.γ j).map l

theorem conj_mem (hy : y ∈ stab c) : g.conj l y ∈ stab c := by
  have base : (algebraMap K R ∘ c) ᵥ* tensorSum (fun j => (y j).map (algebraMap K R)) = 0 := by
    ext a
    rw [← tensorSum_map _ (map_add _), ← RingHom.map_vecMul, mem_stab.1 hy]
    simp
  have : (algebraMap K R ∘ c) ᵥ* tensorSum (fun j => g.inv.γ j * (y j).map (algebraMap K R) * g.inv.δ j) = 0 := by
    rw [tensorSum_conj g.inv.mul, ← vecMul_vecMul, ← vecMul_vecMul, g.inv.fix, base, zero_vecMul]
  unfold conj
  rw [mem_stab, ← tensorSum_map _ (map_add l)]
  ext a
  simpa [vecMul, dotProduct, ← Algebra.smul_def, inv] using congrArg l (congrFun this a)

theorem form_conj (y z : J → Matrix ι ι K) : form y (g.conj l z) = form (g.inv.conj l y) z := by
  simp only [form_apply, conj, inv, ← map_mul_const, ← map_const_mul, ← AddMonoidHom.map_trace]
  refine Finset.sum_congr rfl fun j _ => congrArg l ?_
  rw [← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

theorem eq_of_conj {j : J} {B C : Matrix ι ι K} (h : ∀ l, g.conj l y j * B = l 1 • C) : y j * (g.γ j).map l * B = (g.γ j).map l * C := by
  have : g.δ j * (y j).map (algebraMap K R) * g.γ j * B.map (algebraMap K R) = C.map (algebraMap K R) := ext_dual (K := K) fun l => by
    rw [map_mul_const]
    exact (h l).trans (by ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm])
  rw [← map_const_mul, ← map_mul_const, ← map_mul_const, ← this]
  simp only [← mul_assoc, g.mul, one_mul]

def Spans : Prop := ∀ j M, ∃ l : Module.Dual K R, (g.γ j).map l = M

variable {g} [CharZero K] [IsAlgClosed K]

theorem Spans.radical_eq (h : g.Spans) (hy : y ∈ radical c) : y = 0 := by
  ext j a b
  have : Nonempty ι := ⟨a⟩
  obtain ⟨v, hv, kill⟩ := engel ((radical c).map (LinearMap.proj j))
    (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact ⟨_, bracket_mem_radical hy.1 hz, rfl⟩)
    (by rintro _ ⟨y, hy, rfl⟩; exact nilpotent_of_radical hy j)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨l, hl⟩ := h j (single b i 1)
  have := g.eq_of_conj l (y := y) (j := j) (B := replicateCol ι v) (C := 0) fun l => by
    rw [← replicateCol_mulVec, kill (g.conj l y j)
      ⟨_, ⟨g.conj_mem l hy.1, fun z hz => (g.form_conj l z y).trans (hy.2 _ (g.inv.conj_mem l hz))⟩, rfl⟩]
    simp
  refine (mul_eq_zero_iff_right hi).1 ?_
  simpa [hl, mul_apply, single_apply, ite_and] using congrFun₂ this a a

theorem Spans.traceless (h : g.Spans) (hc : c ≠ 0) (hy : y ∈ stab c) : form y 1 = 0 := by
  have compl := (form.isCompl_orthogonal_iff_disjoint (W := stab c) fun y z e => (form_comm z y).trans e).2
    (Submodule.disjoint_def.2 fun y a b => h.radical_eq ⟨a, b⟩)
  obtain ⟨z, hz, w, hw, e⟩ := Submodule.mem_sup.1 (compl.sup_eq_top.ge (Submodule.mem_top (x := 1)))
  have dual {y} (hy : y ∈ stab c) : form y z = form y 1 := by rw [← e, map_add, show form y w = 0 from hw y hy, add_zero]
  have one (l) : g.conj l 1 = l 1 • 1 := by
    ext j a b
    simp [conj, show g.δ j * g.γ j = 1 from g.inv.mul j, one_apply, apply_ite l]
  have fixed (l) : g.conj l z = l 1 • z := sub_eq_zero.1 <| h.radical_eq ⟨sub_mem (g.conj_mem l hz) (Submodule.smul_mem _ _ hz), fun y hy => by
    change form _ _ = 0
    rw [map_sub, form_conj, dual (g.inv.conj_mem l hy), ← form_conj, one, map_smul, map_smul, dual hy, sub_self]⟩
  have scal (j) : z j ∈ Set.range (scalar ι) := mem_range_scalar_of_commute_single fun a b _ => by
    obtain ⟨l, hl⟩ := h j (single a b 1)
    simpa [hl, commute_iff_eq] using (g.eq_of_conj l (y := z) (j := j) (B := 1) (C := z j) (by simp [fixed])).symm
  choose a ha using scal
  obtain rfl := funext ha
  have sum : ∑ j, a j = 0 := (smul_eq_zero_iff_left hc).1 ((vecMul_scalars c a).symm.trans hz)
  suffices (fun j => scalar ι (a j)) = 0 by rw [← dual hy, this, map_zero]
  ext j i k
  have : Nonempty ι := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  have test := dual (mem_stab.2 ((vecMul_scalars c fun k => (if k = j then Fintype.card J else 0 : K) - 1).trans (by simp)))
  simp only [form_apply, Pi.one_apply, mul_one, scalar_apply, diagonal_mul_diagonal, trace_diagonal, Finset.sum_const, ← Finset.smul_sum] at test
  have : a j = 0 := by simpa [sub_mul, sum] using test
  simp [this]

theorem Spans.trace_eq (h : g.Spans) (hc : c ≠ 0) {χ : K} (hy : c ᵥ* tensorSum y = χ • c) : ∑ j, (y j).trace = Fintype.card ι * χ := by
  obtain ⟨a, rfl⟩ : ∃ a : J → K, ∑ j, a j = χ := by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
    · exact ⟨0, by simpa [tensorSum_eq, hc, eq_comm (b := χ)] using hy.symm⟩
    · exact ⟨Pi.single j χ, by simp⟩
  have := h.traceless hc (y := y - fun j => scalar ι (a j)) (LinearMap.sub_mem_ker_iff.2 (hy.trans (vecMul_scalars c a).symm))
  simpa [form_apply, sub_eq_zero, Finset.mul_sum] using this

end Point

end PCurvatureTheory.Trace.Weights
