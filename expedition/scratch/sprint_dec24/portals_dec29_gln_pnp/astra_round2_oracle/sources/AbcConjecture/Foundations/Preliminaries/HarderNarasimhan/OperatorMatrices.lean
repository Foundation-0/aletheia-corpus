module

public import AbcConjecture.Foundations.HarderNarasimhan.FormFamilies

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace FrobeniusContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem low_of_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem low_of_ne {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact low_of_lt (h hf)

theorem low_mul {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := low_of_ne fun hne => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hne)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem low_X_pow {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := low_of_lt (by simpa using h)

theorem natDegree_linearPoly_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (rowLinearForm g i).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_linearPoly_pow_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (rowLinearForm g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natDegree_linearPoly_le g i)

def bas (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := rowLinearForm g 0 ^ j * rowLinearForm g 1 ^ (e - 1 - j)

theorem low_snd (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (rowLinearForm g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  low_of_lt (by have := natDegree_linearPoly_pow_le g 1 (e - 1 - j); omega)

theorem low_bas (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (bas g e j).degree < e :=
  low_mul (natDegree_linearPoly_pow_le g 0 j) (low_snd g h) (by omega)

theorem exists_eq_sum_bas {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • bas g e j := by
  have hu : IsUnit (formMat g e).det := (formMat_det hg e).isUnit
  refine ⟨(formMat g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (formMat g e).mulVec ((formMat g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [formMat, bas, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (low_bas g j.2) n hn, smul_zero]).symm

def vec (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def opMat (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem vec_smul (e : ℕ) (c : K) (f : K[X]) (w : M.W) : vec e (c • f) w = c • vec e f w := by
  funext r; simp [vec, mul_smul]
theorem vec_sum {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    vec e (∑ j ∈ s, f j) w = ∑ j ∈ s, vec e (f j) w := by
  funext r; simp [vec, finsetSum_coeff, Finset.sum_smul]

theorem mulBy_eq (u : K[X]) (e e' : ℕ) : mulBy u e e' = opMat (LinearMap.mulLeft K u) e e' := rfl

theorem sum_coeff_op (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem act_opMat_vec (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    act M.W (opMat T e e') (vec e f w) = vec e' (T f) w := by
  funext r
  simp only [act_apply, opMat, vec, ← mul_smul, ← Finset.sum_smul, sum_coeff_op T hf]

theorem opMat_mul (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    opMat S e' e'' * opMat T e e' = opMat (S ∘ₗ T) e e'' := by
  ext r i
  exact sum_coeff_op S (h i i.2) r

theorem map_opMat_map (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (opMat T e e')).map (opMat S e' e'') = A.map (opMat (S ∘ₗ T) e e'') := by
  rw [PP.Sub.map_map, opMat_mul S T e'' h]

theorem map_mulBy_map (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (mulBy u e e')).map (mulBy v e' e'') = A.map (mulBy (v * u) e e'') := by
  rw [mulBy_eq, mulBy_eq, mulBy_eq, map_opMat_map _ _ _ fun i hi => low_mul le_rfl (low_X_pow hi) h,
    LinearMap.mulLeft_mul]

theorem opMat_id (e : ℕ) : opMat (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [opMat, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem opMat_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    opMat (∑ j ∈ s, T j) e e' = ∑ j ∈ s, opMat (T j) e e' := by
  ext r i
  simp [opMat, finsetSum_coeff, Matrix.sum_apply]

theorem act_sum {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    act M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, act M.W (t j) x := by
  funext r
  simp only [act_apply, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem act_formMat (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    act M.W (formMat g e) x = ∑ i : Fin e, vec e (bas g e i) (x i) := by
  funext r
  simp only [act_apply, Finset.sum_apply]
  rfl

def flag (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (directSumSub fun j : Fin e => A j).map (formMat g e)

theorem flag_one (A : ℕ → M.Sub Unit) (e : ℕ) : flag 1 A e = directSumSub fun j : Fin e => A j := by
  rw [flag, formMat_one, PP.Sub.map_one]

theorem vec_bas_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : vec e (bas g e j) w ∈ (flag g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (mem_directSumSub _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [act_formMat, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [vec, h]

theorem vec_mem_flag {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    vec e (rowLinearForm g 0 ^ i * f) w ∈ (flag g A e).1 := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_bas hg hf
  rw [Finset.mul_sum, vec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : rowLinearForm g 0 ^ i * bas g (e - i) j = bas g e (i + j) := by
    rw [bas, bas, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, vec_smul, this]
  exact Submodule.smul_mem _ _ (vec_bas_mem g A (by omega) (hw _ (by omega)))

theorem flag_map_le (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → vec e' (T (bas g e i)) w ∈ B.1) :
    (flag g A e).map (opMat T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [act_formMat, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [act_opMat_vec T e' (low_bas g i.2)]
  exact h i i.2 _ ((mem_directSumSub _ _).1 hx i)

theorem flag_map_le_flag (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (bas g e i) = rowLinearForm g' 0 ^ σ i * f) :
    (flag g A e).map (opMat T e e') ≤ flag g' A' e' := by
  refine flag_map_le g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact vec_mem_flag hg' A' (fun r hr => hA i r hr hw) hf

theorem map_mulBy_one {a : Fam M} (h : a.Mul) {e e' : ℕ} (he : e ≤ e') : (a e).map (mulBy 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [mulBy_eq, LinearMap.mulLeft_one, opMat_id, PP.Sub.map_one]
  | succ n hn ih =>
    have := (PP.Sub.map_mono _ ih).trans (h 0 1 n)
    rw [mulLin_eq, map_mulBy_map _ _ _ (by simpa using hn)] at this
    simpa using this

theorem map_mulBy_X_pow {a : Fam M} (h : a.Mul) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (mulBy (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using map_mulBy_one h he
  | succ i ih =>
    have := (PP.Sub.map_mono _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [mulLin_eq, map_mulBy_map _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem map_mulBy {a : Fam M} (h : a.Mul) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (mulBy u e e') ≤ a e' := by
  have : mulBy u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • mulBy (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [mulBy, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, mulBy, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, act_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [act_smul]
  exact Submodule.smul_mem _ _ (map_mulBy_X_pow h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end FrobeniusContact
end HarderNarasimhan
end AbcFoundations
