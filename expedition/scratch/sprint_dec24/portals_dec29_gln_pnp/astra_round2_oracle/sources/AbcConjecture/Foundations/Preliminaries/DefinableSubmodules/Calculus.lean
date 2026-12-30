module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
universe u

open Classical in
def selectionMatrix₂ (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem selectionMatrix_map₂ {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (selectionMatrix₂ R f).map φ = selectionMatrix₂ S f := by
  ext k i; simp only [selectionMatrix₂, Matrix.map_apply]; split_ifs <;> simp
theorem selectionMatrix_mul₂ {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    selectionMatrix₂ R f * t = t.submatrix f id := by
  classical
  ext k m; simp [selectionMatrix₂, Matrix.mul_apply]
theorem selectionMatrix_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : selectionMatrix₂ R f * (selectionMatrix₂ R f).transpose = 1 := by
  ext k m; simp [selectionMatrix_mul₂, selectionMatrix₂, Matrix.one_apply, hf.eq_iff]
theorem sum_selectionMatrix_prod (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (selectionMatrix₂ R fun i : ι => (i, j)).transpose * selectionMatrix₂ R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, selectionMatrix₂, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem sum_selectionMatrix_unit (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (selectionMatrix₂ R fun _ : Unit => j).transpose * selectionMatrix₂ R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, selectionMatrix₂, Matrix.one_apply, @eq_comm _ i']

section Act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem act_selectionMatrix (f : κ → ι) (x : ι → W) : act W (selectionMatrix₂ R f) x = fun k => x (f k) := by
  classical
  funext k; simp [act_apply, selectionMatrix₂]
end Act

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, mem_inf, ih]

theorem map_comap_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t ≤ B := map_le_iff_le_comap.2 le_rfl
theorem le_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap t := map_le_iff_le_comap.1 le_rfl
theorem map_inf_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_mono t inf_le_left) (map_mono t inf_le_right)
theorem map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [act_smul, map_smul]⟩
theorem ker_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot.2 <| by
    rw [← act_one (R := R) x, ← h, act_mul, mem_bot.1 (mem_comap.1 hx), LinearMap.map_zero]
theorem map_top [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨act M.W s y, mem_top _, by rw [← act_mul, h, act_one]⟩
theorem map_split [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap (1 - t * s) ⊥ ⊓ A.comap s := by
  refine ext_mem fun y => ?_
  simp only [mem_map, mem_inf, mem_comap, mem_bot, act_sub, act_one, act_mul, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← act_mul s, h, act_one]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem mem_comap_selectionMatrix {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap (selectionMatrix₂ R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_comap, act_selectionMatrix]

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pow.2 fun k => ?_
  have : (fun _ : Unit => act M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [act_apply]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_pow.1 hx i)
theorem map_pow [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (map_pow_le t U) <| by
    rw [← map_one (pow κ U), ← h, ← map_map]
    exact map_mono t (map_pow_le s U)
theorem pow_unit (U : M.Sub Unit) : pow Unit U = U :=
  ext_mem fun x => by rw [mem_pow]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.oplus A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).oplus (A'.map t') := by
  refine ext_mem fun y => ?_
  simp only [mem_map, mem_oplus, act_fromBlocks, act_zero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem map_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.oplus A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine ext_mem fun y => ?_
  simp only [mem_map, mem_oplus, mem_sup, act_fromCols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem pi_eq_inf {J : Type} [Fintype J] (A : J → M.Sub ι) :
    pi A = Finset.univ.inf fun j => (A j).comap (selectionMatrix₂ R fun i => (i, j)) :=
  ext_mem fun x => by simp only [mem_pi, mem_finset_inf, mem_comap, Finset.mem_univ, forall_true_left, act_selectionMatrix]
theorem inf_comap_le [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, act M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, act M.W (I j) (act M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [act_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, act_add, act_mul, ih]
  rw [← act_one (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, mem_finset_inf.1 hx j hj, rfl⟩
theorem map_le_pi {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (selectionMatrix₂ R fun i => (i, j)).transpose ≤ pi A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pi.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [act_apply, selectionMatrix₂, h] using hx
  · simp only [act_apply, selectionMatrix₂, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem map_le_inf_comap (U : ι → M.Sub Unit) (j : ι) : (U j).map (selectionMatrix₂ R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap (selectionMatrix₂ R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf.2 fun j' _ => mem_comap_selectionMatrix.2 ?_
  by_cases h : j' = j
  · simpa [act_apply, selectionMatrix₂, h] using hx
  · simp only [act_apply, selectionMatrix₂, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end PP.Sub

end AbcFoundations
