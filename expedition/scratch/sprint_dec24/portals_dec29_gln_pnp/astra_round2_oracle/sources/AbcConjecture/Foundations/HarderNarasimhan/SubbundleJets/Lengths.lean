module

public import AbcConjecture.Foundations.HarderNarasimhan.FormFamilies
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_finset_inf.trans (by simp)

theorem map_iSup {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    PP.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (gc_map_comap t)

theorem eq_of_le_of_length_le {A B : M.Sub ι} (h : A ≤ B) (h' : lg B ≤ lg A) : A = B :=
  ValLat.eq_of_le_of_val_le (L := M.Sub ι) h h'

theorem map_add_le (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (act_add s t x).symm⟩

theorem map_sum_le {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem length_map_of_ker_eq_bot {t : Matrix κ ι K} (ht : comap t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    lg (M := M) (A.map t) = lg A := by
  rw [length_eq_map_add_ker t A, ht, inf_bot_eq, length_bot₂, add_zero]

theorem ker_eq_bot_of_det [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap t (⊥ : M.Sub ι) = ⊥ :=
  ker_eq_bot (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comap_map_of_det [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap t = A := by
  rw [comap_map, ker_eq_bot_of_det ht, sup_bot_eq]

theorem comap_eq_map_inv [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap t = A.map t⁻¹ :=
  (map_eq_comap (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem map_comap_of_det [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap t).map t = A := by
  rw [comap_eq_map_inv ht, map_map, Matrix.mul_nonsing_inv t ht.isUnit, PP.Sub.map_one]

theorem length_eq_length_map_add_length_comap {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap t (⊥ : M.Sub κ) = ⊥) (hJ : comap J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    lg B = lg (M := M) (B.map J) + lg (M := M) (B.comap t) := by
  rw [length_eq_map_add_ker J B, hJ, inf_comm, ← map_comap, length_map_of_ker_eq_bot ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def blockSum (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap (sel K (f j))

theorem mem_blockSum {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (blockSum f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [blockSum, mem_iInf, mem_comap_selection_iff]

theorem blockSum_inf (A B : ∀ j, M.Sub (τ j)) :
    blockSum f A ⊓ blockSum f B = blockSum f fun j => A j ⊓ B j :=
  ext_mem fun x => by simp only [mem_inf, mem_blockSum, forall_and]

theorem map_le_blockSum {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ blockSum f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_blockSum f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem act_eq_sum_blocks (t : Matrix κ ι K) (x : ι → M.W) :
    act M.W t x = ∑ j, act M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, act_apply, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem blockSum_map_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (blockSum f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_eq_sum_blocks hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (mem_blockSum f).1 hx j, rfl⟩

open Classical in
private theorem length_blockSum_insert (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    lg (blockSum f fun i => if i ∈ insert j s then A i else ⊥) =
      lg (A j) + lg (blockSum f fun i => if i ∈ s then A i else ⊥) := by
  rw [length_eq_map_add_ker (sel K (f j))]
  congr 2
  · refine le_antisymm (map_le_iff.2 fun x hx => mem_comap_selection_iff.2 ?_) fun y hy => ?_
    · simpa using (mem_blockSum f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine mem_map_selection_iff.2 ⟨x, (mem_blockSum f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine ext_mem fun x => ?_
    simp only [mem_inf, mem_blockSum, mem_comap_selection_iff]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem length_blockSum (A : ∀ j, M.Sub (τ j)) : lg (blockSum f A) = ∑ j, lg (A j) := by
  classical
  have h : ∀ s : Finset J, lg (blockSum f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, lg (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (blockSum f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => mem_bot.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (mem_bot.1 ((mem_blockSum f).1 hx p.1)) p.2
      simp [this, length_bot₂]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert length_blockSum_insert hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ A : M.Sub Unit, lg (M := N) (φ.app Unit A) = lg A)
include hφ

theorem length_hom_app (A : M.Sub ι) : lg (M := N) (φ.app ι A) = lg A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → lg (M := N) (φ.app ι A) = lg A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => mem_bot.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.app_bot, length_bot₂, length_bot₂]
    | insert j s _ ih =>
      intro A hA
      rw [length_eq_map_add_ker (sel K fun _ : Unit => j) A, length_eq_map_add_ker (sel K fun _ : Unit => j) (φ.app ι A), ← φ.app_map, hφ,
        ← ih (A ⊓ _), φ.app_inf, φ.app_comap, φ.app_bot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (mem_bot.1 (mem_comap_selection_iff.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := RkLat.map_iSup_of_directed (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [val_eq_length, length_hom_app φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end BundleJets
end HarderNarasimhan
end AbcFoundations
