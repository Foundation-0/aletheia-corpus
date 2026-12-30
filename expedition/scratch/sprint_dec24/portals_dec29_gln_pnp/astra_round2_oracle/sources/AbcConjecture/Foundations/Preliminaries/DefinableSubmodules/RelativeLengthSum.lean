module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

theorem act_blockDiagonal {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => act W (Matrix.blockDiagonal t) x (k, j)) = act W (t j) fun i => x (i, j) := by
  funext k
  simp [act_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem map_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (pi A).map (Matrix.blockDiagonal t) = pi fun j => (A j).map (t j) := by
  refine ext_mem fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi.2 fun j => ⟨_, mem_pi.1 hx j, (act_blockDiagonal t x j).symm⟩
  · choose x hx e using mem_pi.1 hy
    refine ⟨fun p => x p.2 p.1, mem_pi.2 hx, funext fun p => ?_⟩
    exact (congrFun (act_blockDiagonal t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem comap_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (pi B).comap (Matrix.blockDiagonal t) = pi fun j => (B j).comap (t j) :=
  ext_mem fun x => by simp only [mem_comap, mem_pi, act_blockDiagonal]

omit [Fintype κ] in
theorem act_mem {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => act M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => act M.W t x k) = ∑ i, act M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [act_apply]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end PP.Sub

namespace PreLen
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open PP PP.Sub

theorem sum_rel_le_rel_pow (U : M.toPP.Sub Unit) (V : J → M.toPP.Sub Unit) {X : M.toPP.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel_pi fun _ => U]
  refine le_trans ?_ (M.rel_map_le (selectionMatrix₂ R (Prod.snd : Unit × J → J)) _ _)
  refine (M.rel_mono_left (fun y hy => ?_) _).trans (M.rel_anti_right _ ?_)
  · exact ⟨fun j => y ((), j), mem_pow.2 (mem_pi.1 hy), act_selectionMatrix _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [act_selectionMatrix]
    exact mem_pi.2 (h x hx)
end PreLen

end AbcFoundations
