import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.PlanePairs

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type} [Fintype ι]
  [Fintype ι']

private theorem act_planeChangeInv_inl (f : ι → ι') (y : ι' × Plane F → W) (a : ι × Fin (finrank ℚ F)) :
    act W (intCastMatrix₂ ℚ (planeChangeInv ω e ι')) y (Sum.inl (f a.1, a.2)) =
      act W (intCastMatrix₂ ℚ (planeChangeInv ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [act_apply, intCastMatrix₂, Matrix.map_apply, planeChangeInv, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem act_planeChangeInv_inr (f : ι → ι') (y : ι' × Plane F → W) (a : ι × Fin (finrank ℚ F)) :
    act W (intCastMatrix₂ ℚ (planeChangeInv ω e ι')) y (Sum.inr (f a.1, a.2)) =
      act W (intCastMatrix₂ ℚ (planeChangeInv ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [act_apply, intCastMatrix₂, Matrix.map_apply, planeChangeInv, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem map_planeChange_eq_comap {M : PP.{0} ℚ} (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    PP.Sub.map (intCastMatrix₂ ℚ (planeChange ω e ι)) Z = PP.Sub.comap (intCastMatrix₂ ℚ (planeChangeInv ω e ι)) Z := by
  classical
  exact PP.Sub.map_eq_comap (by rw [← IntegerMatrixVolume.cast_mul, planeChange_mul_planeChangeInv, IntegerMatrixVolume.cast_one])
    (by rw [← IntegerMatrixVolume.cast_mul, planeChangeInv_mul, IntegerMatrixVolume.cast_one]) Z

end Helpers

private theorem mem_act_of_forall_mem {M : PP.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit) (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) : (fun _ : Unit => act M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => act M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [act_apply, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} (built : IsBuiltOn (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem planePart_oplus (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    planePart built e (S.oplus S' : B.M.Sub (ι ⊕ κ)) =
      Arith.perm (Equiv.sumProdDistrib ι κ (Plane F)).symm (Arith.subDirectSum (planePart built e S) (planePart built e S')) := by
  unfold planePart
  rw [DegreeOverProof.e_oplus built.st]
  dsimp only [Arith.img, Arith.subDirectSum]
  rw [map_planeChange_eq_comap, map_planeChange_eq_comap, map_planeChange_eq_comap]
  refine PP.Sub.ext_mem fun y => ?_
  rw [IntegerMatrixVolume.mem_perm, PP.Sub.mem_oplus, PP.Sub.mem_comap, PP.Sub.mem_comap, PP.Sub.mem_comap, PP.Sub.mem_oplus,
    PP.Sub.mem_oplus, PP.Sub.mem_oplus, IntegerMatrixVolume.mem_perm, IntegerMatrixVolume.mem_perm, PP.Sub.mem_oplus, PP.Sub.mem_oplus]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    act_planeChangeInv_inl ω e (Sum.inl : ι → ι ⊕ κ), act_planeChangeInv_inl ω e (Sum.inr : κ → ι ⊕ κ),
    act_planeChangeInv_inr ω e (Sum.inl : ι → ι ⊕ κ), act_planeChangeInv_inr ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem planePart_act (g : GG Name) (S : B.M.Sub ι) :
    planePart built e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (planePart built e S) := by
  unfold planePart
  rw [built.act, ← InvariantDegree.app_directSum]
  exact ((A.act.hom g).app_map _ _).symm

theorem planePart_ext (U : A.M.Sub Unit) : planePart built e (B.ext U) = PP.Sub.pi fun _ : Plane F => U := by
  classical
  unfold planePart
  rw [built.e_ext]
  dsimp only [Arith.img, Arith.subDirectSum]
  rw [map_planeChange_eq_comap]
  refine PP.Sub.ext_mem fun y => ?_
  rw [PP.Sub.mem_comap, PP.Sub.mem_oplus, PP.Sub.mem_pi, PP.Sub.mem_pi, PP.Sub.mem_pi]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => act A.M.W (intCastMatrix₂ ℚ (planeChangeInv ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : act A.M.W (intCastMatrix₂ ℚ (planeChange ω e Unit)) (act A.M.W (intCastMatrix₂ ℚ (planeChangeInv ω e Unit)) y) = y := by
      rw [act_act, ← IntegerMatrixVolume.cast_mul, planeChange_mul_planeChangeInv, IntegerMatrixVolume.cast_one, act_one]
    rw [← hy]
    exact mem_act_of_forall_mem U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => mem_act_of_forall_mem U _ y hz (Sum.inl ((), q)),
      fun q => mem_act_of_forall_mem U _ y hz (Sum.inr ((), q))⟩

end SharpDegreeProof

end AbcNumberFields.DegreeFree
