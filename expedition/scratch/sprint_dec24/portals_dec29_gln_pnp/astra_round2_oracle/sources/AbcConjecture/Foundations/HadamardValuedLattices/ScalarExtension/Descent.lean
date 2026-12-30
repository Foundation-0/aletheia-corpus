module

public import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.TensorColumns

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace AbcFoundations.ScalarExt
open PP
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def bc (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coord l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coord_smul] using hy _

omit [Fintype ι] in
theorem one_mem_baseChange₂ {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    one K' x ∈ bc K' A := fun l => by simp only [one, coord_tmul]; exact A.smul_mem (l 1) hx

structure Descends {M : PP.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  inj_mem : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, ret b π y ∈ X.1

namespace Descends
section PP
variable {M : PP.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem le_iff (h : Descends b S X) (h' : Descends b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => mem_of_forall_ret b fun π => h'.inj_mem _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := exists_retraction F K'
  rw [← ret_inj b π hπ x]
  exact h'.ret_mem _ (l (h.inj_mem x hx)) π

theorem left_unique (h : Descends b S X) (h' : Descends b S' X) : S = S' :=
  le_antisymm ((h.le_iff h').2 le_rfl) ((h'.le_iff h).2 le_rfl)

theorem right_unique (h : Descends b S X) (h' : Descends b S X') : X = X' :=
  le_antisymm ((h.le_iff h').1 le_rfl) ((h'.le_iff h).1 le_rfl)

theorem bot (b : Module.Basis n K F) : Descends b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.mem_bot.1 hx, inj_zero]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, ret_zero]; exact zero_mem _⟩

theorem inf (h : Descends b S X) (h' : Descends b S' X') : Descends b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.inj_mem x hx.1, h'.inj_mem x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem sup (h : Descends b S X) (h' : Descends b S' X') : Descends b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.mem_sup.1 hx
    rw [inj_add]
    exact Submodule.add_mem_sup (h.inj_mem a ha) (h'.inj_mem a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [ret_add]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : Descends b S X) (t : Matrix κ ι F) :
    Descends b (S.map (act _ (t.map (algebraMap F K')))) (X.map (regularRepMatrix₂ b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.inj_mem x hx, (inj_act b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (ret_act b π t y).symm⟩

theorem comap (h : Descends b T Y) (t : Matrix κ ι F) :
    Descends b (T.comap (act _ (t.map (algebraMap F K')))) (Y.comap (regularRepMatrix₂ b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← inj_act]; exact h.inj_mem _ hx,
    fun y hy π => by rw [Sub.mem_comap, ← ret_act]; exact h.ret_mem _ hy π⟩

theorem bc (b : Module.Basis n K F) (A : M.Sub ι) : Descends b (bc K' A.1) (Sub.pi fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.mem_pi.2 fun l => hy (form b π l)⟩
  rw [inj_eq_sum]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (one_mem_baseChange₂ (Sub.mem_pi.1 hx l))

theorem eq_map [DecidableEq ι] (h : Descends b S X) :
    S = (ScalarExt.bc K' X.1).map (act _ ((basisRow b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_forall_ret b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, one_mem_baseChange₂ (h.ret_mem y hy π), act_basisRow b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => mem_of_forall_ret b fun π => ?_
    rw [inj_eq_sum]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, act_basisRow]
    exact h.inj_mem _ (hy (form b π l))
end PP

theorem up {M : FiniteLengthSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : Descends b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), Descends c S Y ∧ Fintype.card n * FiniteLengthSystem.lg Y = Fintype.card m * FiniteLengthSystem.lg X := by
  classical
  have hX : (Sub.pi fun _ : n => X).map (regularRepMatrix₂ b (basisRow b ι)) = X :=
    ((bc b X).map (basisRow b ι)).right_unique (by rwa [← h.eq_map])
  have e : ((basisRow b ι).map φ).map (algebraMap E K') = (basisRow b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (bc (K' := K') c X).map ((basisRow b ι).map φ)
  rw [e, ← h.eq_map] at hY
  exact ⟨_, hY, by rw [length_regularMatrix_tower φ b c, hX]⟩
end Descends

section Bc
variable {M : PP.{u} K}

theorem baseChange_inf (A B : M.Sub ι) : bc K' (A ⊓ B).1 = bc K' A.1 ⊓ bc K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem baseChange_sub_top : bc K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem baseChange_sub_bot : bc K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := Descends.bc (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.pi_bot] at h
  exact h.left_unique (.bot _)

theorem baseChange_sub_sup (A B : M.Sub ι) : bc K' (A ⊔ B).1 = bc K' A.1 ⊔ bc K' B.1 := by
  have h := Descends.bc (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.pi_sup] at h
  exact h.left_unique ((Descends.bc _ A).sup (.bc _ B))

theorem baseChange_map₂ (t : Matrix κ ι K) (A : M.Sub ι) :
    bc K' (A.map t).1 = (bc K' A.1).map (act _ (t.map (algebraMap K K'))) := by
  have h := (Descends.bc (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [regularRepMatrix_algebraMap, pi_map] at h
  exact (Descends.bc _ _).left_unique h

theorem baseChange_sub_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    bc K' (B.comap t).1 = (bc K' B.1).comap (act _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [act_apply]
end Bc

end AbcFoundations.ScalarExt
