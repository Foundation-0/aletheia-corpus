/- Reading edition
Defines presentations of submodule systems into a module, passes to a quotient killing the
bottom image, and shows this yields a transported submodule system with a surjective
homomorphism.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ModuleTheory
open SubmoduleModel Function
universe u

variable {R : Type} [CommRing R]

structure SubmodulePresentation (M : SubmoduleModel.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  map_inf2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  map_comap2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.comap2 t) = (ψ B).comap (act2 F t)
  map_le_sup_bot : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (act2 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmodulePresentation
variable {M : SubmoduleModel.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmodulePresentation M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_mono {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← map_inf2, inf_eq_left.mpr h])

theorem psi_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comap_zero2 (⊥ : M.Sub Unit), map_comap2, arithmeticAction_zero, Submodule.comap_zero]

private theorem psi_finset_inf {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.map_inf2⟩, P.psi_top⟩ : InfTopHom (M.Sub ι) _) s A

def botImageSubmodule : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_psi_bot_iff {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.botImageSubmodule := by
  rw [← Sub.pow_bot (ι := ι), Sub.pow_eq_finset_inf_comap, psi_finset_inf]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, map_comap2,
    Submodule.mem_comap, arithmeticAction_selection_apply]
  rfl

abbrev W : Type u := F ⧸ P.botImageSubmodule

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.botImageSubmodule.mkQ.compLeft α

theorem q_surjective (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.botImageSubmodule).comp_left

theorem ker_q : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, mem_psi_bot_iff, funext_iff]

theorem q_matrix_action (t : Matrix κ ι R) (v : ι → F) : P.q κ (act2 F t v) = act2 P.W t (P.q ι v) := by
  funext k
  simp [q, arithmeticAction_apply, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_phi_q (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_q, sup_eq_left.mpr (P.psi_mono bot_le)]

theorem q_mem_phi_iff {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, comap_phi_q]

theorem phi_le_iff_psi_le {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [comap_phi_q] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem phi_bot : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.ker_q.ge)

theorem phi_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top, Submodule.map_top, LinearMap.range_eq_top.mpr (P.q_surjective ι)]

theorem phi_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.q_surjective ι) (by simp [comap_phi_q, map_inf2])

theorem phi_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap2 t) = (P.φ B).comap (act2 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective ι w
  simp only [Submodule.mem_comap, ← q_matrix_action, q_mem_phi_iff, map_comap2]

theorem phi_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (act2 P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.map_le_sup_bot t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ act2 F t = act2 P.W t ∘ₗ P.q ι := LinearMap.ext (P.q_matrix_action t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.phi_bot.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← phi_comap]
    exact Submodule.map_mono (P.psi_mono (Sub.map_le_iff_le_comap2.mp le_rfl))

theorem _root_.AuxiliaryTheory.ModuleTheory.sup_eq_map_block_sum {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (blockSum A B).map (act2 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, mem_sumSubmodule, arithmeticAction_fromCols, arithmeticAction_one_apply]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem phi_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.blockSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.val_sup, Sub.val_map]; exact sup_eq_map_block_sum A.1 B.1)
  rw [h, phi_map, Sub.prod_eq_inf_comap, phi_inf, phi_comap, phi_comap, arithmeticAction_selection, arithmeticAction_selection, sup_eq_map_block_sum]
  rfl

theorem isSubmoduleSystem : IsSubmoduleSystem R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.phi_bot⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.phi_inf A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.phi_sup A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.phi_map t A⟩
  closedUnderReindexing := fun t _ ⟨B, hB⟩ => ⟨B.comap2 t, hB ▸ P.phi_comap t B⟩ }

def transportModel : SubmoduleModel.{u} R := SubmoduleModel.of_dist_le2 P.W _ P.isSubmoduleSystem

def hom : M.Hom P.transportModel where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_sup A B)
      map_inf' A B := Subtype.ext (P.phi_inf A B)
      map_top' := Subtype.ext P.phi_top
      map_bot' := Subtype.ext P.phi_bot }
  mapComm t A := Subtype.ext (P.phi_map t A)
  comapComm t B := Subtype.ext (P.phi_comap t B)

theorem hom_app_surjective : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem hom_app_le_iff_psi_le {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.phi_le_iff_psi_le

end SubmodulePresentation
end AuxiliaryTheory.ModuleTheory
