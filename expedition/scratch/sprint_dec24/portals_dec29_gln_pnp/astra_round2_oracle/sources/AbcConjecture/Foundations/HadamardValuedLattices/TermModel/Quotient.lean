module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmoduleCalculus

@[expose] public section

noncomputable section
namespace AbcFoundations.Strict
open PP Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure PreModel (M : PP.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  ψ_inf : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  ψ_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.comap t) = (ψ B).comap (act F t)
  ψ_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (act F t) ⊔ ψ (⊥ : M.Sub κ)

namespace PreModel
variable {M : PP.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : PreModel M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ψ_mono {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.ψ_inf, inf_eq_left.2 h]

theorem ψ_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comap_zero (κ := ι) ⊥, P.ψ_comap, act_zero_eq, Submodule.comap_zero]

def ker : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_ψ_bot {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.ker := by
  rw [← Sub.pow_bot, Sub.pow_eq,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.ψ_inf P.ψ_top, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.ψ_comap, Submodule.mem_comap, act_sel_apply_eq_comp]
  rfl

abbrev W : Type u := F ⧸ P.ker

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.ker.mkQ.compLeft α

theorem q_surjective (α : Type) : Surjective (P.q α) := fun w => by
  choose v hv using fun i => P.ker.mkQ_surjective (w i)
  exact ⟨v, funext hv⟩

theorem ker_q : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_ψ_bot, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem q_act (t : Matrix κ ι R) (v : ι → F) : P.q κ (act F t v) = act P.W t (P.q ι v) := by
  funext k
  change P.ker.mkQ (act F t v k) = _
  simp only [act_apply, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_φ (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_q, sup_eq_left.2 (P.ψ_mono bot_le)]

theorem q_mem_φ {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_φ, Submodule.mem_comap]

theorem φ_le_iff {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_φ]

theorem φ_bot : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_q, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem φ_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, ψ_top, Submodule.map_top, LinearMap.range_eq_top.2 (P.q_surjective ι)]

theorem φ_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective ι w
  simp only [Submodule.mem_inf, q_mem_φ, P.ψ_inf]

theorem φ_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap t) = (P.φ B).comap (act P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective ι w
  simp only [Submodule.mem_comap, ← q_act, q_mem_φ, P.ψ_comap]

theorem φ_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (act P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.ψ_map t A hv)
    rw [← ker_q, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.q_mem_φ.2 ha, by rw [map_add, hz, add_zero, q_act]⟩
  · rw [Submodule.map_le_iff_le_comap, ← φ_comap, φ_le_iff]
    exact P.ψ_mono (Sub.map_le_iff.1 le_rfl)

theorem _root_.AbcFoundations.Strict.sup_eq_map_oplus {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (oplus A B).map (act W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, act_fromCols, act_one, mem_oplus_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem φ_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.oplus B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (sup_eq_map_oplus A.1 B.1)
  rw [e, φ_map, Sub.oplus_eq, φ_inf, φ_comap, φ_comap, sup_eq_map_oplus, act_sel_eq_funLeft, act_sel_eq_funLeft, oplus]

theorem isPositivePrimitiveSystem_range : IsPositivePrimitiveSystem R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.φ_bot⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.φ_inf A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.φ_sup A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.φ_map t A⟩
  comap_mem := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap t, P.φ_comap t B⟩

def model : PP.{u} R := PP.of P.W _ P.isPositivePrimitiveSystem_range

def hom : M.Hom P.model where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.φ_sup A B)
      map_inf' A B := Subtype.ext (P.φ_inf A B)
      map_top' := Subtype.ext P.φ_top
      map_bot' := Subtype.ext P.φ_bot }
  app_map t A := Subtype.ext (P.φ_map t A)
  app_comap t B := Subtype.ext (P.φ_comap t B)

theorem hom_surjective : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem hom_le_iff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.φ_le_iff

end PreModel
end AbcFoundations.Strict
