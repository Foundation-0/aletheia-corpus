import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace VolProj

theorem act_castMatrix_projLeft {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : act W (intCastMatrix₂ R (fstProjMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [act_apply, intCastMatrix₂, fstProjMatrix]

theorem act_castMatrix_inclRight {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : act W (intCastMatrix₂ R (inrMatrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [act_apply, intCastMatrix₂, inrMatrix]

theorem inf_ker_projLeft_eq_bot_oplus_comap (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ PP.Sub.comap (intCastMatrix₂ A.F (fstProjMatrix ι κ)) (⊥ : A.M.Sub ι) =
      PP.Sub.oplus (⊥ : A.M.Sub ι) (X.comap (intCastMatrix₂ A.F (inrMatrix ι κ))) := by
  ext x
  simp only [PP.Sub.coe_inf, Submodule.mem_inf, PP.Sub.mem_comap, PP.Sub.mem_oplus, PP.Sub.coe_bot,
    Submodule.mem_bot, act_castMatrix_projLeft, act_castMatrix_inclRight]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end VolProj

open VolProj in
theorem volProj : ∀ (_ : DegBotTop), VolProj := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hker := A.dg.oplus (⊥ : A.M.Sub ι) (X.comap (intCastMatrix₂ A.F (inrMatrix ι κ))) (PP.Word.bot ι) (PP.Word.comap _ hX)
  rw [(zero A).1] at hker
  rw [volume, inf_ker_projLeft_eq_bot_oplus_comap, hker]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
