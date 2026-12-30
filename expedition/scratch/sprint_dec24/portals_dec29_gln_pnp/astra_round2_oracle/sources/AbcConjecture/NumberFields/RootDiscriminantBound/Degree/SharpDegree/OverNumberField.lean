import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.PlaneSum
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.LocalIndices
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.MatrixImages

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

section Cut
variable {A : Arith} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem comap_amplify_inclRight (X : A.M.Sub ((ι ⊕ κ) × n)) :
    PP.Sub.comap (intCastMatrix₂ ℚ (amplify n (inrMatrix ι κ))) X = Arith.flat (Arith.perm (Equiv.sumProdDistrib ι κ n) X) := by
  refine PP.Sub.ext_mem fun y => ?_
  simp only [PP.Sub.mem_comap, DegreeOverProof.act_amplify, IntegerMatrixVolume.act_inclRight, IntegerMatrixVolume.mem_perm]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem img_amplify_projLeft (X : A.M.Sub ((ι ⊕ κ) × n)) :
    Arith.img (amplify n (fstProjMatrix ι κ)) X = Arith.sharp (Arith.perm (Equiv.sumProdDistrib ι κ n) X) := by
  refine PP.Sub.ext_mem fun y => ?_
  dsimp only [Arith.img]
  rw [PP.Sub.mem_map, PP.Sub.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), IntegerMatrixVolume.mem_perm.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [DegreeOverProof.act_amplify, IntegerMatrixVolume.act_projLeft]
  · rintro ⟨x, hx, rfl⟩
    rw [IntegerMatrixVolume.mem_perm] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [DegreeOverProof.act_amplify, IntegerMatrixVolume.act_projLeft]
end Cut

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} (built : IsBuiltOn (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem tau_amplify_planePart (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau (amplify (Plane F) t) (planePart built e S) = 2 * finrank ℚ F * B.tau t S := by
  simp only [Arith.tau, Arith.tauAt_eq, tauAtE_amplify_planePart, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ArithOver.tau, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def sharpDegreeOver (d : Degree A) (he : IsPlaneBasis e) : DegreeOver d B where
  deg S := d.deg (planePart built e S) / (2 * finrank ℚ F)
  summable t S hS := DegreeOverProof.extendedTorsion_ne_top built d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (word_planePart built e hS)) (by positivity)
  oplus S S' hS hS' := by
    rw [planePart_oplus, d.reindex _ _ (Arith.word_osum_of_word (word_planePart built e hS) (word_planePart built e hS')),
      d.oplus _ _ (word_planePart built e hS) (word_planePart built e hS'), add_div]
  reindex f S hS := by
    rw [planePart_perm, d.reindex _ _ (word_planePart built e hS)]
  act g := fun S hS => by
    rw [planePart_act, d.act _ _ (word_planePart built e hS)]
  img g S hS hg := by
    have hD := DegreeOverProof.finrank_pos' (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (Plane F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.img (amplify (Plane F) g) (planePart built e S) (word_planePart built e hS)
      (DegreeOverProof.amplify_injective hg)
    rw [← planePart_map_castMatrix, DegreeOverProof.supNorm_amplify, DegreeOverProof.sumLogRowSupport_amplify,
      tau_amplify_planePart, length_planePart, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := DegreeOverProof.finrank_pos' (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := word_planePart built e hS
    have h := d.cut _ (Arith.word_map (bijectionMatrix ℚ (Equiv.sumProdDistrib _ _ (Plane F))) hX)
    rw [d.reindex _ _ hX, DegreeOverProof.torsion_projLeft_perm, tau_amplify_planePart, ← comap_amplify_inclRight,
      ← img_amplify_projLeft, ← planePart_comap_castMatrix, ← planePart_map_castMatrix] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  img_over g S c hS hg hc := sharp_img_over_le built e d he g S c hS hg hc
  deg_ext U hU := by
    rw [planePart_ext, IntegerMatrixVolume.deg_pi d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := DegreeOverProof.finrank_pos' (𝔽 := F)
    push_cast
    field_simp
    ring

theorem sharpDegreeOver_deg (d : Degree A) (he : IsPlaneBasis e) (S : B.M.Sub ι) :
    (sharpDegreeOver built e d he).deg S = d.deg (planePart built e S) / (2 * finrank ℚ F) :=
  rfl

end SharpDegreeProof

end AbcNumberFields.DegreeFree
