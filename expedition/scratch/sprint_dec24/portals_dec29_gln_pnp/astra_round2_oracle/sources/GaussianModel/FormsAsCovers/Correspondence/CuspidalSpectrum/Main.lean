import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.Projection
import GaussianModel.AllRanks.Zeta.EulerProduct.LeadingForms

namespace FormsAsCovers.Close
open NumberField Filter AutomorphicGLn.Statement
open FormsOfAllRanks.Statement (Eigenform)

theorem exists_form {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (K : F.SatisfiesClassicalTheorems) {n : ℕ} (two : 2 ≤ n)
    (f : Eigenform n k) : ∃ σ, ∀ᶠ v in cofinite, F.α σ v = Statement.params f v := by
  obtain ⟨⟨P⟩, V, A⟩ := K
  have c : Grand.Cusp.IsForm f.S f.α f.φ := ⟨(Grand.Cusp.isCuspForm_iff.1 f.cusp).2, f.satake⟩
  obtain ⟨τ, central⟩ := Grand.Jacquet.exists_twist c f.cusp.ne_zero
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
  obtain ⟨σ, e⟩ := Spectrum.exists_projection P A two (Grand.Jacquet.isForm_twisted c τ)
    (Function.ne_iff.2 ⟨g, mul_ne_zero (Complex.exp_ne_zero _) ne⟩) central
  obtain ⟨σ', -, h, -⟩ := P.twist σ (-τ)
  refine ⟨σ', f.S.eventually_cofinite_notMem.mono fun v o => ?_⟩
  rw [h, e v o, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Function.comp, Grand.Jacquet.twisted, mul_right_comm, show ResidueFieldSize v = GaussianFoundations.Ideles.pnorm v from rfl,
    ← Complex.cpow_add _ _ (Grand.Jacquet.pnorm_ne_zero v)]
  simp

end FormsAsCovers.Close
