/- Reading edition
Uses algebraicity of torsion values to show that an imported model respects diagonal
torsion and conjugates under the Galois action. Concludes with an algebraic chart
realizing the model over an isomorphic abelian variety.
-/

import P.Periods.P.PeriodEquivalenceAndProjectivePresentations
import P.Periods.G.GaloisTransportOfLatticeThetaValues
import P.AdditionalResults.C.CountableCoverOfGaloisStabilizers
import P.AdditionalResults.T.ThetaTorsionAutRealization

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K CategoryTheory AlgebraicGeometry

variable {K : ComplexSubfield} [NumberField K] {A A' : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem ThetaCoverData.ProjectiveEmbedding.tor (h : X.ProjectiveEmbedding ψ f Λ)
    (hTorsionAlg : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : Torsion5.ThetaCoordinateProperties e Λ f := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => exists_preimage_of_isAlgebraic e
    (hTorsionAlg i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem ThetaCoverData.ProjectiveEmbedding.quadratic_packing_normal_form (h : X.ProjectiveEmbedding ψ f Λ) (s : X.IsAdapted5 ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : Torsion5.IsAutConjugate f σ.1 (remaining_condition X.Ω a) (remaining_condition X.Ω a') := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (remaining_condition X.Ω (n • b')) (remaining_condition X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.galois_one σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem ThetaCoverData.ProjectiveEmbedding.exists_galois_action_on_torsion (h : X.ProjectiveEmbedding ψ f Λ) (s : X.IsAdapted5 ψ) (tor : Torsion5.ThetaCoordinateProperties e Λ f) (σ : Γ) :
    ∃ φ, Torsion5.RealizesAutAction (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨γ, hγ⟩ := Transcendence.exists_aut_intertwining_embeddings e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine diagonalEqualizer.RowIndex.exists_hom_realizing_aut_action tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.quadratic_packing_normal_form s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.quadratic_packing_normal_form s n₀ ha ha', h.quadratic_packing_normal_form s n₀ hb hb', h.quadratic_packing_normal_form s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem exists_model_of_compatible_data [Fintype ι] (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement) {F : UniformizationData A e g}
    {X : ThetaCoverData g k _ _} (cover : F.IsUniformizedBy X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.IsAdapted5 ψ) (h : X.ProjectiveEmbedding ψ f Λ)
    (hTorsionAlg : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : AbelianVariety3 K) (c : importedCharts A'.X ι), Isomorphic2 A A' ∧
      (∀ y : ι → AlgNumbers, (e ∘ y = fun i => ψ i 0) → c.IsChartCoordinates (0 : GeometricPoint2 A').schemeHom y) ∧
      ∀ y : ι → AlgNumbers, (∃ P : GeometricPoint2 A', c.IsChartCoordinates P.schemeHom y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) hTorsionAlg
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelian_variety_uniformization K fun σ hσ =>
    h.exists_galois_action_on_torsion s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (remaining_condition X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → AlgNumbers) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : Hypotheses.GeometricPoint2 B, c.FieldInequalityAt Q.schemeHom y ∧ Hypotheses.CoordinateFamily.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (algebraMap K AlgNumbers) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, Hypotheses.CoordinateFamily.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.isomorphic_of_equivariant_period_equiv F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.is_galois_of_algebraic_alg_closed (g := γ) hσ (hQ'.trans ha') _).2 (h.quadratic_packing_normal_form s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (CoordinateFamily.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap2 (σ : ℂ →+* ℂ) ≫ specMap2 e ≫ Q.schemeHom = specMap2 e ≫ specMap2 (γ.1 : AlgNumbers →+* AlgNumbers) ≫ Q.schemeHom
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap2 · ≫ Q.schemeHom) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := Torsion5.map_injective_of_injective2 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (Hypotheses.CoordinateFamily.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (Torsion5.ProjectiveCoordCover.FieldInequalityAt.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end PeriodLatticeRealization
