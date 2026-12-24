/- Reading edition
Shows matrix sums, adjoint actions, intertwining relations and derivation-compatible
parameter inputs are preserved under ring homomorphisms, yielding derivation frames on
étale specializations.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.PadicChartDescent
open Matrix PureShimura2.normProduct CompatibleTransport
open matrixSubring2 (isChartPlace IsCompatibleGauge EquivariantBasisChanges natSmulCancels UniformResiduesBelowDepth continuous_ad intervalGrading hbStep FrameChartExistence)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem map_sum_smul_matrix {ι : Type} [Fintype ι] (x : ι → B) (c : ι → SquareMatrix N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem ad_map (L : LieLattice2 N) (x : Vec2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem map_mulVec_comp7 (g : SquareMatrix N B) (x : Vec2 N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem adjoint_sum_smul {ι : Type} [Fintype ι] (c : Fin N → SquareMatrix N B) (z : ι → B) (x : ι → Vec2 N B) :
    continuous_ad c (∑ j, z j • x j) = ∑ j, z j • continuous_ad c (x j) := by
  simp only [continuous_ad, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem intertwining_map {c c' : Fin N → SquareMatrix N B} {g : SquareMatrix N B} (h : ∀ x, g * continuous_ad c x = continuous_ad c' (g *ᵥ x) * g) (x : Vec2 N B') :
    g.map ψ * continuous_ad (fun i => (c i).map ψ) x = continuous_ad (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, adjoint_sum_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mulVec_comp7]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, continuous_ad, map_sum_smul_matrix] at this
  exact this
theorem isTwistedDerivation_comp (d : Derivation ℤ B' B') : IsTwistedDerivation ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem derivation_algebraic_eq_zero2 [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : GradedPairingData} {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B}
include ψ in
theorem uniformResidues_map (h : UniformResiduesBelowDepth s B) : UniformResiduesBelowDepth s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show killingMatrix2 s.L B' = ψ.mapMatrix (killingMatrix2 s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem parameter_input_map (h : IsCompatibleGauge P φ g) : IsCompatibleGauge P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (intertwining_map ψ h.2.1 x).trans (congrArg (fun c => continuous_ad c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, isChartPlace.ad, continuous_ad, map_sum_smul_matrix, intervalGrading, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem equivariantBasisChanges_map2 {𝒬} (h : EquivariantBasisChanges P 𝒬 φ g) : EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨parameter_input_map ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, hbStep, hbStep, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem tailComplementSum_of_etale (de : existsWeightZeroQuotient) (e : IsEtaleCoordinates P.t) (o : P.withinBounds) (d : Derivation ℤ B B) : P.tailComplementSum φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (isTwistedDerivation_comp φ d)
end
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N p M : ℕ} {H : Transfer4.WeightedLieData s.N l} {v : Place2 p} {R : Type} [CommRing R]
  (δ : W.GaussianFiltrationData v M R)
structure ExpansionTermIndex (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → Vec2 s.N R) : Prop where
  du : DualCoordinates2 d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, IsTwistedDerivation ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, natSmulCancels (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem base_proof (de : existsWeightZeroQuotient) (co : FrameChartExistence) (A : W.FieldOfDefinition H N) : ∃ d a, ExpansionTermIndex δ d a := by
  obtain ⟨e, o, u, -⟩ := A.intervalProjection2 δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.inducedMap.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (uniformResidues_map δ.φ u) _ δ.iso.1).1 (d j) (tailComplementSum_of_etale de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, IsTwistedDerivation ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (adjoint_sum_smul (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [isChartPlace.localPairing, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), ad_map] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : natSmulCancels (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨tailComplementSum_of_etale de e o e', ch ψ _ (isTwistedDerivation_comp ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (uniformResidues_map (ψ.comp δ.φ) u) _ (parameter_input_map ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → Vec2 s.N R}
theorem ExpansionTermIndex.coeffs_and_derivations [Fact p.Prime] (b : ExpansionTermIndex δ d a₀) {a : GaussianRayAgreement v C s M} {ι : R →+* a.R} (h : Has2 a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (isTwistedDerivation_comp ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem GaussianFiltrationData.intervalProjection2 (hBridgeInput : EtaleCoordinateProperties) (A : W.FieldOfDefinition H N) (δ : W.GaussianFiltrationData v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    IsEtaleCoordinates (Subring.inclusion δ.hModLoc.le ∘ (W.P δ.j).t) :=
  have k := (hBridgeInput _ _ _ (A.intervalProjection2 δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.hModLoc.intervalProjection2
  ⟨(k _ _).1.1 δ.inducedMap.1, ((hBridgeInput _ _ _ e).2.2.2.1 _ _).1.1 δ.inducedMap.1, e⟩

end PureShimura2.extendLie.PadicChartDescent
