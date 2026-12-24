/- Reading edition
Combines finiteness, étale extension, Noetherian chart, and period coordinate inputs with
quasiperiodic lift properties to prove that tagged indices produce quasiperiodic lifts.
-/

import P.PureShimura.F.FiberwiseLiftTransport
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LargePrimeQuantifierCombinators
import P.PureShimura.U.UniversalChartLiftAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K LatticeModel.A
open Datum2 hiding mk
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : degreeFactor2 p W m} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {g g' G G' : SquareMatrix n A}
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : LevelStructure2 e L} {b b' : LevelStructure2 e L'} {c : LevelStructure2 e L''}
  {α α' β β' : SquareMatrix D.n ℚ} {U : LocalChart4 e} {A : Type} [CommRing A] {y y' y'' : Vec2 D.n ℝ} {k k' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {E E' : EnvironmentMatrix e}
  {ξ : a.R →+* e.w.V} {baseHom2 : a'.R →+* e.w.V} {Γ : SquareMatrix e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.KeyAssumptions e) (three_dvd_three_mul : 3 ∣ L)
include κ three_dvd_three_mul
omit three_dvd_three_mul
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (e3 : ChartDerivationBasis) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : SquareMatrix e.s.N U.S}
include ha' hb' e3 three_dvd_three_mul
omit κ ha hb ha' hb' e3 three_dvd_three_mul
theorem quasiperiodic_lift_from_tagged_index (output : boundedFiberWitnesses) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (quasiperiodic_lift_properties_of_inputs : QuasiperiodicLiftProperties2) : QuasiperiodicLiftFromTaggedIndex := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  (((core_structure_of_uniqueness output).conj2 (Q := fun {D _ _ _} _ => PureShimura2.E.SourceSlot D) (forAllLargePrimesEnv_of_forall fun D _ _ _ e s _ => (model_bound_of_growth_and_coordinates D _ s e.hundred_le_lam).1)).conj2 quasiperiodic_lift_properties_of_inputs).mono
    fun {D _ p _} e ⟨⟨κ, hDetermining⟩, quasiperiodic_lift_properties_of_inputs⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', hCoprimeAlt, h'⟩ r r'
      M hCoprime19 a ha a' ha' ξ baseHom2 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ IsBoundedIsogeny D D d β ∧ IsBoundedIsogeny D D d β' :=
    ⟨_, cd.mul_left hCoprimeAlt, X.hom_degree_mul h h'.1, mul_comm d' d ▸ X.hom_degree_mul h' h.1⟩
  obtain ⟨L, hLCoprimeP, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (hCoprime19.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← rational_action_mul, r, rational_action_mul] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, admissible_mul_inv h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := cast_val_of_dvd κ (ξ := z.comp x) hb ha hCoprime19 cd h hLCoprimeP l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := cast_val_of_dvd κ (ξ := z.comp x') hb' ha' hCoprime19 cd h' hLCoprimeP l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, complexDimension2, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : LocalChart4 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      harm U T π ∧ T.Db ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, hFirstExtension, rfl, rfl⟩ := ext κ m hb o quarterMin e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, complexDimension2, hSecondExtension, rfl, rfl⟩ := ext κ m' hb' o' quarterMin e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, complexDimension2, congrArg π.comp hFirstExtension.symm, hSecondExtension.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.coefficientSpace := (hm.comp_j_eq w).symm.trans s
  have fa := (quasiperiodic_lift_properties_of_inputs M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change IsSplitGadget e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have three_dvd_three_mul := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.pos_of_coprime hLCoprimeP))
  obtain ⟨_, hExtensionAux, k, fa⟩ := fiberwise_lift_restrict κ three_dvd_three_mul m hb m' hb' e3 (dvd_mul_right _ _) o o' complexDimension2 fa fun z j =>
    ⟨exists_point_after_specialization κ m e1 e2 e3 complexDimension2 s v z j, exists_point_after_specialization κ m' e1 e2 e3 complexDimension2 s v' z j⟩
  have t := gadget_pullback κ three_dvd_three_mul o o' (dvd_mul_right _ _) v v' t congr_refl2 (mul_supported (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (quasiperiodic_lift_properties_of_inputs L hLCoprimeP c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (filteredWindow s)
  obtain ⟨_, e', t', -⟩ := exists_translate_gadget t' v v'
  obtain rfl := gadget_param_unique κ three_dvd_three_mul hDetermining t t' e'
  obtain ⟨_, _, fa⟩ := fiberwise_lift_transport κ three_dvd_three_mul m ha m' ha' e3 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, gadget_transport κ three_dvd_three_mul cd l' h h' q q' r r' t congr_refl2 (mul_supported (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end PureShimura2.FrobeniusChartsAndTransfer.N
