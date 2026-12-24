/- Reading edition
Proves that optimal subvarieties inside a special set are finite in number and of bounded
complexity. It shows optimal sets are maximal weakly special and that complexity bounds
survive intersections.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialSubvarieties.L.LevelReductionAndIteratedGrowth
import P.SpecialSubvarieties.M.MinimalPrimeComplexityBound

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.OptimalFinitenessProof
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial PureShimuraBounds2.K Set EntrywiseAnalyticAt
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar coeffBound2 scaledThetaPairs)
open GrowthBounds (Le E)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open PureShimuraBounds2.K.P (predicate_bound_mono)

theorem hMax2 {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {SpecialSet2 : Set P → Prop} (n1 : Siegel2.F.hNPos4) (n : Siegel2.F.NoetherianClosedSystem X 𝓕)
    (o : Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V W) (l : IsLeast {S | SpecialSet2 S ∧ W ⊆ S} Z) : Maximal (fun Y => Siegel2.F.Subvariety2 X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, hFourth, hFifth⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (hFifth W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, SpecialSet2 S ∧ Y ⊆ S ∧ Siegel2.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ Siegel2.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := hFourth _ _ (l.2 ⟨r1, r2⟩)
  unfold Siegel2.F.sectionMassDefect at *
  omega
theorem complexity_inter {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : Siegel2.F.Closed2 X (coordForm Θ) V) (z : Z ⊆ X) (a : complementDigitSum Θ R V)
    (b : complementDigitSum Θ R Z) : complementDigitSum Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, hBoundedDef, s, -, hFormula⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, hYMem, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z hYMem, fun f i => ?_⟩, hYMem⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [hFormula, HasLocalProductExpansion.eval_smul_of_isHomogeneous11 h]; exact mul_eq_zero_of_right _ (hBoundedDef.2 _ i)
  rw [y2, HasLocalProductExpansion.eval_smul_of_isHomogeneous11 h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem sizeAtMost_mono4 {g r a b : ℕ} {B : MixedDatum g} {l : B.L r} (h : MixedDatum.SizeAtMost2 l a) (u : a ≤ b) : MixedDatum.SizeAtMost2 l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem complementDigitSum_mono {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : complementDigitSum Θ R V) (l : R ≤ R') : complementDigitSum Θ R' V := predicate_bound_mono h l
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable (a : OptimalSubvarietyInputs) (adjugateTracePairing : complexEquivalenceExtension) (defectIdeal : LatticeIndexBound) (algebraic_height_properties : algebraicHeightProperties) (kerFixedField : boundedPrimitiveElementStatement)
include a adjugateTracePairing defectIdeal algebraic_height_properties kerFixedField
theorem optimal_finite_and_bounded {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (hReindex : ∀ z k, θ z k = Θ z (ε k))
    (hCoordEq25 : coordForm θ = coordForm Θ) {𝒯} (hModel : Siegel2.F.ImportedModel X Θ 𝒯) {SpecialSet2 : Set P → Prop} {KernelTestBounds : Set P → ℕ → Prop} (sub : ∀ Z, SpecialSet2 Z → Siegel2.F.Closed2 X (coordForm θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → ZilberPink3.OptimalSubvarietyBounds2 X θ SpecialSet2 KernelTestBounds Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → KernelTestBounds Z ω → complementDigitSum Θ (F^[9] R) Z) (cl : Siegel2.F.Closed2 X (coordForm Θ) V) (v : complementDigitSum Θ R V) :
    {W | Siegel2.F.Optimal2 X (coordForm Θ) SpecialSet2 V W}.Finite ∧ {W | Siegel2.F.Optimal2 X (coordForm Θ) SpecialSet2 V W}.ncard ≤ hxPolar F R ∧
      ∀ W, Siegel2.F.Optimal2 X (coordForm Θ) SpecialSet2 V W → complementDigitSum Θ (hxPolar F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_mono_count γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : coeffBound2 (F^[3] R) (scaledThetaPairs V θ θ) := predicate_bound_mono (EntrywiseAnalyticAt.self adjugateTracePairing (exists_model_with_given_periods γ b 2) n n' ε.symm
    (fun p i => by rw [hReindex, ε.apply_symm_apply]) (complementDigitSum_mono v (up (m := 0) (by omega)))) (haStep γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, hGProp⟩ := integral_presentation_of_closed adjugateTracePairing (exists_model_with_given_periods γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) defectIdeal gp algebraic_height_properties kerFixedField (T := ∅) (fun _ => False.elim)
    (show Siegel2.F.Closed2 X (coordForm θ) V by rwa [hCoordEq25]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have hAIterLe : A 20 (F^[3] R) ≤ F^[6] R := haStep γ 3 le_rfl
  obtain ⟨ω, hOmegaProp, w⟩ := zp _ ((up (n := 3) (by omega)).trans (PureShimuraBounds2.AlgebraicHeight.le_ack_iterate2 20 _)) 1
    (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero ((exists_model_with_given_periods γ b 3).trans (PureShimuraBounds2.AlgebraicHeight.le_ack_iterate2 20 _))) 𝒢 g1 c _ _ g2
  have hLeIterSeven : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.pairSub (haStep γ 4 le_rfl)
  replace hOmegaProp : ω ≤ F^[8] R := le_trans (by exact_mod_cast hOmegaProp) (intStep γ b 7 (((hLeIterSeven.add hLeIterSeven).add (Le.discriminant_estimates_le_bound (a := 2))).pow (Le.pairSub (apply_le_iterate_succ5 γ hAIterLe))))
  rw [← hGProp, hCoordEq25] at w
  refine ⟨w.1, w.2.1.trans (hOmegaProp.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.hFieldInput _ _ _ _ 𝒯 hModel).1
  have hSub := sub Z z.1.1
  rw [hCoordEq25] at hSub
  have k : complementDigitSum Θ (A 9 (F^[9] R)) W := H.PeriodDomainPowers.composeLeft a.G.f.hNSucc a.G.f.hFieldInput defectIdeal _ _ _ _ 𝒯 _ _ _ hModel (exists_model_with_given_periods γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.hNSucc _ _ _ no).1 _ _ cl hSub) (hMax2 a.G.f.hNSucc no o z)
    (complexity_inter cl (fun _ m => hSub.elim fun _ u => (u.2.le m).1) (complementDigitSum_mono v (up (m := 0) (by omega))) (hs Z ω hOmegaProp d))
  exact complementDigitSum_mono k ((haStep γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem exp_mul_exp_heisenberg : FinitenessFromBounds := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv hLevel s Θ
  have γ := x.inducedMap.toMonotoneWithAckermannLowerBound
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_mono_count γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := exists_local_datum a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b hLevel.2 ((GrowthBounds.le_E 95 M).trans hLevel.1) (iterate_bound_step (m := 0) γ b le_rfl) (bounded_mono239 s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, IsAdmissibleExtension l y → MixedDatum.SizeAtMost2 l (F^[m + 1] R) → complementDigitSum Θ (F^[m + 1 + 1] R) (levelOrbit M (pairedLocus l y)) := fun m l y c d =>
    complementDigitSum_mono (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by omega) _)).trans lv.2⟩ _ f _ (level_bound_mono t (up (by omega))) l y c d)
      (apply_le_iterate_succ5 γ le_rfl)
  have hIdem4 : ∀ z k, f.toFamily2.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, normExponent⟩ := h.mod
  refine ⟨fun l y c d => complementDigitSum_mono (hs 0 l y c (sizeAtMost_mono4 d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine optimal_finite_and_bounded a adjugateTracePairing defectIdeal algebraic_height_properties kerFixedField (θ := f.toFamily2.θ) (KernelTestBounds := KernelTestBounds M) (ε.prodCongr (.refl _)) hIdem4 (MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex (ε.prodCongr (.refl _)) hIdem4 _) normExponent
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (apply_le_iterate_succ5 γ le_rfl)) (fun Q l => zp g M lv _ f Q (level_bound_mono t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (sizeAtMost_mono4 d u)
end ShimuraComponentBounds.Q.OptimalFinitenessProof
