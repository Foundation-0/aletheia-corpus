/- Reading edition
Equips Lie lattices, chart data and fields with monotone size predicates and propagates
bounds through Ackermann iterates, finite families and structure components to get uniform
complexity bounds.
-/

import P.SpecialPoints.I.IteratedGrowthSizeBounds
import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.F.FactorialUnitThresholds
import P.PureShimura.F.FrobeniusLocalCrystalStepData
import P.Siegel.R.RamificationHeightStatements

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.LatticeModel PureShimuraBounds2.Y
theorem height_bound_mono2 {R R' : ℕ} {z : ℂ} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem small_mono32 {n R R' : ℕ} {L : LieLattice2 n} (h : Small2 L R) (l : R ≤ R') : Small2 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class TenVarPoly extends Sc where
  local_chart_of_integral_point : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s K N}, normProduct.GlobalChartModel C s K N → KernelTestBounds
  hxBound3 : Datum2 → KernelTestBounds
  lc : Scheme2 → Datum2 → KernelTestBounds
  hModLoc : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ flagWeightsSatisfy R ((S.C D).ζ 3)
instance : HasSizeBound2 ℂ := ⟨fun z => ⟨(flagWeightsSatisfy · z), height_bound_mono2⟩⟩
instance (n : ℕ) : HasSizeBound2 (LieLattice2 n) := ⟨fun L => ⟨Small2 L, small_mono32⟩⟩
instance (D : Datum2) : HasSizeBound2 D.ThetaFamilyData := ⟨fun C => Condition (C.r 3)⟩
instance : HasSizeBound2 (IntermediateField ℚ ℂ) := ⟨fun E => .of_dist_le2 fun R => ∃ ζ, flagWeightsSatisfy R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : HasSizeBound2 (Transfer4.WeightedLieData n l) := ⟨fun H => Condition H.L⟩
instance : HasSizeBound2 normProduct.GradedPairingData := ⟨fun s => Condition s.L⟩
instance : HasSizeBound2 TaggedSlotIndex := ⟨fun s => Condition s.s⟩
variable [TenVarPoly] {S : KernelTestBounds} {i j k R : ℕ}
instance : HasSizeBound2 Datum2 := ⟨fun D => (KernelTestBounds.of_dist_le2 (isBoundedDatum D)).conj2 (TenVarPoly.hxBound3 D)⟩
instance {D : Datum2} (C : D.ThetaFamilyData) (s K N) : HasSizeBound2 (normProduct.GlobalChartModel C s K N) := ⟨TenVarPoly.local_chart_of_integral_point⟩
instance {D : Datum2} (C : D.ThetaFamilyData) : HasSizeBound2 (DominatesLogIterates D C) := ⟨fun g => (Condition g.toTaggedSlotIndex).conj2 ((Condition g.H₀).conj2 ((Condition g.P₀).conj2 ((Condition g.N₀).conj2
  (.all fun a : g.𝒢 => Condition a.1))))⟩
def paddedTensor (S : Scheme2) (D : Datum2) : KernelTestBounds := TenVarPoly.lc S D

theorem ack_le_levelTower (k R : ℕ) : A k R ≤ PortIndex k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem bigCell_decomposition_of_unit_lead (R : ℕ) : ScaleAtLeast65536 (PortIndex 2 R) := (Control.of_nat2 (S := .top) (a := 65536)).le R trivial
theorem iterate_le_shifted_bound (j R : ℕ) : A j (PortIndex 2 R) ≤ PortIndex (j + 2) R := (ack_le_levelTower j _).trans (port_index_add2 j 2 R).ge
theorem bounded_of_step {T U : KernelTestBounds} (j : ℕ) (h : ∀ R, ScaleAtLeast65536 R → T.p R → U.p (A j R)) [x : Control S T i] : Control S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (bigCell_decomposition_of_unit_lead _) (T.mono (x.le R s) (le_ack_iterate2 2 _))) ((iterate_le_shifted_bound j _).trans (port_index_add2 (j + 2) i R).ge)⟩
theorem bracket2 {β : Type} {F : β → KernelTestBounds} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : ExponentVector S k F P :=
  .of_dist_le2 o fun R s => (h _ (bigCell_decomposition_of_unit_lead R) (S.mono s (le_ack_iterate2 2 R))).imp fun c h => ⟨(F c).mono h.1 ((iterate_le_shifted_bound j R).trans (monotone_A Le.le le_rfl)), h.2⟩
theorem pair_bound_of_step {β γ : Type} {F : β → KernelTestBounds} {G : γ → KernelTestBounds} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    ExponentVector S k F fun c => ExponentVector S k G (P c) := by
  obtain ⟨c, a, b⟩ := (bracket2 (S := S) (k := k) (F := fun x : β × γ => (F x.1).conj2 (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem weightedLie_bound_of_step {n l : ℕ} {H : Transfer4.WeightedLieData n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : FiniteGrowthAlgebra.Sc R H.L → 99 ≤ R → ∃ c ≤ FiniteGrowthAlgebra.AuxiliaryBounds R j, P c) (b : ScaleAtLeast65536 R)
    (s : ((Condition n).conj2 ((Condition l).conj2 (Condition H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (Condition c).p (A 1 R) ∧ P c :=
  (h s.2.2 (FiniteGrowthAlgebra.ninety_nine_le_of_large b)).imp fun _ h => ⟨h.1.trans (FiniteGrowthAlgebra.power_scale_le_ack b (e.trans_le (FiniteGrowthAlgebra.ninety_nine_le_of_large b))), h.2⟩
theorem ack_nine_ground : MonotoneWithAckermannLowerBound (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem estimates_of_bounded_fibers {X : Prop} {P} {e : X = FiniteGrowthAlgebra.everyAtom P} (o : X) (h : FiniteGrowthAlgebra.HoldsAt (A 9) X e) [Le 11 k] (n l : ℕ) (H : Transfer4.WeightedLieData n l) (σ : FiniteGrowthAlgebra.Std H) :
    ExponentVector ((Condition n).conj2 ((Condition l).conj2 ((Condition H).conj2 S))) k Condition fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  bracket2 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem finite_family_bound {α : Type} {T : α → KernelTestBounds} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, ExponentVector (T a) j Condition (P a))
    (b : ∀ a ∈ s, Control S (T a) i) : ExponentVector S (Nat.add j i) Condition fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (Control.pairSub (U := T a) (i := j) (T := Condition (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).choose_spec2⟩
theorem bounded_upper_bounds_of_finite_image {α : Type} [HasSizeBound2 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, Control S (Condition a) i)
    [h : ∀ a, Control (S.conj2 (Condition a)) (Condition (c a)) j] : ExponentVector S (Nat.add j i) Condition fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (le_ack_iterate2 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (port_index_add2 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem truncatedExp {β γ : Type} {F : β → KernelTestBounds} {G : γ → KernelTestBounds} {P : β → γ → Prop} (h : ExponentVector S k F fun c => ExponentVector S k G (P c)) :
    ∃ c, FieldInequalityAt S (F c) k ∧ ∃ d, FieldInequalityAt S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [Control S (Condition (Fintype.card α + 1)) i] : Control S (Condition (Fintype.card (Option α))) i :=
  .of_imp2 (T := Condition (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : LieLattice2 n} [Control S (Condition L) i]
instance : Control S (Condition L.c) i := .of_imp2 (T := Condition L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : Control S (Condition (killingMatrix2 L ℤ).det) (Nat.add (Nat.add 1 2) i) := bounded_of_step (T := Condition L) 1 fun _ b h =>
  ((FiniteGrowthAlgebra.bounded_det4 (FiniteGrowthAlgebra.ninety_nine_le_of_large b) h.1 (FiniteGrowthAlgebra.Sc.killingMatrix2 h)).slotDegree (k := 2) (FiniteGrowthAlgebra.ninety_nine_le_of_large b) (by nlinarith [FiniteGrowthAlgebra.ninety_nine_le_of_large b])).trans
    (FiniteGrowthAlgebra.power_scale_le_ack b ((by decide : 2 < 99).trans_le (FiniteGrowthAlgebra.ninety_nine_le_of_large b)))
end
section
variable {D : Datum2} [Control S (Condition D) i]
instance : Control S (Condition D.L) i := .of_imp2 (T := Condition D) fun _ ⟨⟨_, l, h⟩, _⟩ => small_mono32 h.2.1 l
instance : Control S (Condition D.n) i := .of_imp2 (T := Condition D.L) fun _ h => h.1
end
instance {D : Datum2} {C : D.ThetaFamilyData} [x : Control S (Condition C) i] : Control S (Condition (C.r 3)) i := x
instance {Z : Scheme2} {D : Datum2} [Control S (paddedTensor Z D) i] : Control S (Condition (Z.C D)) i := .of_imp2 (T := paddedTensor Z D) fun _ h => (TenVarPoly.hModLoc _ _ _ h).1
instance {Z : Scheme2} {D : Datum2} [Control S (paddedTensor Z D) i] : Control S (Condition ((Z.C D).ζ 3)) i := .of_imp2 (T := paddedTensor Z D) fun _ h => (TenVarPoly.hModLoc _ _ _ h).2
instance {z : ℂ} [Control S (Condition z) i] : Control S (Condition (IntermediateField.adjoin ℚ {z})) i := .of_imp2 (T := Condition z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def ProjectiveDescentBound : Prop := ExponentVector .top (affineLineGrading 1) Condition (rowSchedule fun h : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound => h)
instance {n l : ℕ} {H : Transfer4.WeightedLieData n l} [x : Control S (Condition H) i] : Control S (Condition H.L) i := x
section
variable {s : TaggedSlotIndex} [x : Control S (Condition s) i]
instance : Control S (Condition s.s) i := x
instance : Control S (Condition s.H) i := .of_imp2 (T := Condition s) fun _ h => show Small2 s.H.L _ from s.hH.2.1 ▸ h
instance : Control S (Condition s.l) i := .of_imp2 (T := Condition s) fun _ h => (FiniteGrowthAlgebra.rank_le_dim s.hH.1).trans h.1
end
section
variable {s : normProduct.GradedPairingData} [x : Control S (Condition s) i]
instance : Control S (Condition s.N) i := .of_imp2 (T := Condition s) fun _ h => h.1
instance : Control S (Condition s.L) i := x
instance : Control S (Condition s.m) i := .of_imp2 (T := Condition s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : Datum2} {C : D.ThetaFamilyData} {g : DominatesLogIterates D C} [Control S (Condition g) i]
instance : Control S (Condition g.toTaggedSlotIndex) i := .of_imp2 (T := Condition g) fun _ h => h.1
instance : Control S (Condition g.N₀) i := .of_imp2 (T := Condition g) fun _ h => h.2.2.2.1
instance : Control S (Condition g.r) i := .of_imp2 (T := Condition g.N₀) fun _ h => (Nat.le_of_dvd g.local_spec_transfer.2.1 ((dvd_mul_left _ _).trans g.local_spec_transfer.2.2.1)).trans h
instance : Control S (Condition g.H₀) i := .of_imp2 (T := Condition g) fun _ h => h.2.1
instance : Control S (Condition g.l₀) i := .of_imp2 (T := Condition g.H₀) fun _ h => (FiniteGrowthAlgebra.rank_le_dim g.model_bound_of_growth_and_coordinates.1).trans h.1
instance : Control S (Condition g.P₀) i := .of_imp2 (T := Condition g) fun _ h => h.2.2.1
theorem generator_bounded {a} (m : a ∈ g.𝒢) : Control S (Condition a) i := .of_imp2 (T := Condition g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end PureShimuraBounds2.QuantitativeReduction
