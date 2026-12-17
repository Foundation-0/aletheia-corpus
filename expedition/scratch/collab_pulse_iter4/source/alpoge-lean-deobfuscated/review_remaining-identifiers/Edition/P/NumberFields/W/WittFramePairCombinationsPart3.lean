/- Reading edition
Studies Witt-vector frames for two-row coefficient matrices, proving pairs with a unit
entry are frames and computing frame values at low indices or as geometric approximations
of combinations.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace WittSequence
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

theorem nondegenerate_integer_combination {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    Uniform2 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hDataZ.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem isFrame_one : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem isFrame_pair_single {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → ResidueClosureWittVectors p) (hr : r a = 1) :
    IsFrame2 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (ResidueClosureWittVectors p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → ResidueClosureWittVectors p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame2
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem combination_law_unit_row (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : ResidueClosureWittVectors p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hDataZ (nondegenerate_integer_combination hDataZ L ha) isFrame_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (nondegenerate_integer_combination hDataZ L ha)] at h
  rw [h]
  rfl

theorem xi_pair_eq_single (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (r s : A → ResidueClosureWittVectors p) (hw : IsFrame2 (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hDataZ hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem xi_pair_eq_of_lt_valuation (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : PrimeFieldClosure p} (w : Matrix Unit A (ResidueClosureWittVectors p))
    (ha : w () a = 1) (hb : w () b = (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := isFrame_pair_single hab (w ()) ha
  have fr' := isFrame_pair_single (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have hSingleShiftBound : ∀ k, level2 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      level2 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold level2
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.shearMatrix Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) hDataZ fr hSingleShiftBound
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : ResidueClosureWittVectors p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← xi_pair_eq_single F hDataZ _ _ fr, ← sh, xi_pair_eq_single F hDataZ _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → ResidueClosureWittVectors p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : ResidueClosureWittVectors p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, combination_law_unit_row F hDataZ _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem hasGeometricApproximation_pair (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (PrimeFieldClosure p)ˣ) (w : Matrix Unit A (ResidueClosureWittVectors p))
    (ha : w () a = 1) (hb : w () b = (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (u : PrimeFieldClosure p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : GradingRep W.M} (hN : ColumnTorusCompatibility ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : IsFrame2 (Matrix.of fun (_ : Unit) β => (L β : ResidueClosureWittVectors p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : scaleWittColumn b u (Matrix.of fun (_ : Unit) β => (L β : ResidueClosureWittVectors p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [scaleWittColumn, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [scaleWittColumn, L, ha, lb]
    · simp [scaleWittColumn, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : ResidueClosureWittVectors p)) d u fr
  rw [sc] at h
  rw [← combination_law_unit_row F hDataZ L hL d]
  exact h

end Rule

theorem limit_eq_of_controlled_approx (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : HasGeometricApproximation p x y) (hx' : HasGeometricApproximation p x' y')
    (controlled_approx_of_same_point : ∃ C : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := controlled_approx_of_same_point
  obtain ⟨c', hc'⟩ := hx'
  have hy' : HasGeometricApproximation p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem nondegenerate_unit {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)} (hDataZ : Uniform2 fun ω α => Z α ω)
    (a : A) : Uniform2 fun ω (_ : Unit) => Z a ω := by
  have h := nondegenerate_integer_combination hDataZ (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) [W.IsDense]

theorem quartic_vanish_reduce_level (hγ : isWindowWeight p (indicatorWeight U)) {m o : ℕ} (ho : o < m + 1) {L : SampleDomain → ZMod (p ^ (m + 1))}
    (hL : Uniform2 fun ω (_ : Unit) => L ω) :
    S.primePowerCombination (indicatorWeight U) (o + 1) (fun _ : Unit => fun ω => PrimeCoordinates.reduce2 p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.primePowerCombination (indicatorWeight U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : Uniform2 fun ω (_ : Unit) => PrimeCoordinates.reduce2 p (o + 1) (L ω) :=
    nondegenerate_coord_reduction hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.weightedGeneratorSum_single hγ hL', S.weightedGeneratorSum_single hγ hL, Fin.val_last]
  rw [← S.generator_up (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end WittSequence

end ArithmeticCore.NumberFields
