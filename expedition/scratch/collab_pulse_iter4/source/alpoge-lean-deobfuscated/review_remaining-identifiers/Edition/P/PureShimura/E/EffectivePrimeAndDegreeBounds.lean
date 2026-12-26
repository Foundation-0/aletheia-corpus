/- Reading edition
Makes effective the choice of a prime r ≥ 16 supporting a Steinberg-type triple, and
bounds word and degree constants by fixed Ackermann-type levels.
-/

import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.ComplexSteinbergTripleExistence
import P.PureShimura.P.PadicWordNormBounds
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation PureShimuraBounds2 PureShimuraBounds2.WeightedTensor
variable [Sc] {D : Datum2}
omit [Sc] in
theorem abs_structureConst_le {R : ℕ} (s : (Condition D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem exists_small_prime_torsion_values (h : hasBoundedFullSymmetricFrame D) :
    WeightedTensor.ExponentVector (Condition D.L) 76 Condition fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, hBetaLe5 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => PureShimuraBounds2.W.exists_padic_torsion_values_of_frame (D := D) (R := R) K.everyAtom.complex_equivalence_extension K.everyAtom.complex_fiber_witnesses K.everyAtom.coordinate_height_transfer K.everyAtom.kerFixedField K.everyAtom.algebraic_height_properties
  refine ExponentVector.ofA (j := 74) ?_ fun R b s => p R b s.1 (abs_structureConst_le s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold PureShimuraBounds2.ScaleAtLeast65536; omega) (by omega)
    (abs_structureConst_le ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem word_bound_le_ackermann {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : PureShimuraBounds2.W.slack n R + n * n + n.factorial * r ^ n ≤ PortIndex 99 R := by
  have x : ∀ {m}, m ≤ R → Control (Condition R) (Condition m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @Control.add (Condition R) i j a b _ x y
  have m := fun {a b i j} x y => @Control.mul (Condition R) i j a b _ x y
  have w := fun {a b i j} x y => @Control.pow (Condition R) i j a b _ x y
  have s := fun {a i} x => @Control.succ_of_scale_by_q (Condition R) i a _ x
  have f := fun {a i} x => @Control.branchSelector (Condition R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (monotone_A (by decide) le_rfl)
theorem effective_adic_degree_bound {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : hBetaLe5 D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    WeightedTensor.ExponentVector ((Condition D.L).conj2 (Condition r)) 99 Condition fun c : ℕ => ∀ D' ι (X : ℕ), W.AdmissibleExtension D D' ι X X → ∃ (Z : _) (ν : SquareMatrix D'.n ℚ_[r] → ℝ → Prop),
    hBetaLe5 D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (adExp D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .of_dist_le2 (exists_uniform_const h₀) fun R s => (PureShimuraBounds2.W.exists_uniform_const h₀ (abs_structureConst_le s.1) hz).imp fun c h => ⟨h.1.trans (word_bound_le_ackermann s.1.1 s.2), h.2⟩
end PureShimura2.SubdataAndModularForms.M
