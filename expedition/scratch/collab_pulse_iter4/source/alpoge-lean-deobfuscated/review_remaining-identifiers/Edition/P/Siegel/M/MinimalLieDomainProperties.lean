/- Reading edition
Shows every normalized Lie algebra contains a flat subalgebra with the same domain
normalized by it, and flat algebras are perfect and minimal among those whose domains
contain theirs.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
set_option autoImplicit false

namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toReal_mul2 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma to_real_sub (A B : MatrixFamily g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma to_real_mem_realSpan2 {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma realSpan_mono2 {𝔩 liePrime : Lie g} (h : 𝔩 ≤ liePrime) : project2 𝔩 ≤ project2 liePrime :=
  Submodule.span_mono (Set.image_mono h)

private lemma mem_anticommutant_iff3 {τ : CoordinateFamily g} {Y : MatrixFamily g ℝ} : Y ∈ anticommutingSubmodule τ ↔ hcLe2 τ * Y + Y * hcLe2 τ = 0 := by
  simp [anticommutingSubmodule]

private lemma commutator_mem_realSpan2 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔞) (hDataZ : Z ∈ project2 𝔟) : Y * Z - Z * Y ∈ project2 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hDataZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := to_real_mem_realSpan2 (h a ha b hb)
      rw [to_real_sub, toReal_mul2, toReal_mul2] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma commutator_eq_of_commute_sub {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma anticommuting_part {J X : R} (hIndexJ : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, hIndexJ]; simp

private lemma commuting_part {J X : R} (hIndexJ : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, hIndexJ]; simp

private lemma commutator_preserves_anticommute {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma doubleCommutator_eq_neg_four_mul {J Y : R} (hIndexJ : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, hIndexJ, hY]; simp

end Identities

private lemma commutator_mem_of_anticommuting {𝔩 ambientLie2 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ)
    (hP : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 ambientLie2) {X Y : MatrixFamily g ℝ} (hX : X ∈ project2 𝔩) (hY : Y ∈ project2 𝔩 ⊓ anticommutingSubmodule τ) :
    X * Y - Y * X ∈ project2 ambientLie2 := by
  have hIndexJ : hcLe2 τ * hcLe2 τ = -1 := ((complex_structure_properties g).1 τ hN.1).1
  have hConjMem2 : hcLe2 τ * X * hcLe2 τ ∈ project2 𝔩 := (projection_structure_bounds g 𝔩 τ hN).1 X hX
  have hp : X + hcLe2 τ * X * hcLe2 τ ∈ project2 𝔩 ⊓ anticommutingSubmodule τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX hConjMem2, mem_anticommutant_iff3.mpr (anticommuting_part hIndexJ)⟩
  have hk : X - hcLe2 τ * X * hcLe2 τ ∈ project2 𝔩 := sub_mem hX hConjMem2
  have hY' := Submodule.mem_inf.mp hY
  have hSubComm : (X - hcLe2 τ * X * hcLe2 τ) * Y - Y * (X - hcLe2 τ * X * hcLe2 τ) ∈ project2 ambientLie2 :=
    hP (Submodule.mem_inf.mpr ⟨((estimates3 g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      mem_anticommutant_iff3.mpr (commutator_preserves_anticommute (commuting_part hIndexJ) (mem_anticommutant_iff3.mp hY'.2))⟩)
  have hAddComm : (X + hcLe2 τ * X * hcLe2 τ) * Y - Y * (X + hcLe2 τ * X * hcLe2 τ) ∈ project2 ambientLie2 :=
    ((estimates3 g).2.2 ambientLie2).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - hcLe2 τ * X * hcLe2 τ) * Y - Y * (X - hcLe2 τ * X * hcLe2 τ)) +
      ((X + hcLe2 τ * X * hcLe2 τ) * Y - Y * (X + hcLe2 τ * X * hcLe2 τ))) := by
    have e2 : ((X - hcLe2 τ * X * hcLe2 τ) * Y - Y * (X - hcLe2 τ * X * hcLe2 τ)) +
        ((X + hcLe2 τ * X * hcLe2 τ) * Y - Y * (X + hcLe2 τ * X * hcLe2 τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem hSubComm hAddComm)

private lemma mem_realSpan_iff_trace_orthogonal {𝔩 : Lie g} {T : Set (MatrixFamily g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : MatrixFamily g ℝ) :
    Y ∈ project2 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (MatrixFamily g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show project2 𝔩 = realSpan2 {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg realSpan2 e]
  exact (estimates3 g).2.1 T Y

private lemma trace_mul_commutator {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma le_normalizer_of_minimal {𝔩 ambientLie2 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ)
    (hP : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 ambientLie2) (hMinimal15 : ∀ liePrime : Lie g, project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 liePrime → ambientLie2 ≤ liePrime) :
    𝔩 ≤ ambientLie2.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ ambientLie2 → V ∈ ambientLie2 → U * V - V * U ∈ ambientLie2 := fun U V hU hV => by
    simpa [Ring.lie_def] using ambientLie2.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ ambientLie2 ∧ A * X - X * A ∈ ambientLie2}
      add_mem' := fun {X Y} hX hY => ⟨ambientLie2.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact ambientLie2.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨ambientLie2.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨ambientLie2.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact ambientLie2.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨ambientLie2.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact ambientLie2.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((estimates3 g).1 ambientLie2.toSubmodule).2
  have hT₀ : ∀ X, X ∈ ambientLie2 ↔ ∀ B ∈ (T : Set (MatrixFamily g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (MatrixFamily g ℚ) := (T : Set (MatrixFamily g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (MatrixFamily g ℚ))
  have hMemTraceIff : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ ambientLie2 ∧ A * X - X * A ∈ ambientLie2 ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, trace_mul_commutator]
  have hle : ambientLie2 ≤ 𝔪 := hMinimal15 𝔪 (fun Y hY => by
    rw [mem_realSpan_iff_trace_orthogonal hMemTraceIff]
    have hYTag := (mem_realSpan_iff_trace_orthogonal hT₀ Y).mp (hP hY)
    have hTagMem := (mem_realSpan_iff_trace_orthogonal hT₀ _).mp (commutator_mem_of_anticommuting hN hP (to_real_mem_realSpan2 hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨hYTag, fun B hB => ?_⟩
    rw [to_real_sub, toReal_mul2, toReal_mul2, ← trace_mul_commutator]
    exact hTagMem B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma exists_flat_subalgebra {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) :
    ∃ ambientLie2 ≤ 𝔩, IsMinimalLie ambientLie2 τ ∧ lieLocus ambientLie2 τ = lieLocus 𝔩 τ ∧ 𝔩 ≤ ambientLie2.normalizer := by
  set 𝒮 : Set (Lie g) := {liePrime | project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 liePrime}
  have hP : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 (sInf 𝒮) := by
    rw [(local_uniformization g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have hMinimal15 : ∀ liePrime : Lie g, project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 liePrime → sInf 𝒮 ≤ liePrime := fun liePrime h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := hMinimal15 𝔩 inf_le_left
  have hnorm := le_normalizer_of_minimal hN hP hMinimal15
  obtain ⟨A₀, hClosure10, hA₀⟩ := (projection_structure_bounds g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : TorsionMatrixCompatibility (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [commutator_eq_of_commute_sub (hA₀ _ (realSpan_mono2 hle (to_real_mem_realSpan2 hB))).1]
    refine commutator_mem_realSpan2 (fun a ha b hb => ?_) hClosure10 (to_real_mem_realSpan2 hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun liePrime h => hMinimal15 liePrime (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, realSpan_mono2 hle h.2⟩) ?_
  exact ((locus_structure_properties g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma le_of_domain_subset {𝔩 liePrime : Lie g} {τ τ' : CoordinateFamily g} (hT : IsMinimalLie 𝔩 τ) (hN' : TorsionMatrixCompatibility liePrime τ')
    (hs : lieLocus 𝔩 τ ⊆ lieLocus liePrime τ') : 𝔩 ≤ liePrime := by
  have hτ : τ ∈ lieLocus liePrime τ' := hs (locus_structure_properties g 𝔩 τ hT.1).1
  obtain ⟨hT0Prop, hws, -⟩ := (locus_structure_properties g liePrime τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((locus_structure_properties g 𝔩 τ hT.1).2.2.2.1 liePrime hT0Prop).1, hws]
  exact hs

private lemma mem_span_commutators {𝔩 : Lie g} {τ : CoordinateFamily g} (hT : IsMinimalLie 𝔩 τ) (A : MatrixFamily g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : MatrixFamily g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have hIndexJ : hcLe2 τ * hcLe2 τ = -1 := ((complex_structure_properties g).1 τ hN.1).1
  obtain ⟨A₀, hClosure10, hA₀⟩ := (projection_structure_bounds g 𝔩 τ hN).2.2.2.2.1
  have hP : project2 𝔩 ⊓ anticommutingSubmodule τ ≤ project2 𝔡 := fun Y hY => by
    obtain ⟨hYLeft2, hYMemRight⟩ := Submodule.mem_inf.mp hY
    have hYCond := mem_anticommutant_iff3.mp hYMemRight
    have hDataZ : A₀ * Y - Y * A₀ ∈ project2 𝔩 := ((estimates3 g).2.2 𝔩).2.2.1 _ hClosure10 _ hYLeft2
    have hJY : hcLe2 τ * Y - Y * hcLe2 τ = A₀ * Y - Y * A₀ := commutator_eq_of_commute_sub (hA₀ Y hYLeft2).1
    have hA0Prop := commutator_eq_of_commute_sub (hA₀ _ hDataZ).1
    rw [← hJY, doubleCommutator_eq_neg_four_mul hIndexJ hYCond] at hA0Prop
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← hA0Prop]; module
    rw [e]
    exact Submodule.smul_mem _ _ (commutator_mem_realSpan2 hgen hClosure10 hDataZ)
  exact hT.2 𝔡 hP hA

theorem minimal_lie_domain_properties : MinimalLieDomainProperties := by
  intro g 𝔩 τ
  refine ⟨exists_flat_subalgebra, fun hT => ⟨fun τ₁ hτ₁ => ?_, mem_span_commutators hT, fun liePrime τ' hN' hs =>
    le_of_domain_subset hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (locus_structure_properties g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨upperIdeal, hle, hT₁, hIdealEq, -⟩ := exists_flat_subalgebra ((locus_structure_properties g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have hIdealLe : 𝔩 ≤ upperIdeal := le_of_domain_subset hT hT₁.1 (by rw [hIdealEq, hws])
  rwa [le_antisymm hle hIdealLe] at hT₁

end Siegel2
