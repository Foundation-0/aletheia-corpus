import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.RealSpan
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
set_option autoImplicit false

namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma ratMatrixToReal_mul_eq (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma ratMatrixToReal_sub_eq (A B : Mat g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma ratMatrixToReal_mem_realSpan_of_mem {𝔩 : Lie g} {A : Mat g ℚ} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma realSpan_mono₃ {𝔩 𝔩' : Lie g} (h : 𝔩 ≤ 𝔩') : rs 𝔩 ≤ rs 𝔩' :=
  Submodule.span_mono (Set.image_mono h)

private lemma mem_anti {τ : Pt g} {Y : Mat g ℝ} : Y ∈ anti τ ↔ cx τ * Y + Y * cx τ = 0 := by
  simp [anti]

private lemma commutator_mem_realSpan₂ {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : Mat g ℝ} (hY : Y ∈ rs 𝔞) (hZ : Z ∈ rs 𝔟) : Y * Z - Z * Y ∈ rs 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := ratMatrixToReal_mem_realSpan_of_mem (h a ha b hb)
      rw [ratMatrixToReal_sub_eq, ratMatrixToReal_mul_eq, ratMatrixToReal_mul_eq] at this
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

private lemma comm_eq_of {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma anti_part {J X : R} (hJ : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, hJ]; simp

private lemma comm_part {J X : R} (hJ : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, hJ]; simp

private lemma anti_comm {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma ad_sq {J Y : R} (hJ : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, hJ, hY]; simp

end Identities

private lemma comm_anti_mem {𝔩 𝔩₀ : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ)
    (hP : rs 𝔩 ⊓ anti τ ≤ rs 𝔩₀) {X Y : Mat g ℝ} (hX : X ∈ rs 𝔩) (hY : Y ∈ rs 𝔩 ⊓ anti τ) :
    X * Y - Y * X ∈ rs 𝔩₀ := by
  have hJ : cx τ * cx τ = -1 := ((L1_holds g).1 τ hN.1).1
  have hJXJ : cx τ * X * cx τ ∈ rs 𝔩 := (L5_holds g 𝔩 τ hN).1 X hX
  have hp : X + cx τ * X * cx τ ∈ rs 𝔩 ⊓ anti τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX hJXJ, mem_anti.mpr (anti_part hJ)⟩
  have hk : X - cx τ * X * cx τ ∈ rs 𝔩 := sub_mem hX hJXJ
  have hY' := Submodule.mem_inf.mp hY
  have hkY : (X - cx τ * X * cx τ) * Y - Y * (X - cx τ * X * cx τ) ∈ rs 𝔩₀ :=
    hP (Submodule.mem_inf.mpr ⟨((L3_holds g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      mem_anti.mpr (anti_comm (comm_part hJ) (mem_anti.mp hY'.2))⟩)
  have hpY : (X + cx τ * X * cx τ) * Y - Y * (X + cx τ * X * cx τ) ∈ rs 𝔩₀ :=
    ((L3_holds g).2.2 𝔩₀).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - cx τ * X * cx τ) * Y - Y * (X - cx τ * X * cx τ)) +
      ((X + cx τ * X * cx τ) * Y - Y * (X + cx τ * X * cx τ))) := by
    have e2 : ((X - cx τ * X * cx τ) * Y - Y * (X - cx τ * X * cx τ)) +
        ((X + cx τ * X * cx τ) * Y - Y * (X + cx τ * X * cx τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem hkY hpY)

private lemma mem_realSpan_iff_trace_pairing_eq_zero {𝔩 : Lie g} {T : Set (Mat g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : Mat g ℝ) :
    Y ∈ rs 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (Mat g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show rs 𝔩 = realSpan {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg realSpan e]
  exact (L3_holds g).2.1 T Y

private lemma trace_comm {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma le_normalizer {𝔩 𝔩₀ : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ)
    (hP : rs 𝔩 ⊓ anti τ ≤ rs 𝔩₀) (hmin : ∀ 𝔩' : Lie g, rs 𝔩 ⊓ anti τ ≤ rs 𝔩' → 𝔩₀ ≤ 𝔩') :
    𝔩 ≤ 𝔩₀.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ 𝔩₀ → V ∈ 𝔩₀ → U * V - V * U ∈ 𝔩₀ := fun U V hU hV => by
    simpa [Ring.lie_def] using 𝔩₀.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ 𝔩₀ ∧ A * X - X * A ∈ 𝔩₀}
      add_mem' := fun {X Y} hX hY => ⟨𝔩₀.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact 𝔩₀.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨𝔩₀.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨𝔩₀.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact 𝔩₀.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨𝔩₀.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact 𝔩₀.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((L3_holds g).1 𝔩₀.toSubmodule).2
  have hT₀ : ∀ X, X ∈ 𝔩₀ ↔ ∀ B ∈ (T : Set (Mat g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (Mat g ℚ) := (T : Set (Mat g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (Mat g ℚ))
  have hT𝔪 : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ 𝔩₀ ∧ A * X - X * A ∈ 𝔩₀ ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, trace_comm]
  have hle : 𝔩₀ ≤ 𝔪 := hmin 𝔪 (fun Y hY => by
    rw [mem_realSpan_iff_trace_pairing_eq_zero hT𝔪]
    have hY₀ := (mem_realSpan_iff_trace_pairing_eq_zero hT₀ Y).mp (hP hY)
    have hAY := (mem_realSpan_iff_trace_pairing_eq_zero hT₀ _).mp (comm_anti_mem hN hP (ratMatrixToReal_mem_realSpan_of_mem hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨hY₀, fun B hB => ?_⟩
    rw [ratMatrixToReal_sub_eq, ratMatrixToReal_mul_eq, ratMatrixToReal_mul_eq, ← trace_comm]
    exact hAY B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma exists_tight {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) :
    ∃ 𝔩₀ ≤ 𝔩, Tight 𝔩₀ τ ∧ ws 𝔩₀ τ = ws 𝔩 τ ∧ 𝔩 ≤ 𝔩₀.normalizer := by
  set 𝒮 : Set (Lie g) := {𝔩' | rs 𝔩 ⊓ anti τ ≤ rs 𝔩'}
  have hP : rs 𝔩 ⊓ anti τ ≤ rs (sInf 𝒮) := by
    rw [(L4_holds g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have hmin : ∀ 𝔩' : Lie g, rs 𝔩 ⊓ anti τ ≤ rs 𝔩' → sInf 𝒮 ≤ 𝔩' := fun 𝔩' h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := hmin 𝔩 inf_le_left
  have hnorm := le_normalizer hN hP hmin
  obtain ⟨A₀, hA₀m, hA₀⟩ := (L5_holds g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : Nor (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [comm_eq_of (hA₀ _ (realSpan_mono₃ hle (ratMatrixToReal_mem_realSpan_of_mem hB))).1]
    refine commutator_mem_realSpan₂ (fun a ha b hb => ?_) hA₀m (ratMatrixToReal_mem_realSpan_of_mem hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun 𝔩' h => hmin 𝔩' (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, realSpan_mono₃ hle h.2⟩) ?_
  exact ((L9_holds g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma le_of_weaklySpecial_subset {𝔩 𝔩' : Lie g} {τ τ' : Pt g} (hT : Tight 𝔩 τ) (hN' : Nor 𝔩' τ')
    (hs : ws 𝔩 τ ⊆ ws 𝔩' τ') : 𝔩 ≤ 𝔩' := by
  have hτ : τ ∈ ws 𝔩' τ' := hs (L9_holds g 𝔩 τ hT.1).1
  obtain ⟨hN'', hws, -⟩ := (L9_holds g 𝔩' τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((L9_holds g 𝔩 τ hT.1).2.2.2.1 𝔩' hN'').1, hws]
  exact hs

private lemma perfect {𝔩 : Lie g} {τ : Pt g} (hT : Tight 𝔩 τ) (A : Mat g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : Mat g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have hJ : cx τ * cx τ = -1 := ((L1_holds g).1 τ hN.1).1
  obtain ⟨A₀, hA₀m, hA₀⟩ := (L5_holds g 𝔩 τ hN).2.2.2.2.1
  have hP : rs 𝔩 ⊓ anti τ ≤ rs 𝔡 := fun Y hY => by
    obtain ⟨hY𝔩, hYa⟩ := Submodule.mem_inf.mp hY
    have hYa' := mem_anti.mp hYa
    have hZ : A₀ * Y - Y * A₀ ∈ rs 𝔩 := ((L3_holds g).2.2 𝔩).2.2.1 _ hA₀m _ hY𝔩
    have hJY : cx τ * Y - Y * cx τ = A₀ * Y - Y * A₀ := comm_eq_of (hA₀ Y hY𝔩).1
    have hJZ := comm_eq_of (hA₀ _ hZ).1
    rw [← hJY, ad_sq hJ hYa'] at hJZ
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← hJZ]; module
    rw [e]
    exact Submodule.smul_mem _ _ (commutator_mem_realSpan₂ hgen hA₀m hZ)
  exact hT.2 𝔡 hP hA

theorem tightHullExists_holds : TightHullExists := by
  intro g 𝔩 τ
  refine ⟨exists_tight, fun hT => ⟨fun τ₁ hτ₁ => ?_, perfect hT, fun 𝔩' τ' hN' hs =>
    le_of_weaklySpecial_subset hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (L9_holds g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨𝔩₁, hle, hT₁, hws₁, -⟩ := exists_tight ((L9_holds g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have hge : 𝔩 ≤ 𝔩₁ := le_of_weaklySpecial_subset hT hT₁.1 (by rw [hws₁, hws])
  rwa [le_antisymm hle hge] at hT₁

end SiegelZilberPink
