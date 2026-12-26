/- Reading edition
Compares integer lattices inside rational Lie algebras with their rational dimension and
counts reductions modulo N, showing the image has N to the rank elements.
-/

import P.Siegel.M.MatrixCastAndRealSpan

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev reduce2 (N : ℕ) : MatrixFamily g ℤ →+* MatrixFamily g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrix_congr_iff_exists_smul {N : ℕ} {A B : MatrixFamily g ℤ} : CongruentMod N A B ↔ reduce2 N A = reduce2 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem exists_smul_eq_of_dvd {D : ℤ} {Z : MatrixFamily g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem modReduce_eq_zero_iff {N : ℕ} {A : MatrixFamily g ℤ} : reduce2 N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => exists_smul_eq_of_dvd fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def localShiftPoint (𝔩 : Lie g) : Submodule ℤ (MatrixFamily g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem hom_isSaturated {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : MatrixFamily g ℤ} (h : intToRat (c • A) ∈ 𝔩) : intToRat A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (intToRat_smul c A ▸ h)

theorem finrank_int_lattice_eq (𝔩 : Lie g) : Module.finrank ℤ (localShiftPoint 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (localShiftPoint 𝔩)
  let f : localShiftPoint 𝔩 →ₗ[ℤ] MatrixFamily g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (localShiftPoint 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (intToRat_injective h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := exists_int_multiple A
      have hB : intToRat B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (MatrixFamily g (ZMod N)) :=
  ((reduce2 N).toAddMonoidHom.comp (localShiftPoint 𝔩).subtype.toAddMonoidHom).range

theorem card_reduction_eq_pow {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← finrank_int_lattice_eq, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => modReduce_eq_zero_iff.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, hom_isSaturated (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem eq_of_comp_equiv_symm_eq {u u' : ℕ → MatrixFamily g ℤ} {𝔩 liePrime : Lie g} (h : ∀ N, 0 < N → CongruentMod N (u' N * u N) 1)
    (hc : IsModularlyIntertwined u (intStep 𝔩) (intStep liePrime)) (hr : Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩) :
    IsModularlyIntertwined u' (intStep liePrime) (intStep 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := matrix_congr_iff_exists_smul.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨reduce2 N (u N) * x * reduce2 N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show reduce2 N B = reduce2 N (u N) * reduce2 N A * reduce2 N (u' N) from ?_⟩
      rw [← map_mul, matrix_congr_iff_exists_smul.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N liePrime))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => reduce2 N (u' N) * z.1 * reduce2 N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (reduce2 N (u' N)) (reduce2 N (u N)), mul_one] using this),
      by rw [card_reduction_eq_pow hN, card_reduction_eq_pow hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, matrix_congr_iff_exists_smul.2 ?_⟩
  rw [map_mul, map_mul, ← show reduce2 N (u N) * reduce2 N A * reduce2 N (u' N) = reduce2 N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem natCast_mul_trace_eq {N : ℕ} {A B Y : MatrixFamily g ℤ} (h : (((N : ℚ) • intToRat A - intToRat B) * intToRat Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← rat_matrix_mul, ← rat_matrix_mul, intToRat_trace, intToRat_trace,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem eq_zero_of_posDef_adjoint_trace {N : ℕ} {a a' x x' y y' : MatrixFamily g ℤ} (h : CongruentMod N (a' * a) 1) (hx : CongruentMod N (a * x) (x' * a))
    (hy : CongruentMod N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [matrix_congr_iff_exists_smul, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (reduce2 N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (reduce2 N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem k1_2 : AdjointPairs := fun g u u' 𝔩 liePrime h hc hr => by
  refine ⟨eq_of_comp_equiv_symm_eq h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, hDData⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨liftElt, hLiftMem, hLiftSpec⟩ := hDData A'
  obtain ⟨traceWitness, m0, hZeroBounded⟩ := dX (u' D * A' * u D)
  obtain ⟨actionMinors, m1, c1⟩ := hc D hD traceWitness m0
  have hDNeZero : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have hSmulMem : (X : ℤ) • liftElt ∈ localShiftPoint liePrime := Submodule.smul_mem _ _ hLiftMem
  have mZ := sub_mem hSmulMem (Submodule.smul_mem (localShiftPoint liePrime) (D : ℤ) (x := actionMinors) m1)
  obtain ⟨W, hW⟩ := exists_smul_eq_of_dvd (D := D) (Z := (X : ℤ) • liftElt - (D : ℤ) • actionMinors) fun i j => by
    obtain ⟨Y', mY', hYPrimeEq⟩ := hDData (single j i 1)
    obtain ⟨Y, hYMem, hYSpec⟩ := eq_of_comp_equiv_symm_eq h hc hr D hD Y' mY'
    have e1 := natCast_mul_trace_eq (hYPrimeEq _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← natCast_mul_trace_eq (hLiftSpec _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' hDNeZero] at e1
    have e2 := eq_zero_of_posDef_adjoint_trace (x := u' D * A' * u D) (x' := A') (h D hD) (matrix_congr_iff_exists_smul.2 (by
      have h1 := matrix_congr_iff_exists_smul.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) hYSpec
    convert dvd_sub (e2.mul_left X) (eq_zero_of_posDef_adjoint_trace (h D hD) c1 hYSpec) using 1
    rw [e1, ← natCast_mul_trace_eq (hZeroBounded _ hYMem)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨actionMinors + W, hom_isSaturated hDNeZero (hW ▸ hSmulMem), fun Y hY => ?_⟩
  replace hW := congrArg intToRat hW
  rw [intToRat_smul, intToRat_smul, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, hLiftSpec Y hY, smul_zero]

end Siegel2.ThetaAndLieBounds.T
