import ZilberPink.MumfordTateComplexity.Descent.RealSpans

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev red (N : ℕ) : Mat g ℤ →+* Mat g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem cong_iff {N : ℕ} {A B : Mat g ℤ} : Cong N A B ↔ red N A = red N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm

theorem exists_smul {D : ℤ} {Z : Mat g ℤ} (h : ∀ i j, D ∣ Z i j) : ∃ W, Z = D • W := by
  choose y hy using h
  exact ⟨of y, Matrix.ext hy⟩

theorem red_zero {N : ℕ} {A : Mat g ℤ} : red N A = 0 ↔ ∃ W, A = (N : ℤ) • W :=
  ⟨fun h => exists_smul fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (congrFun (congrFun h i) j),
    by
      rintro ⟨W, rfl⟩
      exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 ⟨W i j, rfl⟩⟩

def lat (𝔩 : Lie g) : Submodule ℤ (Mat g ℤ) := (𝔩.toSubmodule.restrictScalars ℤ).comap
  (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem sat {𝔩 : Lie g} {c : ℤ} (hc : c ≠ 0) {A : Mat g ℤ} (h : toQ (c • A) ∈ 𝔩) : toQ A ∈ 𝔩 :=
  (𝔩.toSubmodule.smul_mem_iff (show (c : ℚ) ≠ 0 from Int.cast_ne_zero.2 hc)).1 (toQ_smul c A ▸ h)

theorem lat_rank (𝔩 : Lie g) : Module.finrank ℤ (lat 𝔩) = Module.finrank ℚ 𝔩 := by
  let b := Module.Free.chooseBasis ℤ (lat 𝔩)
  let f : lat 𝔩 →ₗ[ℤ] Mat g ℚ :=
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap ∘ₗ (lat 𝔩).subtype
  have h1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.2 fun a b h => Subtype.ext (toQ_inj h)))
  have h2 : Submodule.span ℚ (Set.range (f ∘ b)) = 𝔩.toSubmodule := le_antisymm
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (b i).2)) fun A hA => by
      obtain ⟨m, B, hm, e⟩ := scale A
      have hB : toQ B ∈ 𝔩.toSubmodule := e ▸ Submodule.smul_mem _ _ hA
      rw [← Submodule.smul_mem_iff _ hm, ← e]
      change f ⟨B, hB⟩ ∈ _
      rw [← b.sum_repr ⟨B, hB⟩, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card h1, h2]
  rfl

def lam (N : ℕ) (𝔩 : Lie g) : AddSubgroup (Mat g (ZMod N)) :=
  ((red N).toAddMonoidHom.comp (lat 𝔩).subtype.toAddMonoidHom).range

theorem card_lam {N : ℕ} (hN : 0 < N) (𝔩 : Lie g) : Nat.card (lam N 𝔩) = N ^ Module.finrank ℚ 𝔩 := by
  rw [lam, ← AddSubgroup.index_ker, ← lat_rank, ← AddSubgroup.index_range_nsmul]
  refine congrArg _ (AddSubgroup.ext fun A => red_zero.trans ⟨fun ⟨W, h⟩ => ?_, fun ⟨W, h⟩ =>
    ⟨W.1, (congrArg Subtype.val h).symm.trans (natCast_zsmul _ _).symm⟩⟩)
  exact ⟨⟨W, sat (Int.natCast_ne_zero.2 hN.ne') (h ▸ A.2)⟩,
    Subtype.ext ((natCast_zsmul _ _).symm.trans h.symm)⟩

theorem back {u u' : ℕ → Mat g ℤ} {𝔩 𝔩' : Lie g} (h : ∀ N, 0 < N → Cong N (u' N * u N) 1)
    (hc : Carry u (st 𝔩) (st 𝔩')) (hr : Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩) :
    Carry u' (st 𝔩') (st 𝔩) := fun N hN A' hA' => by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 := cong_iff.1 (h N hN)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨⟨_, ⟨A, hA⟩, rfl⟩, e⟩ := ((Nat.bijective_iff_injective_and_card (fun x : lam N 𝔩 =>
    (⟨red N (u N) * x * red N (u' N), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc N hN A hA
      refine ⟨⟨B, hB⟩, show red N B = red N (u N) * red N A * red N (u' N) from ?_⟩
      rw [← map_mul, cong_iff.1 e, map_mul, mul_assoc, h2, mul_one]⟩ : lam N 𝔩'))).2
    ⟨fun x y e => Subtype.ext (by
      have := congrArg (fun z => red N (u' N) * z.1 * red N (u N)) e
      simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (red N (u' N)) (red N (u N)), mul_one] using this),
      by rw [card_lam hN, card_lam hN, hr]⟩).2 ⟨_, ⟨A', hA'⟩, rfl⟩
  refine ⟨A, hA, cong_iff.2 ?_⟩
  rw [map_mul, map_mul, ← show red N (u N) * red N A * red N (u' N) = red N A' from congrArg Subtype.val e,
    ← mul_assoc, ← mul_assoc, h1, one_mul]

theorem tr_int {N : ℕ} {A B Y : Mat g ℤ} (h : (((N : ℚ) • toQ A - toQ B) * toQ Y).trace = 0) :
    N * (A * Y).trace = (B * Y).trace := by
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, ← toQ_mul, ← toQ_mul, toQ_trace, toQ_trace,
    smul_eq_mul, sub_eq_zero] at h
  exact_mod_cast h

theorem dvd_trace_sub_trace_of_cong {N : ℕ} {a a' x x' y y' : Mat g ℤ} (h : Cong N (a' * a) 1) (hx : Cong N (a * x) (x' * a))
    (hy : Cong N (a' * y') (y * a')) : (N : ℤ) ∣ (x' * y').trace - (x * y).trace := by
  simp only [cong_iff, map_mul, map_one] at h hx hy
  rw [← trace_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine (AddMonoidHom.map_trace (Int.castRingHom (ZMod N)) _).trans ?_
  change (red N (x' * y' - x * y)).trace = 0
  rw [map_sub, map_mul, map_mul, trace_sub, ← mul_one (red N x'), ← mul_eq_one_comm.1 h, ← mul_assoc,
    ← hx, mul_assoc, hy, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, h, one_mul, sub_self]

theorem k1 : K1 := fun g u u' 𝔩 𝔩' h hc hr => by
  refine ⟨back h hc hr, fun X D ⟨hX, dX⟩ ⟨hD, dD⟩ => ⟨hX, fun A' => ?_⟩⟩
  obtain ⟨B2, m2, o2⟩ := dD A'
  obtain ⟨B0, m0, o0⟩ := dX (u' D * A' * u D)
  obtain ⟨B1, m1, c1⟩ := hc D hD B0 m0
  have D0 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
  have m3 : (X : ℤ) • B2 ∈ lat 𝔩' := Submodule.smul_mem _ _ m2
  have mZ := sub_mem m3 (Submodule.smul_mem (lat 𝔩') (D : ℤ) (x := B1) m1)
  obtain ⟨W, hW⟩ := exists_smul (D := D) (Z := (X : ℤ) • B2 - (D : ℤ) • B1) fun i j => by
    obtain ⟨Y', mY', oY'⟩ := dD (single j i 1)
    obtain ⟨Y, mY, cY⟩ := back h hc hr D hD Y' mY'
    have e1 := tr_int (oY' _ mZ)
    rw [trace_single_mul, one_smul, trace_mul_comm, sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc,
      trace_smul, trace_smul, ← tr_int (o2 _ mY'), smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_sub,
      mul_right_inj' D0] at e1
    have e2 := dvd_trace_sub_trace_of_cong (x := u' D * A' * u D) (x' := A') (h D hD) (cong_iff.2 (by
      have h1 := cong_iff.1 (h D hD)
      simp only [map_mul, map_one] at h1 ⊢
      rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul])) cY
    convert dvd_sub (e2.mul_left X) (dvd_trace_sub_trace_of_cong (h D hD) c1 cY) using 1
    rw [e1, ← tr_int (o0 _ mY)]
    ring
  rw [sub_eq_iff_eq_add', ← smul_add] at hW
  refine ⟨B1 + W, sat D0 (hW ▸ m3), fun Y hY => ?_⟩
  replace hW := congrArg toQ hW
  rw [toQ_smul, toQ_smul, Int.cast_natCast, Int.cast_natCast] at hW
  rw [← smul_eq_zero_iff_right (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne'), ← trace_smul,
    ← smul_mul_assoc, smul_sub, ← hW, smul_comm, ← smul_sub, smul_mul_assoc, trace_smul, o2 Y hY, smul_zero]

end SiegelZilberPink.MumfordTateComplexityBound.T
