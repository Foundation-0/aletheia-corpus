/- Reading edition
Describes endomorphisms of a direct sum in blocks. Under the
rigidity hypothesis, a stable subgroup modulo a prime larger
than X admits a projection induced by an integral endomorphism.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.PairedBlockConstruction
open Matrix

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem intCast_mulVec_eq {κ : Type} (k : ℕ) (a : Matrix κ ι ℤ) (m : ι → ℤ) :
    (fun i => (((a *ᵥ m) i : ℤ) : ZMod k)) = intMatrixCast4 (ZMod k) a *ᵥ fun i => ((m i : ℤ) : ZMod k) := by
  ext i; simp [mulVec, dotProduct]

theorem intCast_eq_zero_iff_dvd {κ : Type} (k : ℕ) (m : κ → ℤ) : (fun i => ((m i : ℤ) : ZMod k)) = 0 ↔ ∃ q : κ → ℤ, m = k • q := by
  constructor
  · intro h
    choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) k).1 (congrFun h i)
    exact ⟨q, funext fun i => by simp [hq i]⟩
  · rintro ⟨q, rfl⟩; ext i; simp

theorem lift (k : ℕ) [NeZero k] (p : ι → ZMod k) : (fun i => (((p i).val : ℤ) : ZMod k)) = p := by
  ext i; simp

theorem proj (k : ℕ) [Fact k.Prime] (H : AddSubgroup (ι → ZMod k)) :
    ∃ P : Matrix ι ι (ZMod k), (∀ p, P *ᵥ p ∈ H) ∧ ∀ p ∈ H, P *ᵥ p = p := by
  let S := AddSubgroup.toZModSubmodule k H
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl S
  refine ⟨LinearMap.toMatrix' (Submodule.projection S q hq), fun p => ?_, fun p hp => ?_⟩
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_mem hq p
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_left hq ⟨p, hp⟩

theorem matrixBlock {R : Type} [Ring R] (J A B C D : Matrix ι ι R) :
    fromBlocks A B C D * fromBlocks J 0 0 J = fromBlocks J 0 0 J * fromBlocks A B C D ↔
      A * J = J * A ∧ B * J = J * B ∧ C * J = J * C ∧ D * J = J * D := by
  simp [fromBlocks_multiply, fromBlocks_inj]

end gen

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem mem_hom_iff2 (L : LatticeRepresentationData Γ ι) (a : Matrix ι ι ℤ) :
    a ∈ Hom L L ⊤ ↔ intMatrixCast4 ℝ a * L.j = L.j * intMatrixCast4 ℝ a ∧ ∀ s, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L.ρ s * intMatrixCast4 ProfiniteIntegers a :=
  ⟨fun h => ⟨h.1, fun s => h.2 s trivial⟩, fun h => ⟨h.1, fun s _ => h.2 s⟩⟩

theorem fromBlocks_mem_hom_sum_iff (L : LatticeRepresentationData Γ ι) (A B C D : Matrix ι ι ℤ) :
    fromBlocks A B C D ∈ Hom (L.sum2 L) (L.sum2 L) ⊤ ↔
      A ∈ Hom L L ⊤ ∧ B ∈ Hom L L ⊤ ∧ C ∈ Hom L L ⊤ ∧ D ∈ Hom L L ⊤ := by
  have e : ∀ (R : Type) [Ring R], intMatrixCast4 R (fromBlocks A B C D) = fromBlocks (intMatrixCast4 R A) (intMatrixCast4 R B) (intMatrixCast4 R C) (intMatrixCast4 R D) :=
    fun R _ => fromBlocks_map _ _ _ _ _
  have h0 : fromBlocks A B C D ∈ Hom (L.sum2 L) (L.sum2 L) ⊤ ↔
      intMatrixCast4 ℝ (fromBlocks A B C D) * fromBlocks L.j 0 0 L.j = fromBlocks L.j 0 0 L.j * intMatrixCast4 ℝ (fromBlocks A B C D) ∧
      ∀ s, intMatrixCast4 ProfiniteIntegers (fromBlocks A B C D) * fromBlocks (L.ρ s) 0 0 (L.ρ s) =
        fromBlocks (L.ρ s) 0 0 (L.ρ s) * intMatrixCast4 ProfiniteIntegers (fromBlocks A B C D) := mem_hom_iff2 (L.sum2 L) _
  rw [h0, e, e, matrixBlock]
  simp only [matrixBlock, mem_hom_iff2]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    exact ⟨⟨a, fun s => (h s).1⟩, ⟨b, fun s => (h s).2.1⟩, ⟨c, fun s => (h s).2.2.1⟩, ⟨d, fun s => (h s).2.2.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a, b, c, d⟩, fun s => ⟨ha s, hb s, hc s, hd s⟩⟩

theorem one_mem_hom_self (L : LatticeRepresentationData Γ ι) : (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ := by
  rw [mem_hom_iff2]; simp

def rightEmbeddedSubgroup (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {p | p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H}
  zero_mem' := ⟨rfl, H.zero_mem⟩
  add_mem' {a b} ha hb := ⟨by
    show a ∘ Sum.inl + b ∘ Sum.inl = 0
    rw [ha.1, hb.1, add_zero], H.add_mem ha.2 hb.2⟩
  neg_mem' {a} ha := ⟨by
    show -(a ∘ Sum.inl) = 0
    rw [ha.1, neg_zero], H.neg_mem ha.2⟩

theorem mem_rightEmbeddedSubgroup {n : ℕ+} {H : AddSubgroup (ι → ZMod n)} {p : ι ⊕ ι → ZMod n} :
    p ∈ rightEmbeddedSubgroup n H ↔ p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H := Iff.rfl

theorem stab_sum_of_stab (L : LatticeRepresentationData Γ ι) (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (st : Stab L n H) :
    Stab (L.sum2 L) n (rightEmbeddedSubgroup n H) := by
  intro s p hp
  rw [mem_rightEmbeddedSubgroup] at hp ⊢
  have e : reduceMod4 n ((L.sum2 L).ρ s) = fromBlocks (reduceMod4 n (L.ρ s)) 0 0 (reduceMod4 n (L.ρ s)) := by
    show (fromBlocks (L.ρ s) 0 0 (L.ρ s)).map _ = _
    rw [fromBlocks_map]; rfl
  rw [e, fromBlocks_mulVec, hp.1]
  refine ⟨?_, ?_⟩
  · ext i; simp
  · simpa using st s _ hp.2

theorem trace_fromBlocks {R : Type} [AddCommMonoid R] (A B C D : Matrix ι ι R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem fromBlocks_witness_of_projector {n : ℕ+} (H : AddSubgroup (ι → ZMod n)) (x0 : Matrix ι ι ℤ)
    (h1 : ∀ p, intMatrixCast4 (ZMod n) x0 *ᵥ p ∈ H) (h2 : ∀ p ∈ H, intMatrixCast4 (ZMod n) x0 *ᵥ p = p) :
    PreservesScaledSubgroup n (rightEmbeddedSubgroup n H) (fromBlocks 0 ((n : ℕ) • (x0 - 1)) x0 0) := by
  intro m hm
  rw [mem_rightEmbeddedSubgroup] at hm
  obtain ⟨k, hk⟩ := (intCast_eq_zero_iff_dvd n (m ∘ Sum.inl)).1 hm.1
  have hmMemH : (fun i => (((m ∘ Sum.inr) i : ℤ) : ZMod n)) ∈ H := hm.2
  have hMatrixSubOne : intMatrixCast4 (ZMod n) (x0 - 1) = intMatrixCast4 (ZMod n) x0 - 1 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  refine ⟨Sum.elim ((x0 - 1) *ᵥ (m ∘ Sum.inr)) (x0 *ᵥ k), ?_, ?_⟩
  · rw [mem_rightEmbeddedSubgroup]
    refine ⟨?_, ?_⟩
    · show (fun i => ((((x0 - 1) *ᵥ (m ∘ Sum.inr)) i : ℤ) : ZMod n)) = 0
      rw [intCast_mulVec_eq, hMatrixSubOne, sub_mulVec, one_mulVec, h2 _ hmMemH, sub_self]
    · show (fun i => (((x0 *ᵥ k) i : ℤ) : ZMod n)) ∈ H
      rw [intCast_mulVec_eq]; exact h1 _
  · rw [fromBlocks_mulVec, hk, zero_mulVec, zero_mulVec, zero_add, add_zero, smul_mulVec, mulVec_smul]
    ext (i | i) <;> rfl

theorem paired_block_construction (adj : IntegralAdjointsAndTraceNondegeneracy) (L : LatticeRepresentationData Γ ι) (χ : Γ → ProfiniteIntegers) (X : ℕ) (right_base_of_compatible_forms : ArithmeticCompatibleForms χ L) (avg : LevelFourRigidity (L.sum2 L) ⊤ X) :
    PairedBlockConstruction L X := by
  intro n H st hn hX
  have : Fact (n : ℕ).Prime := ⟨hn⟩
  have hnNeZero : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 n.ne_zero
  obtain ⟨E, hE⟩ := right_base_of_compatible_forms
  have nd := (adj Γ ι L χ E ⊤ hE).2
  obtain ⟨P, hPMem, hPProp⟩ := proj (n : ℕ) H
  obtain ⟨x0, hx0⟩ : ∃ x0 : Matrix ι ι ℤ, intMatrixCast4 (ZMod n) x0 = P :=
    ⟨P.map fun a => ((a.val : ℕ) : ℤ), by ext i j; simp⟩
  obtain ⟨N, hNPos, hNBound2, hN⟩ := avg n (rightEmbeddedSubgroup n H) (stab_sum_of_stab L n H st)
  obtain ⟨y, hy, hyAux, ty⟩ := hN _ (fromBlocks_witness_of_projector H x0 (by rw [hx0]; exact hPMem) (by rw [hx0]; exact hPProp))
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, y = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks y).symm⟩
  obtain ⟨-, hB, hC, -⟩ := (fromBlocks_mem_hom_sum_iff L A B C D).1 hy
  have he : (n : ℕ) • C - B - ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ :=
    sub_mem (sub_mem (nsmul_mem hC _) hB) (nsmul_mem (one_mem_hom_self L) _)
  have e0 := nd _ he (fun w hw => by
    have a1 := ty (fromBlocks 0 w 0 0) ((fromBlocks_mem_hom_sum_iff L _ _ _ _).2 ⟨zero_mem _, hw, zero_mem _, zero_mem _⟩)
    have a2 := ty (fromBlocks 0 0 w 0) ((fromBlocks_mem_hom_sum_iff L _ _ _ _).2 ⟨zero_mem _, zero_mem _, hw, zero_mem _⟩)
    simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, fromBlocks_multiply, trace_fromBlocks,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_zero, Matrix.one_mul] at a1 a2 ⊢
    simp only [nsmul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination a2 - ((n : ℕ) : ℤ) * a1)
  have e1 : (n : ℕ) • C = B + ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) := by
    rw [← sub_eq_zero, ← sub_sub]; exact e0
  have hCMulMem : ∀ p, intMatrixCast4 (ZMod n) C *ᵥ p ∈ H := by
    intro p
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := hyAux (Sum.elim ((n : ℕ) • k) 0) (by
      rw [mem_rightEmbeddedSubgroup]
      refine ⟨(intCast_eq_zero_iff_dvd n _).2 ⟨k, Sum.elim_comp_inl _ _⟩, ?_⟩
      show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) ∈ H
      rw [show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) = 0 from funext fun i => by simp]
      exact H.zero_mem)
    rw [mem_rightEmbeddedSubgroup] at hm'
    have e2 : ∀ i, (C *ᵥ k) i = m' (Sum.inr i) := by
      intro i
      have := congrFun hy' (Sum.inr i)
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, mulVec_smul,
        Sum.elim_inr, Pi.smul_apply] at this
      simp only [nsmul_eq_mul] at this
      exact Int.eq_of_mul_eq_mul_left hnNeZero this
    have : intMatrixCast4 (ZMod n) C *ᵥ (fun i => ((k i : ℤ) : ZMod n)) = fun i => (((m' ∘ Sum.inr) i : ℤ) : ZMod n) := by
      rw [← intCast_mulVec_eq]; ext i; simp [e2 i]
    rw [this]; exact hm'.2
  have hCMulEq : ∀ p ∈ H, intMatrixCast4 (ZMod n) C *ᵥ p = N • p := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := hyAux (Sum.elim 0 k) (by
      rw [mem_rightEmbeddedSubgroup]; exact ⟨(intCast_eq_zero_iff_dvd n _).2 ⟨0, by ext i; simp⟩, hp⟩)
    rw [mem_rightEmbeddedSubgroup] at hm'
    obtain ⟨q, hq⟩ := (intCast_eq_zero_iff_dvd n (m' ∘ Sum.inl)).1 hm'.1
    have hb : ∀ i, (B *ᵥ k) i = ((n : ℕ) : ℤ) * (((n : ℕ) : ℤ) * q i) := by
      intro i
      have h1 := congrFun hy' (Sum.inl i)
      have h2 := congrFun hq i
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
        Sum.elim_inl, Pi.smul_apply, Function.comp_apply] at h1 h2
      simp only [nsmul_eq_mul] at h1 h2
      rw [h1, h2]
    have hc : ∀ i, (C *ᵥ k) i = ((n : ℕ) : ℤ) * q i + N * k i := by
      intro i
      have := congrFun (congrArg (· *ᵥ k) e1) i
      simp only [smul_mulVec, add_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, hb i] at this
      simp only [nsmul_eq_mul, Nat.cast_mul] at this
      apply Int.eq_of_mul_eq_mul_left hnNeZero
      rw [this]; ring
    rw [← intCast_mulVec_eq]; ext i; simp [hc i]
  have hNCastNe : (N : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd hNPos h; omega
  have hs : ∀ (M : ℕ) p, intMatrixCast4 (ZMod n) (M • C) *ᵥ p = M • (intMatrixCast4 (ZMod n) C *ᵥ p) := by
    intro M p; rw [← smul_mulVec]; congr 1; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  refine ⟨((N : ZMod n)⁻¹).val • C, nsmul_mem hC _, fun p => ?_, fun p hp => ?_⟩
  · rw [hs]; exact nsmul_mem (hCMulMem p) _
  · rw [hs, hCMulEq p hp]; ext i
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ hNCastNe, one_mul]

end TorsionPoints2.P.PairedBlockConstruction

theorem TorsionPoints2.P.paired_common_condition_proof (hTorsion20 : TorsionPoints2.HomSaturationAndIsometricMatchLaws) (adj : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) : TorsionPoints2.StableProjectionFromSumRigidity :=
  fun _ _ _ _ _ L χ X right_base_of_compatible_forms avg => TorsionPoints2.P.PairedBlockConstruction.paired_block_construction adj L χ X right_base_of_compatible_forms avg
