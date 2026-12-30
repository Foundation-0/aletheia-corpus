import ZilberPink.Shimura.SiegelSpace.UnimodularLatticeEmbedding
import ZilberPink.Siegel.GaloisAction.TransformationLaw
import ZilberPink.Siegel.AuxiliaryStatements
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Nondegeneracy

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.PS
open Matrix Complex SiegelZilberPink SiegelZilberPink.ThetaGaloisAction IntermediateField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField T4 lev_and isPrimitiveRoot_ex_eight_mul_sq)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem pb (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem cong_iff {N : ℕ} {A B : Mat g ℤ} : Cong N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem cong_q {N : ℕ} {A B : Mat g ℤ} (h : Cong N A B) : ∃ K, IsIntegralRatMatrix K ∧ toQ A = toQ B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := cong_iff.1 h
  exact ⟨zm K, isIntegralMatrix_intCast K, by rw [← intMatrixCast_nsmul]; exact intMatrixCast_add _ _⟩
def Self (σ : ℂ ≃+* ℂ) (τ : Pt g) : Prop := ∃ (τ' : Pt g) (u : _) (γ : Sp g), Mark σ τ τ' u ∧ act γ.1 τ' = τ

theorem iso (l1 : L1) (l2 : L2) (a1 : GaloisMarkingExists) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → Mat g ℤ} (h : Mark σ τ τ u) {α : Mat g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → IsIntegralRatMatrix (α * toQ (u N) * α⁻¹)) :
    Self σ (rationalSiegelAction α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, hv, -⟩ := a1 M hM dvd_rfl σ _ (ratAction_mem_siegel_and_intertwines_complexStructure l2 hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := galoisMarkingSymplecticCompat_holds_of_lemmas l1 l2 g σ τ τ τ' u v α hα h hv
  obtain ⟨w, -, hw⟩ := (mark_iff.1 hv).2.2.inv (datum l1 hv.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : IsIntegralRatMatrix δ := by
    obtain ⟨a, a0, za⟩ := exists_isIntegralMatrix_nat_smul δ
    obtain ⟨b, b0, zb⟩ := exists_isIntegralMatrix_nat_smul α⁻¹
    have N0 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ N0 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, zK, e1⟩ := cong_q (hc _ N0)
    obtain ⟨K', zK', e2⟩ := cong_q (cg_iff.2 (((rho _).map_mul _ _).trans ((hw _ N0).2.trans (rho _).map_one.symm)))
    rw [toQ_mul, show toQ (1 : Mat g ℤ) = 1 from intMatrixCast_one] at e2
    rw [toQ_mul, toQ_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have zw : IsIntegralRatMatrix (toQ (w (D * (N₀ * (a * b))))) := isIntegralMatrix_intCast _
    generalize toQ (v _) = x, toQ (u _) = y, toQ (w _) = x' at *
    have e3 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have e4 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [e4, e3]
    exact ((s.add (((za.mul zK).mul zb).smul _)).mul zw).sub ((za.mul zK').smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (intCastMatrix_inj ?_)⟩, hv, ?_⟩
  · rw [intCastMatrix_mul, intCastMatrix_mul, intCastMatrix_symplecticJ]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(l2 g).1, ← e]; exact ((((l2 g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem degLe_finrank_of_in {M : ℕ} {k : Fld} {τ : Pt g} (h : ThetaPointInField M k τ) : DegLe ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem deg (base : SiegelZilberPink.ThetaBaseExists) (t4 : T4) (g : ℕ) : Lev fun M => ∃ C : ℕ, ∀ (k : Fld) (τ : Pt g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → Self σ τ) → ∃ k₁, ThetaPointInField M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, t4⟩ := t4 g M 1 𝒯 b hM
  have zi : IsIntegral ℚ _ := ((isPrimitiveRoot_ex_eight_mul_sq hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional zi
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := t4 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (l4 : L4) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (idl : IdealDenominatorBound) (base : SiegelZilberPink.ThetaBaseExists) (t4 : T4) (cxb : SiegelZilberPink.SiegelComplexityBound) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : Fld) (τ : Pt g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → Self σ τ) →
      Tight 𝔩 τ → 𝔩 ≤ SiegelZilberPink.mt τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, Den (𝔩 : Set (Mat g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := lev_and (deg base t4 g) (cxb g)
  obtain ⟨⟨C, dg⟩, a, b, cb⟩ := H M hM dvd_rfl
  obtain ⟨e, idl⟩ := idl g
  obtain ⟨c, hc⟩ := pb (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := cb _ τ i.1 (degLe_finrank_of_in i)
  obtain ⟨m1, m2⟩ := (l4 g).2.2.2.2 τ i.1
  have n1 := ((l11 g τ).2.1 _ h1).1
  have n2 := ((l11 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → ws x τ ⊆ ws y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : ws (SiegelZilberPink.mt τ) τ = ws 𝔥 τ := ((((l9 g _ τ n2).2.2.2.1 _ n1).2 (mono (m2 _ h1.2.2))).2 h2.le)
  obtain ⟨𝔩₀, o1, o2, o3, o4⟩ := (l10 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (l10 g 𝔩₀ τ).2 o2
  obtain ⟨-, q1, q2⟩ := (l10 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := idl 𝔥 𝔩₀ τ N n1 o2.1 o1 o4 p1 h3
  obtain ⟨N₂, r3, r4⟩ := idl 𝔩₀ 𝔩 τ N₁ o2.1 t.1 (q2 _ τ o2.1 (by rw [o3, ← w]; exact mono m))
    ((p2 _ τ n2 (by rw [o3, w])).trans (m2 _ (((l4 g).2.2.1 𝔩 _).2 t.1.2.2))) q1 r2
  refine ⟨N₂, r3.trans (le_trans ?_ (hc _)), r4⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end ShimuraZilberPink.PS
