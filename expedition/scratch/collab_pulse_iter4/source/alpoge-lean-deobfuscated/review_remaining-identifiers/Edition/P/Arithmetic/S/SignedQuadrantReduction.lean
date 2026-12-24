/- Reading edition
Combines coordinate sign changes, low-degree alternatives and first-quadrant estimates to
extend a counting dichotomy to the entire rational plane.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace SignedQuadrants

def signedScaling (a b : ℤ) : Fin 2 → BinaryPolynomial2 := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem sign_substitution_comp_self (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (signedScaling a b)).comp (aeval (signedScaling a b)) = AlgHom.id ℚ BinaryPolynomial2 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [signedScaling]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [signedScaling]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def signAutomorphism (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
  AlgEquiv.ofAlgHom (aeval (signedScaling a b)) (aeval (signedScaling a b))
    (sign_substitution_comp_self a b ha hb) (sign_substitution_comp_self a b ha hb)

theorem point_map_sign_automorphism (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    automorphismPointMap (signAutomorphism a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [automorphismPointMap, signAutomorphism, ev, signedScaling]

theorem left_tail_mono {f : BinaryPolynomial2} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : SectorExceptionalCase f S) :
    SectorExceptionalCase f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | hAlt4 | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t htMem => hS (ht t htMem)⟩
  · exact Or.inr (Or.inl hAlt4)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem left_tail_of_first_degree_le_one {g : BinaryPolynomial2} (h : g.degreeOf 0 ≤ 1) : SectorExceptionalCase g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [automorphismPointMap, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem left_tail_of_total_degree_le_two (hL : QuadraticCaseTrichotomy) {g : BinaryPolynomial2} (h : g.totalDegree ≤ 2) : SectorExceptionalCase g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact left_tail_of_first_degree_le_one hd

theorem signed_quadrant_dichotomy (hT : CoordinateChangeTransport) (hL : QuadraticCaseTrichotomy) (hM : Quantitative2) (f : BinaryPolynomial2) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : SectorExceptionalCase f Set.univ ∨ HasPowerSavingCount f (automorphismPointMap (signAutomorphism a b ha hb) '' firstQuadrant) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := signAutomorphism a b ha hb
  have h0 : automorphismPointMap σ 0 = 0 := by simp [σ, point_map_sign_automorphism]
  have hTailTransfer : SectorExceptionalCase (σ f) Set.univ → SectorExceptionalCase f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (hTailTransfer (left_tail_of_total_degree_le_two hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f firstQuadrant h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, point_map_sign_automorphism]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (hTailTransfer (left_tail_mono (Set.subset_univ _) hs))

theorem quadrant_subset_signed_image (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ automorphismPointMap (signAutomorphism a b ha hb) '' firstQuadrant := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [point_map_sign_automorphism, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end SignedQuadrants

open SignedQuadrants in
theorem assemble_four_quadrants : WholePlaneAssembly := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      SectorExceptionalCase f Set.univ ∨ HasPowerSavingCount f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (signed_quadrant_dichotomy hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (quadrant_subset_signed_image a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end ArithmeticCore.Deduction2.BinaryValues2
