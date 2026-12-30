module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subsystems.ClosedClasses

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R]

theorem Sub.ker_fromRows {M : PP.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.comap (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap k ⊥ ⊓ Sub.comap p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.coe_inf, Submodule.mem_inf, Sub.mem_comap, Sub.coe_bot, Submodule.mem_bot, act_fromRows,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem exists_pair (M N : PP.{u} R) : ∃ (P : PP.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := exists_projHom (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := exists_projHom (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨piSub (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end PP

namespace FiniteLengthSystem
open PP
variable {R : Type} [CommRing R] {M N : FiniteLengthSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem length_map_inf_ker (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    lg ((S ⊓ Sub.comap k ⊥).map p : M.Sub ι) =
      lg (S.map (Matrix.fromRows p k) : M.Sub _) - lg (S.map k : M.Sub κ) := by
  have h₁ := length_eq_map_add_ker k S
  have h₂ := length_eq_map_add_ker (Matrix.fromRows p k) S
  have h₃ := length_eq_map_add_ker p (S ⊓ Sub.comap k ⊥)
  rw [Sub.ker_fromRows, ← inf_assoc] at h₂
  linarith

theorem pi_map_eq_iSup (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.pi U).map t = (⨆ i, Sub.col (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (iSup_col (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    lg (M := M) (⨆ i, Sub.col (fun k => t k i) (U (a i))) = lg (M := N) (⨆ i, Sub.col (fun k => t k i) (V (a i))))
include hU hV h

theorem length_app_word {P : PP.{u} R} (φ : P.Hom M.toPP) (ψ : P.Hom N.toPP) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : Word (Set.range W) ι A) : lg (M := N) (ψ.app ι A) = lg (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.normal
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.app_top, hU], by rw [e, ψ.app_top, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.app_map, Hom.app_inf, Hom.app_comap, Hom.app_bot, Hom.app_pi, ha, ha', length_map_inf_ker,
    pi_map_eq_iSup]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem exists_hom_of_cl (hgen : ∀ (ι : Type) [Fintype ι],
      ValLat.cl (L := M.Sub ι) {A | Word (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toPP.Hom N.toPP, (∀ j, χ.app Unit (U j) = V j) ∧ PreservesLength χ := by
  obtain ⟨P, φ, ψ, pair⟩ := exists_pair M.toPP N.toPP
  choose W hφ hψ using fun j => pair (U j) (V j)
  have words := opClosed_word (Set.range W)
  have word : ∀ ι [Fintype ι] A, Word (Set.range W) ι (words.incl.app ι A) := fun ι _ A =>
    words.range_incl.le ⟨A, rfl⟩
  have dense : Hom.Dense (N := M.toPreLen) (φ.comp words.incl) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.exists_word (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := words.range_incl.ge hA'
    refine ⟨A'', lt_trans ?_ hδε⟩
    rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (ValLat.rel_nonneg ..) (ValLat.rel_nonneg ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← ValLat.d1_eq, ValLat.d1_comm]
    exact d
  have same : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp words.incl).app ι A) ((ψ.comp words.incl).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp words.incl).app ι A) ((φ.comp words.incl).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, rel_eq_ofReal, rel_eq_ofReal, ValLat.rel, ValLat.rel, ← Hom.app_inf,
      ← Hom.app_inf]
    simp only [val_eq_length, Hom.comp_app, length_app_word hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.Dense.extend (N := M.toLen) (P := N.toLen) dense (ψ.comp words.incl) 1 same
  refine ⟨χ, fun j => ?_, keepsLg_of_rel fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := words.range_incl.ge (Word.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.comp_app, Hom.comp_app, hA, hφ, hψ] at this
end Tagged
end FiniteLengthSystem

end AbcFoundations
