module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength
public import AbcConjecture.Foundations.HadamardValuedLattices.WordNormalForm
public import AbcConjecture.Foundations.HadamardValuedLattices.Strictification
import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.Completion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PreLen
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle (A B C : M.toPP.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := RelLength.rel_triangle M A B C
theorem rel_inf_le (A B C : M.toPP.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := RelLength.rel_inf_le M A B C
theorem rel_sup_le (A B C : M.toPP.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := RelLength.rel_sup_le M A B C
theorem rel_map_le (t : Matrix κ ι R) (A B : M.toPP.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  RelLength.rel_map_le M t A B
theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toPP.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  RelLength.rel_comap_le M t A B
end PreLen
namespace PreLen
variable {R : Type} [CommRing R]
theorem exists_len (M : PreLen.{u} R) (h : M.Complete) : ∃ (N : Len.{u} R) (φ : M.toPP.Hom N.toPP),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelLength.exists_len M h
def _root_.AbcFoundations.PP.Hom.Dense {M : PP.{u} R} {N : PreLen.{u} R} (φ : M.Hom N.toPP) : Prop :=
  ∀ ι [Fintype ι] (B : N.toPP.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem Complete.exists_lim {M : PreLen.{u} R} (h : M.Complete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toPP.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (RelLength.exists_lim h (RelLength.cauchySeq_iff.2 hA)).imp fun _ => RelLength.tendsto_iff.1
theorem complete_of_lim {M : PreLen.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toPP.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.Complete :=
  RelLength.complete_of_lim fun ι _ A hA => (h ι A (RelLength.cauchySeq_iff.1 hA)).imp fun _ => RelLength.tendsto_iff.2
theorem _root_.AbcFoundations.PP.Hom.Dense.extend {M : PP.{u} R} {N P : Len.{u} R} {φ : M.Hom N.toPP}
    (hφ : PP.Hom.Dense (N := N.toPreLen) φ) (ψ : M.Hom P.toPP) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toPP.Hom P.toPP, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := RelLength.exists_extend hφ h
theorem rel_mapMat (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toPP.defEnd)
    (A : M.toPP.Sub ι) (B : M.toPP.Sub κ) : M.rel (A.mapMat t ⊔ B) B = M.rel A (B.comapMat t) :=
  (RelLength.rel_sup_left M _ B).trans (RelLength.rel_mapMat_left M t A B)
theorem rel_mapEnd (M : PreLen.{u} R) {ι : Type} [Fintype ι] (f : M.toPP.defEnd) (A B : M.toPP.Sub ι) :
    M.rel (A.mapEnd f ⊔ B) B = M.rel A (B.comapEnd f) :=
  (RelLength.rel_sup_left M _ B).trans (RelLength.rel_mapEnd_left M f A B)
theorem rel_pi (M : PreLen.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toPP.Sub ι) :
    M.rel (PP.Sub.pi A) (PP.Sub.pi B) = ∑ j, M.rel (A j) (B j) := RelLength.rel_pi M A B
theorem rel_rows (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toPP.Sub κ) :
    M.rel (A.rows ι) (B.rows ι) = Fintype.card ι * M.rel A B := RelLength.rel_rows M A B
theorem exists_completion' (M : PreLen.{u} R) :
    ∃ (N : Len.{u} R) (φ : M.toPP.Hom N.toPP), PP.Hom.Dense (N := N.toPreLen) φ ∧
      ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelLength.exists_completion M
theorem exists_completion (M : PreLen.{u} R) : ∃ (N : Len.{u} R) (φ : M.toPP.Hom N.toPP),
    ∀ ι [Fintype ι] (A B : M.toPP.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exists_completion'
  ⟨N, φ, h.2⟩
end PreLen

end AbcFoundations
