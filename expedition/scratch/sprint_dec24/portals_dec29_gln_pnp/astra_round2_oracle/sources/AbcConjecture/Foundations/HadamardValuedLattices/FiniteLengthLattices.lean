module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLengthLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationCone
import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength.FiniteLength

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] (M : FiniteLengthSystem.{u} R)
abbrev Sub (ι : Type) := M.toPP.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def lg (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_sSup (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := RelLength.exists_isLUB s
theorem exists_sInf (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := RelLength.exists_isGLB s
theorem length_modular₂ (A B : M.Sub ι) : lg (A ⊔ B) + lg (A ⊓ B) = lg A + lg B := RelLength.len_modular A B
theorem length_strictMono : StrictMono (lg : M.Sub ι → ℝ) := RelLength.len_strictMono
theorem exists_upperBound_tendsto_length (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => lg (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => lg (a n)) atTop (𝓝 (lg b)) := RelLength.len_up a h
theorem length_down₂ (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => lg (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => lg (a n)) atTop (𝓝 (lg b)) := RelLength.len_down a h
theorem length_bot₂ : lg (⊥ : M.Sub ι) = 0 := by rw [lg, M.rel_of_le le_rfl]; rfl
instance : RkLat (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toPP.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toPP.Sub ι))
  sSup s := (exists_sSup s).choose
  sInf s := (exists_sInf s).choose
  isLUB_sSup s := (exists_sSup s).choose_spec
  isGLB_sInf s := (exists_sInf s).choose_spec
  val := lg
  modular := length_modular₂
  strict := length_strictMono
  up := exists_upperBound_tendsto_length
  down := length_down₂
  val_bot := length_bot₂
theorem val_eq_length (A : M.Sub ι) : val A = lg A := rfl
def mass (M : FiniteLengthSystem.{u} R) : ℝ := lg (⊤ : M.Sub Unit)
theorem length_top_eq : lg (⊤ : M.Sub ι) = Fintype.card ι * M.mass := by
  rw [lg, RelLength.rel_top_bot, ENNReal.toReal_mul, ENNReal.toReal_natCast, mass, lg]
theorem length_eq_map_add_ker (t : Matrix κ ι R) (A : M.Sub ι) : lg A = lg (A.map t) + lg (A ⊓ PP.Sub.comap t ⊥) :=
  RelLength.len_eq_image_add_ker (RelLength.rel_map_left _ t A ⊥)
theorem length_oplus (A : M.Sub ι) (B : M.Sub κ) : lg (A.oplus B : M.Sub (ι ⊕ κ)) = lg A + lg B := by
  rw [lg, RelLength.rel_oplus_bot, ENNReal.toReal_add (RelLength.rel_ne_top _ _) (RelLength.rel_ne_top _ _), lg, lg]
abbrev F (M : FiniteLengthSystem.{u} R) := Fil (M.Sub Unit)
theorem rel_ne_top (A B : M.Sub ι) : M.rel A B ≠ ∞ := RelLength.rel_ne_top A B
theorem rel_eq_ofReal (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ValLat.rel A B) := by
  have h : ValLat.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (RelLength.len_eq_add A B)
  rw [h, ENNReal.ofReal_toReal (rel_ne_top A B)]
theorem toReal_rel (A B : M.Sub ι) : (M.rel A B).toReal = ValLat.rel A B := by
  rw [rel_eq_ofReal, ENNReal.toReal_ofReal (ValLat.rel_nonneg A B)]
theorem mass_eq : AbcFoundations.mass (M.Sub Unit) = M.mass := rfl
theorem mass_sub : AbcFoundations.mass (M.Sub ι) = Fintype.card ι * M.mass := length_top_eq
theorem length_pi₂ {J : Type} [Fintype J] (A : J → M.Sub ι) : lg (PP.Sub.pi A : M.Sub (ι × J)) = ∑ j, lg (A j) := by
  rw [lg, ← PP.Sub.pi_bot, M.rel_pi, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]
  rfl
theorem length_pow₃ (U : M.Sub Unit) : lg (U.pow ι : M.Sub ι) = Fintype.card ι * lg U := by
  rw [lg, ← PP.Sub.pow_bot, RelLength.rel_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, lg]
theorem length_map_le₆ (t : Matrix κ ι R) (A : M.Sub ι) : lg (A.map t : M.Sub κ) ≤ lg A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (length_eq_map_add_ker t A).ge
theorem length_eq_mapEnd_add_inf_ker (f : M.toPP.defEnd) (A : M.Sub ι) :
    lg A = lg (A.mapEnd f : M.Sub ι) + lg (A ⊓ PP.Sub.comapEnd f ⊥) :=
  RelLength.len_eq_image_add_ker (RelLength.rel_mapEnd_left _ f A ⊥)
theorem d1_map (t : Matrix κ ι R) (A B : M.Sub ι) : ValLat.d1 (A.map t : M.Sub κ) (B.map t) ≤ ValLat.d1 A B := by
  simp only [ValLat.d1_eq, ← toReal_rel]
  gcongr
  exacts [rel_ne_top _ _, M.rel_map_le t A B, rel_ne_top _ _, M.rel_map_le t B A]
theorem d1_comap (t : Matrix κ ι R) (A B : M.Sub κ) :
    ValLat.d1 (A.comap t : M.Sub ι) (B.comap t) ≤ ValLat.d1 A B := by
  simp only [ValLat.d1_eq, ← toReal_rel]
  gcongr
  exacts [rel_ne_top _ _, M.rel_comap_le t A B, rel_ne_top _ _, M.rel_comap_le t B A]
theorem map_iSup {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (PP.Sub.gc_map_comap t).l_iSup
theorem comap_iInf {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap t : M.Sub ι) = ⨅ j, ((A j).comap t : M.Sub ι) := (PP.Sub.gc_map_comap t).u_iInf
theorem coe_iSup {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, PP.Sub.coe_finsetSup]
theorem iSup_col (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, PP.Sub.col (fun k => t k i) (U i) : M.Sub κ) =
    (PP.Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((coe_iSup _).trans (RelLength.iSup_col t U))
theorem pow_lip (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [val_eq_length, length_pow₃, mul_sub, le_refl]
def powFiltration (ι : Type) [Fintype ι] (x : M.F) : Fil (M.Sub ι) :=
  Fil.mapLip ⟨PP.Sub.pow ι, fun _ _ => PP.Sub.pow_mono⟩ (Fintype.card ι) pow_lip PP.Sub.pow_top PP.Sub.pow_bot x
@[simp] theorem powFiltration_step (x : M.F) (a : ℝ) : (powFiltration ι x).step a = (x.step a).pow ι := rfl

def PreservesLength {M N : FiniteLengthSystem.{u} R} (φ : M.toPP.Hom N.toPP) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), lg (M := N) (φ.app ι A) = lg A
namespace PreservesLength
variable {M N P : FiniteLengthSystem.{u} R} {φ : M.toPP.Hom N.toPP} (h : PreservesLength φ)
theorem id (M : FiniteLengthSystem.{u} R) : PreservesLength (PP.Hom.id M.toPP) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.toPP.Hom P.toPP} (h' : PreservesLength ψ) : PreservesLength (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem valRel (A B : M.Sub ι) : ValLat.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValLat.rel A B := by
  simp only [ValLat.rel, val_eq_length, ← φ.app_inf, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal, rel_eq_ofReal, h.valRel]
theorem d1 (A B : M.Sub ι) : ValLat.d1 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValLat.d1 A B := by
  rw [ValLat.d1_eq, ValLat.d1_eq, h.valRel, h.valRel]
theorem le_iff {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => ValLat.le_of_rel ((h.valRel A B).symm.trans (ValLat.rel_of_le l)).le, φ.mono⟩
theorem injective : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.le_iff.1 e.le) (h.le_iff.1 e.ge)
theorem mass : N.mass = M.mass := by rw [FiniteLengthSystem.mass, ← φ.app_top, h, FiniteLengthSystem.mass]
theorem app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  RelLength.map_iSup_of_val (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  RelLength.map_iInf_of_val (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end PreservesLength
theorem keepsLg_of_rel {M N : FiniteLengthSystem.{u} R} {φ : M.toPP.Hom N.toPP}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : PreservesLength φ := fun ι _ A => by
  rw [lg, ← φ.app_bot, h, lg]
def mapFiltration₂ {M N : FiniteLengthSystem.{u} R} (φ : M.toPP.Hom N.toPP) (h : ∀ A : M.Sub Unit, lg (M := N) (φ.app Unit A) = lg A)
    (x : M.F) : N.F :=
  Fil.mapVal (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FiniteLengthSystem

end AbcFoundations
