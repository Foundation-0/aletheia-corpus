import Comparison.Internal

/-! Ordinal UA with the uncollapsed product presentation of the
iterated ultrapower. The factors are internal, and the two paths
agree for every old parameter, independently of representatives. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


def Commute (D I P U V : Z) :=
  ∀ x ∈ D, (∃ K f, Rep D I K f ∧ ConstantClass U f x) ∧
    (∃ L g, Rep D I L g ∧ ConstantClass V g x) ∧
    ∀ K f L g, Rep D I K f → Rep D I L g → ConstantClass U f x → ConstantClass V g x →
      Sat .eq P (pull I K f .fst) (pull I L g .snd)

def UAAt (D I : Z) :=
  ∀ U V, IsMeasure D I U → IsMeasure D I V →
    ∃ P F G, IsMeasure D (prod I I) P ∧ Internal D I P U F .fst ∧
      Internal D I P V G .snd ∧ Commute D I P U V

theorem commute (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (p : IsMeasure D (prod I I) P) (l : Factor D I P U .fst) (r : Factor D I P V .snd) :
    Commute D I P U V := by
  intro x hx
  refine ⟨constant_exists m hi u hx,constant_exists m hi v hx,?_⟩
  intro K f L g a b h k
  obtain ⟨S,s,t⟩ := l.triangle _ _ _ a h
  obtain ⟨T,q,w⟩ := r.triangle _ _ _ b k
  refine ⟨_,p.inter _ s _ q,?_⟩
  intro i e y j z d
  obtain ⟨c,f⟩ := mem_inter.mp e
  have hi' := (p.parts s).2 c
  exact (((l.map _ _ a).fn.2 i hi').unique j (t i c)).trans
    (((r.map _ _ b).fn.2 i hi').unique d (w i f)).symm

theorem from_comparisons (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (c : Comparisons D I) : UAAt D I := by
  intro U V u v
  obtain ⟨F,G,h,k,law⟩ := c _ _ u v
  have p := limit_measure m dc hi u h
  have e (R) (hr : R ∈ powers D (prod I I)) : R ∈ limit D I U F ↔ major D I F R ∈ U :=
    mem_sep.trans (and_iff_right hr)
  have l := internal m hi u h p .fst e
  have r := internal m hi v k p .snd (fun _ hr => (e _ hr).trans (law _ hr))
  exact ⟨_,_,_,p,l,r,commute m hi u v p l.embedding r.embedding⟩

theorem to_comparisons (m : ModelsZF D) (hi : I ∈ D) (c : UAAt D I) : Comparisons D I := by
  intro U V u v
  obtain ⟨P,F,G,_,l,r,_⟩ := c _ _ u v
  refine ⟨_,_,l.family,r.family,?_⟩
  intro R hr
  obtain ⟨f,a⟩ := l.sections _ hr
  obtain ⟨g,b⟩ := r.sections _ hr
  have z := (mem_powers.mp hr).1
  exact ((l.iterate _ hr _ a).trans (iterated m hi u l.family z a)).symm.trans
    ((r.iterate _ hr _ b).trans (iterated m hi v r.family z b))

end Square

def UA (D : Z) := ∀ I ∈ D, I.IsOrdinal → Square.UAAt D I

theorem ordinal_UA (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (gold : Square.Goldberg38 D) : UA D :=
  fun _ hi o => Square.from_comparisons m dc hi (Square.comparisons m dc ta gold hi o)

structure Consequences (D : Z) : Prop where
  ordered : ∀ I ∈ D, I.IsOrdinal → WellOrdered (IsMeasure D I) (Ketonen D I)
  test : ∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V →
    (Ketonen D I U V ↔ comparisonSet D I U V ∈ quasi D (powers D I))
  normal : ∀ I ∈ D, I.IsOrdinal → WellOrdered (OrdNormal D I) (Mitchell D I)
  fine : ∀ X ∈ D, FineMeasure D X (quasi D X) ∧
    (∀ A, A ∈ quasi D X ↔ Language.QuasiClub D X A) ∧ ∀ U, FineMeasure D X U → U = quasi D X

theorem abstract_result (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    Consequences D :=
  ⟨fun _ hi o => ketonen_order m dc ta hi o,
    fun _ hi o _ _ u v => ketonen_iff m dc ta hi o u v,
    fun _ hi o => mitchell_order m dc ta hi o,fun _ hx => Language.uniqueness m dc ta hx⟩

theorem with_UA (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (gold : Square.Goldberg38 D) : Consequences D ∧ UA D :=
  ⟨abstract_result m dc ta,ordinal_UA m dc ta gold⟩

end
end UniversalDet.TA
