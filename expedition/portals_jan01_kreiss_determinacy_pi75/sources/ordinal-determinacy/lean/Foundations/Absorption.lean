import Foundations.FirstMissing

/-! Absorption (Berkeley Proposition 3.1). Take B to be the entire
inner power set of the algebra. The first pattern missed by B would
give a new member of B by Separation at the seed. This avoids needing
the internal definition of the family of measures for absorption. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {M J I C B Y F U x : Z} {j : Image M}

theorem represented (m : ModelsZF M) (d : ModelsZF J) (sub : J ⊆ M)
    (hi : I ∈ J) (o : I.IsOrdinal) (hc : C ∈ J) (hb : B ∈ J)
    (all : ∀ V ∈ J, V ⊆ C → V ∈ B) (hy : Y ∈ J) (hf : F ∈ J)
    (f : Onto Y (C ∪ B) F) (seed : AtSeed.Internal J Y j) (h : x ∈ j.map I) :
    ∃ V ∈ B, Value j.map C V x := by
  let a := imageSupport j.map Y
  let P := Missing a (j.map F) (j.map C) (j.map B)
  have e (u : Z) : P u ↔ ¬ ∃ V ∈ B, Value j.map C V u :=
    missing_iff m j (sub hy) (sub hc) (sub hb) (sub hf) f
  by_contra no
  have r := ordinal_image m j (sub hi) o
  obtain ⟨z,l⟩ := least (P := P) r ⟨x,h,(e x).mpr no⟩
  let v := ![I,F,C,B]
  have hv : InModel J v := by intro i; fin_cases i; exact hi; exact hf; exact hc; exact hb
  let V := C.sep fun A => test a (j.map A) (j.map ∘ v)
  have u : V ∈ J := seed.collect m d sub test_code hc hv
  refine (e z).mp l.2.1 ⟨V,all V u sep_subset,fun A k => ?_⟩
  rw [show V = C.sep (fun A => test a (j.map A) (j.map ∘ v)) from rfl,mem_sep,and_iff_right k]
  refine ⟨?_,fun g => ⟨z,l,g⟩⟩
  rintro ⟨y,ly,t⟩
  rwa [l.unique r ly]

theorem value_unique {f : Z → Z} {V : Z} (a : U ⊆ C) (b : V ⊆ C)
    (u : Value f C U x) (v : Value f C V x) : U = V := by
  ext A
  exact ⟨fun h => (v A (a h)).mpr ((u A (a h)).mp h),
    fun h => (u A (b h)).mpr ((v A (b h)).mp h)⟩

end
end UniversalDet.Foundations.Point

namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {M C U : Z} {η : Ord}

theorem absorb (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem) (hi : η.toZFSet ∈ (N M).carrier)
    (hc : C ∈ (N M).carrier) (hu : U ∈ M) (u : Ultra M η.toZFSet C U) :
    U ∈ (N M).carrier := by
  let J := (N M).carrier
  let B := C.powerset ∩ J
  have b := canonical_of_supply m cnt unb (h _ m cnt unb)
  have d := b.zf
  have hb : B ∈ J := d.power _ hc
  have ne : (C ∪ B).Nonempty := ⟨_,mem_union.mpr (.inl (u.onAlgebra u.unit))⟩
  obtain ⟨Y,hy,a,F,hf,f⟩ := b.surj _ (d.un hc hb) ne
  obtain ⟨δ,lt,s,k,seed⟩ := AtSeed.choose m cnt unb h hy a (sub M hc)
  obtain ⟨x,hx,w⟩ := Point.on_seed m.1 (sub M hi) (sub M hc) hu u s lt k
  obtain ⟨V,hV,r⟩ := Point.represented m.1 d (sub M) hi (isOrdinal_toZFSet _) hc hb
    (fun _ l t => mem_inter.mpr ⟨mem_powerset.mpr t,l⟩) hy hf f seed hx
  obtain ⟨p,v⟩ := mem_inter.mp hV
  rwa [Point.value_unique u.onAlgebra (mem_powerset.mp p) w r]

end
end UniversalDet.Foundations.Berkeley
