import Expanded.Named.Ranks

/-! A single first-order assertion over W for the named-family theorem.
The section and all bijections witnessing uniformity are elements of W. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice
variable {D K M W I C U B A : Z} {Ω : Cardinal.{0}} {ι : Type}

def Power (W I C : Z) :=
  ∀ X ∈ W, X ∈ C ↔ ∀ x ∈ X, x ∈ I

def Test (W I C U : Z) :=
  (∀ X ∈ U, X ∈ C) ∧ I ∈ U ∧
  (∀ X ∈ U, ∃ x ∈ X, x = x) ∧
  (∀ X ∈ U, ∀ Y ∈ C, (∀ x ∈ X, x ∈ Y) → Y ∈ U) ∧
  (∀ X ∈ U, ∀ Y ∈ U, ∃ Z₀ ∈ U, ∀ x ∈ I, x ∈ Z₀ ↔ x ∈ X ∧ x ∈ Y) ∧
  (∀ X ∈ C, X ∈ U ∨ ∃ Y ∈ U, ∀ x ∈ I, x ∈ Y ↔ x ∉ X) ∧
  (∀ X ∈ U, FullSize W I X)

def Realizes (W I C A B : Z) :=
  (∀ z ∈ C, ∃ U ∈ B, Verdict I A U z) ∧
  ∃ b ∈ W, IsFunc C B b ∧ Bounds.Injects C B b ∧
    ∀ z ∈ C, ∀ U ∈ B, pair z U ∈ b → Verdict I A U z

def OneSequence (W I A : Z) :=
  ∃ C ∈ W, Power W I C ∧ IsFunc I C A ∧
    ∀ B ∈ W, (∃ z ∈ B, z = z) → Internal W B →
      (∀ U ∈ B, Test W I C U) → Realizes W I C A B

def PatternLaw (W I : Z) := ∃ A ∈ W, OneSequence W I A

theorem test_code (i c u : ι) :
    Expressible (fun W v => Test W (v i) (v c) (v u)) := by
  unfold Test FullSize Onto Bounds.Injects
  firstOrder

theorem realizes_code (i c a b : ι) :
    Expressible (fun W v => Realizes W (v i) (v c) (v a) (v b)) := by
  unfold Realizes Verdict Bounds.Injects
  firstOrder

theorem one_sequence_code (i a : ι) :
    Expressible (fun W v => OneSequence W (v i) (v a)) := by
  unfold OneSequence Power
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj (Expressible.mapping _ _ _)
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl (internal_code _)
  apply Expressible.impl
  · apply Expressible.boundedAll
    apply test_code
  apply realizes_code

theorem pattern_code (i : ι) : Expressible (fun W v => PatternLaw W (v i)) := by
  unfold PatternLaw
  apply Expressible.bound
  apply one_sequence_code

theorem power_iff (m : ModelsZF W) (hc : C ∈ W) :
    Power W I C ↔ C = powers W I := by
  constructor
  · intro h
    ext X
    rw [mem_powers]
    exact ⟨fun p => ⟨m.trans _ hc p,(h _ (m.trans _ hc p)).mp p⟩,fun p => (h _ p.1).mpr p.2⟩
  rintro rfl X hx
  exact mem_powers.trans (and_iff_right hx)

theorem test_iff (hu : U ∈ W) :
    Test W I (powers W I) U ↔ Uniform W I U := by
  constructor
  · rintro ⟨onI,unit,ne,up,inter,choice,size⟩
    refine ⟨hu,⟨fun {_} => onI _,unit,?_,up,?_,?_⟩,size⟩
    · intro h
      obtain ⟨x,p,_⟩ := ne _ h
      exact notMem_empty _ p
    · intro X hx Y hy
      obtain ⟨Z₀,hZ,e⟩ := inter X hx Y hy
      have eq : Z₀ = X ∩ Y := by
        ext x
        rw [mem_inter]
        exact ⟨fun h => (e _ ((mem_powers.mp (onI _ hZ)).2 h)).mp h,
          fun h => (e _ ((mem_powers.mp (onI _ hx)).2 h.1)).mpr h⟩
      exact eq ▸ hZ
    intro X hx
    rcases choice X hx with h|⟨Y,hy,e⟩
    · exact .inl h
    right
    have eq : Y = I \ X := by
      ext x
      rw [mem_sdiff]
      exact ⟨fun h =>
        let t := (mem_powers.mp (onI _ hy)).2 h
        ⟨t,(e _ t).mp h⟩,fun h => (e _ h.1).mpr h.2⟩
    exact eq ▸ hy
  rintro ⟨_,u,size⟩
  refine ⟨fun _ h => u.onAlgebra h,u.unit,?_,fun X hx Y hy s =>
    u.upward X hx Y hy (fun {_} => s _),?_,?_,size⟩
  · intro X hx
    by_contra! e
    have eq : X = ∅ := by
      ext x
      exact ⟨fun h => (e _ h rfl).elim,fun h => (notMem_empty _ h).elim⟩
    exact u.proper (eq ▸ hx)
  · exact fun X hx Y hy => ⟨_,u.inter _ hx _ hy,fun _ _ => mem_inter⟩
  intro X hx
  rcases u.decides X hx with h|h
  · exact .inl h
  exact .inr ⟨_,h,fun _ hi => mem_sdiff.trans (and_iff_right hi)⟩

theorem realizes_iff :
    Realizes W I (powers W I) A B ↔ Patterns W I A B := by
  constructor
  · rintro ⟨a,b,hb,f,inj,q⟩
    refine ⟨a,b,hb,f,inj,?_⟩
    intro z U p
    obtain ⟨hz,hu⟩ := pair_mem_prod.mp (f.1 p)
    exact q z hz U hu p
  rintro ⟨a,b,hb,f,inj,q⟩
  exact ⟨a,b,hb,f,inj,fun z _ U _ => q z U⟩

theorem one_sequence_iff (r : Integration.Joint Ω D K W) (hi : I ∈ W) :
    OneSequence W I A ↔ IsFunc I (powers W I) A ∧ Applies D W I A := by
  have m := r.zfc.1
  constructor
  · rintro ⟨C,c,h,f,t⟩
    obtain rfl := (power_iff m c).mp h
    refine ⟨f,?_⟩
    rintro B ⟨x,hx⟩ d u
    exact realizes_iff.mp (t B d.1 ⟨x,hx,rfl⟩ ((internal r B d.1).mp d)
      fun U h => (test_iff (m.trans _ d.1 h)).mpr (u U h))
  rintro ⟨f,p⟩
  have c : powers W I ∈ W := m.power _ hi
  refine ⟨_,c,(power_iff m c).mpr rfl,f,?_⟩
  rintro B hb ⟨z,hz,_⟩ d u
  exact realizes_iff.mpr (p B ⟨z,hz⟩ ((internal r B hb).mpr d)
    fun U h => (test_iff (m.trans _ hb h)).mp (u U h))

theorem pattern_iff (r : Integration.Joint Ω D K W) (hi : I ∈ W) :
    PatternLaw W I ↔ ∃ A ∈ W, IsFunc I (powers W I) A ∧ Applies D W I A := by
  apply exists_congr
  intro A
  exact and_congr_right fun _ => one_sequence_iff r hi

end
end UniversalDet.Expanded.Named
