import Continuum.ShiftNames
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationWindow. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E H Q I f : Z}
    {C : Coding D T} {p q s : P} {b τ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P}

theorem window_args_iff {t Y z : Z} (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (ht : t ∈ (worlds.atCut b hb g hg).generic.G)
    (hi : I ∈ D) (hy : Y ∈ D) (hz : z ∈ D) :
    let v := worlds.atCut b hb g hg
    let G := v.generic.G
    Holds v.row.W window_code.choose (val G ∘ windowArgs a b I t Y z) ↔
      val G Y = residual a b G ∧ IsFunc I (val G Y) (val G z) ∧
        Descends I (val G Y) (residualStar a b G) (val G z) := by
  let v := worlds.atCut b hb g hg
  let G := v.generic.G
  have ev := w.evaluated _ hb _ hg
  have eq : val G ∘ windowArgs a b I t Y z =
      ![I,C.poset,a.relation,cone a b,G,val G Y,val G z] := by
    funext i
    fin_cases i
    · exact val_check ht _
    · exact val_check ht _
    · exact val_check ht _
    · exact val_check ht _
    · exact val_filterName (fun _ h => (prefixGeneric w hb hg).cond _ h)
    · rfl
    · rfl
  have hv : InModel v.row.W ![I,C.poset,a.relation,cone a b,G,val G Y,val G z] := by
    intro i
    fin_cases i
    · exact v.extendsGround hi
    · exact v.extendsGround C.known
    · exact v.extendsGround (a.groundOrder d).order
    · exact v.extendsGround (cone_mem d a hb)
    · exact v.generic.internal
    · exact (ev _).mpr ⟨_,hy,rfl⟩
    · exact (ev _).mpr ⟨_,hz,rfl⟩
  dsimp only
  rw [eq]
  exact (window_code.choose_spec _ v.row.model.trans _ _ hv).trans (window_iff a b)

theorem window (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (hi : I ∈ D) {z : Z} (hz : z ∈ D)
    (func : IsFunc I (residual a b (worlds.atCut b hb g hg).generic.G)
      (val (worlds.atCut b hb g hg).generic.G z))
    (desc : Descends I (residual a b (worlds.atCut b hb g hg).generic.G)
      (residualStar a b (worlds.atCut b hb g hg).generic.G)
      (val (worlds.atCut b hb g hg).generic.G z)) :
    ∃ q ∈ g, T.proj b q = q ∧ ∀ u, ∀ hu : u ∈ T.worlds, q ∈ u →
      let G := (worlds.atCut b hb u hu).generic.G
      IsFunc I (residual a b G) (val G z) ∧
        Descends I (residual a b G) (residualStar a b G) (val G z) := by
  let v := worlds.atCut b hb g hg
  obtain ⟨Y,hy,he⟩ := (w.evaluated _ hb _ hg _).mp (residual_mem d a hb v)
  obtain ⟨t,ht⟩ := (prefixGeneric w hb hg).nonempty
  have hm := (prefixBase d a hb).point ((prefixGeneric w hb hg).cond _ ht)
  have hv : InModel D (windowArgs a b I t Y z) := by
    intro i
    fin_cases i
    · exact check_mem d hm hi
    · exact check_mem d hm C.known
    · exact check_mem d hm (a.groundOrder d).order
    · exact check_mem d hm (cone_mem d a hb)
    · exact filterName_mem d (a.earlier_mem d hb)
    · exact hy
    · exact hz
  have holds := (window_args_iff d w hb hg ht hi hy hz).mpr ⟨he,by rwa [he],by rwa [he]⟩
  obtain ⟨r,hr,fix,forces⟩ := singleDecision d w hb hg _ hv holds
  obtain ⟨s,rfl⟩ := C.range _ (v.generic.sub ht)
  obtain ⟨fs,hs⟩ := (v.generic.gate _).mp ht
  obtain ⟨l,hl,lr,ls⟩ := (A.filter g hg).meet hr hs
  refine ⟨_,(A.filter g hg).up hl (A.proj_le hb.le l),proj_proj A le_rfl hb.le l,?_⟩
  intro u hu hl'
  have above : ∀ t, T.proj b t = t → l ≤ t → t ∈ u := by
    intro x fx lx
    have h := proj_monotone A hb.le lx
    rw [fx] at h
    exact (A.filter _ hu).up hl' h
  have ht' := ((worlds.atCut b hb u hu).generic.gate _).mpr ⟨fs,above _ fs ls⟩
  have statement := (prefixForces A d w hb fix _ hv).mp forces _ hu (above _ fix lr)
  obtain ⟨eq,f',d'⟩ := (window_args_iff d w hb hu ht' hi hy hz).mp statement
  rw [eq] at f' d'
  exact ⟨f',d'⟩

end

end
end CanonicalContinuum.Flat.Shift
