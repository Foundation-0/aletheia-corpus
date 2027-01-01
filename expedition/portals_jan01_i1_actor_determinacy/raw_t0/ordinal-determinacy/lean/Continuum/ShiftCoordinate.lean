import Continuum.ShiftPatch
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationRowName and IterationCoordinate. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E B R s x y z : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P}

def askGraph (tokens : Tokens a worlds) (b : Ord) (z : Z) :=
  filterPairs (prod (a.earlier b) a.U) fun s t =>
    pair b.toZFSet t ∈ tokens.table ∧ ∃ x ∈ D, ∃ y ∈ D, t = pair x y ∧
      Requests D (a.earlier b) (prefixOrd a b) z s x y

theorem askGraph_mem (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hz : z ∈ D) : askGraph tokens b z ∈ D := by
  have base := prefixBase d a hb
  let v := ![b.toZFSet,tokens.table,a.earlier b,prefixOrd a b,z]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    · exact tokens.ground
    · exact base.order.conditions
    · exact base.order.order
    · exact hz
  let k := fun j : Fin 5 => some (some (some j))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 5))) → Z) =>
      pair (u (k 0)) (u none) ∈ u (k 1) ∧ ∃ x ∈ W, ∃ y ∈ W, u none = pair x y ∧
        Requests W (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) x y) := by
    apply Expressible.conj
    · apply Expressible.link
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.ordered
    · apply requests_code
  obtain ⟨φ,hφ⟩ := e
  have bound := d.product base.order.conditions a.terms
  apply d.filter bound _ v hv φ
  intro l hl r hr t ht
  apply hφ D d.trans _ (bindVar r (bindVar l (bindVar t v)))
  rintro (_|_|_|j)
  · exact hr
  · exact hl
  · exact d.trans _ bound ht
  · exact hv j

def ask (tokens : Tokens a worlds) (b : Ord) (z : Z) : Label P Z Z :=
  {e | pair (C.code e.1) (pair e.2.1 e.2.2) ∈ askGraph tokens b z}

def askLabel (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hz : z ∈ D) : SupportedLabel C b (ask tokens b z) where
  graph := askGraph tokens b z
  inside := askGraph_mem d tokens hb hz
  exactGraph := fun _ _ _ => Iff.rfl
  typed := by
    intro s x y h
    change pair (C.code s) (pair x y) ∈ askGraph tokens b z at h
    obtain ⟨h,t,_⟩ := pair_filterPairs.mp h
    exact ⟨(a.earlier_iff hb s).mp (pair_mem_prod.mp h).1,(tokens.term _ hb _ _).mp t⟩


theorem ask_eval (d : ModelsZF D) (w : Realized E a worlds) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (hz : z ∈ D)
    (good : graphOf (val (worlds.atCut b hb g hg).generic.G z) ⊆ T.allowed b g) :
    eval (ask tokens b z) g (T.value b g) =
      graphOf (val (worlds.atCut b hb g hg).generic.G z) := by
  let v := worlds.atCut b hb g hg
  have gen := prefixGeneric w hb hg
  have test (x y : Z) (h : (x,y) ∈ T.tokens b) := requests_iff (prefixBase d a hb) gen
    (fst_in d.trans (d.trans _ a.terms (tokens.bound _ hb _ _ h)))
    (snd_in d.trans (d.trans _ a.terms (tokens.bound _ hb _ _ h))) hz
  apply Set.Subset.antisymm
  · rintro ⟨x,y⟩ ⟨s,hs,t,k,e⟩
    change T.value b g t = y at e
    obtain ⟨fix,tok⟩ := (askLabel d tokens hb hz).typed s x t k
    change pair (C.code s) (pair x t) ∈ askGraph tokens b z at k
    obtain ⟨_,_,_,_,_,_,eq,r⟩ := pair_filterPairs.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rw [← e,tokens.realizes _ hb _ hg x t tok]
    exact (test x t tok).mp ⟨_,(v.generic.gate s).mpr ⟨fix,hs⟩,r⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨t,tok,e⟩ := tokens.covers _ hb _ hg x y (good h)
    have term := tokens.bound _ hb _ _ tok
    have hm := d.trans _ a.terms term
    have e' := (tokens.realizes _ hb _ hg x t tok).symm.trans e
    change pair x y ∈ val v.generic.G z at h
    rw [← e'] at h
    obtain ⟨u,hu,k⟩ := (test x t tok).mpr h
    obtain ⟨s,rfl⟩ := C.range _ (v.generic.sub hu)
    refine ⟨s,((v.generic.gate _).mp hu).2,t,?_,e⟩
    change pair (C.code s) (pair x t) ∈ askGraph tokens b z
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨gen.cond _ hu,term⟩,
      (tokens.term _ hb _ _).mpr tok,_,fst_in d.trans hm,_,snd_in d.trans hm,rfl,k⟩

end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E W H K i S F J B : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P}

theorem coordinate_iff (A : T.Presentation) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (p : P) (x y : Z) :
    let v := worlds.atCut b hb g hg
    coordinate v.row.W a.E v.generic.G b.toZFSet (coordinatesVal a v.row.W v.generic.G)
      (C.code p) x y ↔ (x,y) ∈ T.entries p b g := by
  let v := worlds.atCut b hb g hg
  have m := v.row.model
  have ef := v.extendsGround a.entries
  constructor
  · rintro ⟨z,hz,t,_,⟨_,_,rfl,h⟩,k⟩
    obtain ⟨s,rfl⟩ := C.range _ (v.generic.sub hz)
    have u := (a.matrix p b hb s x t).mp ((lookup_iff m.trans ef).mp h)
    have tok := (A.typed le_rfl (A.readNative le_rfl p) b hb s (x,t) u).2
    exact ⟨s,((v.generic.gate s).mp hz).2,t,u,
      (tokens.realizes _ hb _ hg x t tok).trans (pair_graphOn.mp k).2.symm⟩
  · rintro ⟨s,hs,t,h,e⟩
    obtain ⟨fix,tok⟩ := A.typed le_rfl (A.readNative le_rfl p) b hb s (x,t) h
    have ht := tokens.bound b hb _ _ tok
    have term := m.trans _ (v.extendsGround a.terms) ht
    have htm := snd_in m.trans term
    have lt : t.rank < a.U.rank := by
      have k := rank_lt_of_mem (show t ∈ ({x,t} : Z) from mem_pair.mpr (.inr rfl))
      exact (k.trans (rank_lt_of_mem (show ({x,t} : Z) ∈ pair x t by simp [pair]))).trans
        (rank_lt_of_mem ht)
    exact ⟨_,(v.generic.gate s).mpr ⟨fix,hs⟩,_,htm,⟨_,term,rfl,
      (lookup_iff m.trans ef).mpr ((a.matrix p _ hb s x t).mpr h)⟩,
      pair_graphOn.mpr ⟨rankIn_iff.mpr ⟨htm,lt⟩,e.symm.trans (tokens.realizes _ hb _ hg x t tok)⟩⟩


end

end
end CanonicalContinuum.Flat.Shift
