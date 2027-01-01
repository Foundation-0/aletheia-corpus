import UniversalDet.IterationRowName
import UniversalDet.Column

/-! The graph of a coordinate evaluation in the prefix extension.
All valuations needed for a coordinate come from a single internal
rank containing the ground tokens. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E W H K i S F J B : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

def coordinate (W F H i K p x y : Z) :=
  ∃ s ∈ H, ∃ t ∈ W, termEntry W F p i x t s ∧ pair t y ∈ K

def coordTable (W J B F H i K : Z) :=
  filterPairs (prod J B) fun p r =>
    ∀ x ∈ W, ∀ y ∈ W, pair x y ∈ r ↔ coordinate W F H i K p x y

theorem coordTable_mem (m : ModelsZF W) (hj : J ∈ W) (hb : B ∈ W)
    (hf : F ∈ W) (hh : H ∈ W) (hi : i ∈ W) (hk : K ∈ W) :
    coordTable W J B F H i K ∈ W := by
  let v := ![F,H,i,K]
  have hv : InModel W v := by intro j; fin_cases j; exact hf; exact hh; exact hi; exact hk
  let k := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun M (u : Option (Option (Option (Fin 4))) → Z) =>
      ∀ x ∈ M, ∀ y ∈ M, pair x y ∈ u none ↔
        coordinate M (u (k 0)) (u (k 1)) (u (k 2)) (u (k 3)) (u (some none)) x y) := by
    unfold coordinate termEntry lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := m.product hj hb
  apply m.filter bound _ v hv φ
  intro x hx y hy z hz
  apply hφ W m.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hx
  · exact m.trans _ bound hz
  · exact hv j

theorem coordinate_mem (m : ModelsZF W) (hs : S ∈ W) (hf : F ∈ W)
    (hh : H ∈ W) (hi : i ∈ W) (hk : K ∈ W) {p : Z} (hp : p ∈ W) :
    filterPairs S (coordinate W F H i K p) ∈ W := by
  let v := ![F,H,i,K,p]
  have hv : InModel W v := by
    intro j; fin_cases j; exact hf; exact hh; exact hi; exact hk; exact hp
  let k := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun M (u : Option (Option (Option (Fin 5))) → Z) =>
      coordinate M (u (k 0)) (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (some none)) (u none)) := by
    unfold coordinate termEntry lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  apply m.filter hs _ v hv φ
  intro x hx y hy z hz
  apply hφ W m.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hx
  · exact m.trans _ hs hz
  · exact hv j

def coordinatesVal (a : Alphabet C) (W H : Z) :=
  graphOn (rankIn W a.U.rank) (val H)

theorem coordinatesVal_mem (a : Alphabet C) (v : PrefixWorld C b g) :
    coordinatesVal a v.row.W v.generic.G ∈ v.row.W := by
  have m := v.row.model
  have hr := m.rank_mem (m.rankOrdinal (v.extendsGround a.terms))
  have tr := rankIn_trans m.trans a.U.rank
  apply valuation_graph m tr tr hr hr v.generic.internal
  intro t ht
  obtain ⟨h,lt⟩ := rankIn_iff.mp ht
  exact rankIn_iff.mpr ⟨val_mem m v.generic.internal h,(val_rank _ _).trans_lt lt⟩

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

def ValuesAt (M : Z) (γ δ : Ord) : Graph Z Z :=
  {e | ∃ i ∈ γ.toZFSet, ∃ j ∈ δ.toZFSet, e.1 = pair i j ∧ e.2 ∈ M ∧
    Columns.Admissible omegaZ j e.2.rank.toZFSet}

theorem value_bounded {γ : Ord} {x y : Z} (h : (x,y) ∈ ValuesAt W γ δ) :
    pair x y ∈ Columns.space W γ δ := by
  obtain ⟨i,hi,j,hj,e,hy,k⟩ := h
  change x = pair i j at e
  subst x
  refine pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi,hj⟩,rankIn_iff.mpr ⟨hy,?_⟩⟩
  apply Ordinal.toZFSet_mem_toZFSet_iff.mp
  rcases k with t|⟨_,eq⟩
  · exact (isOrdinal_toZFSet δ).mem_trans t hj
  · exact eq.symm ▸ hj

end
end UniversalDet.Iteration.Frame
