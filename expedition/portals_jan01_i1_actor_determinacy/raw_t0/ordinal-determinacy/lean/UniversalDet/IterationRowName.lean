import UniversalDet.IterationPatchBound

/-! Every actual graph in the intermediate extension can be requested
by a raw label, restricted to the available tokens. The deciding
condition carries its own check anchor by an explicit order bound. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E B R s x y z : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

def Requests (D B R z s x y : Z) :=
  ∃ t ∈ B, relates R s t ∧ ∃ u ∈ D, Trace Collects D t x u ∧
    forces D B R s (.link 0 1 2) ![u,y,z]

theorem requests_code {α : Type} (b r z s x y : α) :
    Expressible (fun W v => Requests W (v b) (v r) (v z) (v s) (v x) (v y)) := by
  unfold Requests relates
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.link
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  let k := fun j : α => some (some j)
  have h := forces_code (.link 0 1 2) (k b) (k r) (k s) ![none,k y,k z]
  have eq (v : Option (Option α) → Z) : v ∘ ![none,k y,k z] = ![v none,v (k y),v (k z)] := by
    funext j
    fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem requests_iff {H : Z} (base : Base D B R) (gen : Generic D B R H)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    (∃ s ∈ H, Requests D B R z s x y) ↔ pair x (val H y) ∈ val H z := by
  have test (t : Z) (ht : t ∈ H) :
      (∃ s ∈ H, forces D B R s (.link 0 1 2) ![check t x,y,z]) ↔
        pair x (val H y) ∈ val H z := by
    have hv : InModel D ![check t x,y,z] := by
      intro j
      fin_cases j
      · exact check_mem base.model (base.point (gen.cond _ ht)) hx
      · exact hy
      · exact hz
    have h : val H ∘ ![check t x,y,z] = ![x,val H y,val H z] := by
      funext j
      fin_cases j
      · exact val_check ht _
      all_goals rfl
    rw [← base.truth gen _ _ hv,h]
    exact Form.sat_link (base.transitive H) _ _ 0 1 2
      ((eval_extension D H _).mpr ⟨_,hz,rfl⟩)
  constructor
  · rintro ⟨s,hs,t,ht,k,u,hu,he,h⟩
    rw [(check_iff base.model (base.point ht) hx hu).mp he] at h
    exact (test _ (gen.upward _ hs _ ht k)).mp ⟨s,hs,h⟩
  · intro h
    obtain ⟨t,ht⟩ := gen.nonempty
    obtain ⟨r,hr,f⟩ := (test _ ht).mpr h
    obtain ⟨u,hu,l,k⟩ := gen.directed _ ht _ hr
    have tm := base.point (gen.cond _ ht)
    have hm := check_mem base.model tm hx
    exact ⟨u,hu,t,gen.cond _ ht,l,_,hm,(check_iff base.model tm hx hm).mpr rfl,base.monotone k f⟩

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

def graphOf (Y : Z) : Graph Z Z := {e | pair e.1 e.2 ∈ Y}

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
end UniversalDet.Iteration.Frame
