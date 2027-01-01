import Continuum.BlockSurface
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationPatch and IterationPatchBound. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {n m : Label P Z Z} {g : Set P}

theorem patch_ground (d : ModelsZF D) (tokens : Tokens a worlds) (hb : b < T.endPt)
    (s : P) (l : SupportedLabel C b n) : C.ground (T.patch b s n) := by
  let v := ![a.E,C.code s,b.toZFSet,l.graph]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact a.entries
    · exact d.trans _ C.known (a.contains s)
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    · exact l.inside
  let k := fun i : Fin 4 => some (some (some i))
  let pred := fun z u : Z => ∃ j ∈ D, ∃ r ∈ D, z = pair j r ∧
    ((j ∈ b.toZFSet ∧ lookup D a.E (C.code s) j r u) ∨ (j = b.toZFSet ∧ pair r u ∈ l.graph))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 4))) → Z) =>
      ∃ j ∈ W, ∃ r ∈ W, u (some none) = pair j r ∧
        ((j ∈ u (k 2) ∧ lookup W (u (k 0)) (u (k 1)) j r (u none)) ∨
          (j = u (k 2) ∧ pair r (u none) ∈ u (k 3)))) := by
    unfold lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := d.product (d.product a.height C.known) a.terms
  have h : filterPairs (prod (prod T.endPt.toZFSet C.poset) a.U) pred ∈ D := by
    apply d.filter bound _ v hv φ
    intro x hx y hy z hz
    apply hφ D d.trans _ (bindVar y (bindVar x (bindVar z v)))
    rintro (_|_|_|j)
    · exact hy
    · exact hx
    · exact d.trans _ bound hz
    · exact hv j
  refine a.decode _ ⟨_,h,?_⟩
  intro j hj r x y
  have jm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
  rw [pair_filterPairs]
  constructor
  · rintro ⟨_,_,_,_,_,eq,f⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases f with ⟨lt,k⟩|⟨eq,k⟩
    · rw [patch,ite_eq_left (Ordinal.toZFSet_mem_toZFSet_iff.mp lt)]
      exact (a.matrix s _ hj r x y).mp ((lookup_iff d.trans a.entries).mp k)
    · obtain rfl := Ordinal.toZFSet_injective eq
      rw [patch,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      exact (l.exactGraph _ _ _).mp k
  · intro h
    rw [patch] at h
    have known := d.trans _ C.known (a.contains r)
    have z := pair_mem_prod.mpr ⟨jm,a.contains r⟩
    split at h
    · rename_i lt
      exact ⟨pair_mem_prod.mpr ⟨z,a.token s _ hj _ _ _ h⟩,_,d.trans _ a.height jm,_,known,rfl,
        .inl ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,
          (lookup_iff d.trans a.entries).mpr ((a.matrix s _ hj _ _ _).mpr h)⟩⟩
    · split at h
      · rename_i eq
        subst j
        exact ⟨pair_mem_prod.mpr ⟨z,tokens.bound _ hb _ _ (l.typed _ _ _ h).2⟩,
          _,d.trans _ a.height jm,_,known,rfl,.inr ⟨rfl,(l.exactGraph _ _ _).mpr h⟩⟩
      · exact False.elim h

theorem patch_native (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (s : P) (l : SupportedLabel C b n) :
    T.native (b + 1) (T.patch b s n) := by
  apply C.formation _ (patch_ground d tokens hb s l) _ _ _ (succ_le_iff.mpr hb)
  · rintro j hj u ⟨x,y⟩ h
    unfold patch at h
    split at h
    · exact A.typed le_rfl (A.readNative le_rfl s) _ hj u _ h
    · split at h
      · rename_i eq
        subst j
        exact l.typed _ _ _ h
      · exact False.elim h
  · intro h hh
    obtain ⟨i,hi,u⟩ := C.bounded h hh s
    by_cases small : b < h
    · refine ⟨max i (b+1),max_lt hi ((C.direct h hh).limit.succ_lt small),?_⟩
      intro k hk z
      by_cases lt : k < b
      · exact (lt.trans (lt_succ _)).trans_le (le_max_right _ _)
      rw [patch,ite_eq_right lt] at z
      split at z
      · rename_i e
        subst k
        exact (lt_succ _).trans_le (le_max_right _ _)
      · exact (Set.not_nonempty_empty z).elim
    · refine ⟨_,hi,?_⟩
      intro k hk z
      rw [patch,ite_eq_left (hk.trans_le (le_of_not_gt small))] at z
      exact u k hk z

end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Bundle C}
    {n m : Label P Z Z} {g : Set P} {s p q : P}

theorem patch_condition (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (hs : s ∈ g) (l : SupportedLabel C b n)
    (valid : T.ok b g (eval n g (T.value b g))) :
    ∃ r : P, T.proj b r ∈ g ∧ T.entries r b g = eval n g (T.value b g) ∧
      ∀ p, s ≤ T.proj b p → T.read p b ⊆ n → r ≤ T.proj (b+1) p := by
  have hk : b+1 ≤ T.endPt := succ_le_iff.mpr hb
  have bk : b < b+1 := lt_succ _
  have current (p : P) : T.patch b p n b = n := by
    rw [patch,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  obtain ⟨t,ht,fix,good⟩ := A.decideValid hk (patch_native A d tokens hb s l)
    _ bk g hg (by rwa [current])
  obtain ⟨u,hu,us,ut⟩ := (A.filter _ hg).meet hs ht
  let v := T.patch b u n
  have vu := patch_below A hb n u
  have nv := patch_native A d tokens hb u l
  have lv : T.legal (b+1) v := by
    intro j hj h hh stem
    have le : j ≤ b := lt_succ_iff.mp hj
    rw [vu _ le] at stem
    rcases le.eq_or_lt with rfl|lt
    · have above := proj_monotone A hb.le ut
      rw [fix] at above
      have ok := good _ hh ((A.filter _ hh).up stem above)
      rw [current] at ok
      rwa [show v _ = n from current _]
    · rw [show v j = T.read u j from ite_eq_left lt]
      exact A.readLegal u j (lt.trans hb) h hh stem
  let r := T.stem (b+1) v
  have pre (j) (le : j ≤ b) : T.proj j r = T.proj j u :=
    (A.restrictNormal (le.trans bk.le) hk nv lv).trans (vu _ le)
  have hr : T.proj b r ∈ g := by
    rw [pre _ le_rfl]
    exact (A.filter _ hg).up hu (A.proj_le hb.le u)
  refine ⟨r,hr,?_,?_⟩
  · change eval (T.read (T.stem (b+1) v) b) g _ = _
    rw [A.decode hk nv lv _ bk,T.normal_eval A hk nv bk hg (by rwa [current])]
    rw [current]
  · intro p below sub
    apply (concrete_order A hk _ _).mpr
    intro j hj h hh stem
    have le : j ≤ b := lt_succ_iff.mp hj
    change T.proj j r ∈ h at stem
    rw [pre _ le] at stem
    have hv := lv _ hj _ hh (by change T.stem j (T.patch b u n) ∈ h; rwa [vu _ le])
    rw [show r = T.stem (b+1) v from rfl,A.decode hk nv lv _ hj,T.normal_eval A hk nv hj hh hv]
    rcases le.eq_or_lt with rfl|lt
    · rw [current]
      rintro _ ⟨a,ha,y,he,e⟩
      exact ⟨a,ha,y,sub he,e⟩
    · rw [show T.patch b u n j = T.read u j from ite_eq_left lt]
      exact (concrete_order A hb.le _ _).mp (us.trans below) _ lt _ hh stem

theorem patch_extend (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (hs : s ∈ g) (sp : s ≤ T.proj b p) (l : SupportedLabel C b n)
    (sub : T.read p b ⊆ n) (valid : T.ok b g (eval n g (T.value b g))) :
    ∃ t ∈ T.quotient b g, t ≤ p ∧ T.entries t b g = eval n g (T.value b g) ∧
      ∀ q, s ≤ T.proj b q → T.read q b ⊆ n → t ≤ T.proj (b+1) q := by
  have hk : b+1 ≤ T.endPt := succ_le_iff.mpr hb
  have bk : b < b+1 := lt_succ _
  obtain ⟨r,hr,e,k⟩ := patch_condition A d tokens hb hg hs l valid
  obtain ⟨t,lt,h,_⟩ := paste A (C.spliceNative A (fun _ hi => splice_ground d a hi)) hk (k p sp sub)
  refine ⟨t,show T.proj b t ∈ g from (h b bk.le).symm ▸ hr,lt,?_,?_⟩
  · rw [← proj_entries A hk t bk,h _ le_rfl,proj_entries A hk r bk,e]
  · intro q sq lq
    apply (A.proj_le hk t).trans
    rw [h _ le_rfl]
    exact A.mono le_rfl hk (k q sq lq)


theorem row_compatible (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (hp : p ∈ T.quotient b g)
    (hq : q ∈ T.quotient b g) (incl : T.entries q b g ⊆ T.entries p b g) :
    ∃ t, t ≤ p ∧ t ≤ T.proj (b+1) q := by
  have l := (readLabel A d a hb p).join d (readLabel A d a hb q)
  have valid : T.ok b g (eval (T.read p b ∪ T.read q b) g (T.value b g)) := by
    unfold entries at incl
    rw [eval_join,Set.union_eq_self_of_subset_right incl]
    exact A.readLegal p _ hb g hg hp
  obtain ⟨s,hs,sp,sq⟩ := (A.filter _ hg).meet (show T.proj b p ∈ g from hp)
    (show T.proj b q ∈ g from hq)
  obtain ⟨t,_,tp,_,k⟩ := patch_extend A d tokens hb hg hs sp l Set.subset_union_left valid
  exact ⟨t,tp,k q sq Set.subset_union_right⟩

end

end
end CanonicalContinuum.Flat.Shift
