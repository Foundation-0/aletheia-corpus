import UniversalDet.IterationPatch

/-! Realization at a single row. Take the union first, then restrict
the earlier condition to a cone on which that union is valid. This
also yields compatibility when the old and new names take compatible
values in just the one prefix extension. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Order
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {n m : Label P Z Z} {g : Set P} {s p q : P}

theorem patch_below (A : T.Presentation) (hb : b < T.endPt) (n : Label P Z Z)
    (s : P) (i : Ord) (hi : i ≤ b) : T.stem i (T.patch b s n) = T.proj i s :=
  A.restrict hi hb.le (fun _ hk => ite_eq_left (hk.trans_le hi))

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

omit [Preorder P] in
theorem eval_join (g : Set P) (v : Z → Z) :
    eval (n ∪ m) g v = eval n g v ∪ eval m g v := by
  ext e
  constructor
  · rintro ⟨r,hr,y,h,k⟩
    exact h.imp (fun t => ⟨r,hr,y,t,k⟩) (fun t => ⟨r,hr,y,t,k⟩)
  · rintro (⟨r,hr,y,h,k⟩|⟨r,hr,y,h,k⟩)
    · exact ⟨r,hr,y,.inl h,k⟩
    · exact ⟨r,hr,y,.inr h,k⟩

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
end UniversalDet.Iteration.Frame
