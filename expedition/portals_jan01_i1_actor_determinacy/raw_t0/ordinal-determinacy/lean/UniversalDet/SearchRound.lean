import UniversalDet.SearchEnum

/-! Membership-language semantics of each finite test in the search tree. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M Ω X D : Z} {c : Parameters}
local notation "P₂" => ZFSet.pair

def Row3 (M r t p A : Z) :=
  ∃ a ∈ M, a = P₂ r t ∧ P₂ a p ∈ A

def Row5 (M r t p n x A : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ d ∈ M, a = P₂ r t ∧ b = P₂ a p ∧ d = P₂ b n ∧ P₂ d x ∈ A

theorem row3_iff (m : ModelsZF M) {r t : Z} (hr : r ∈ M) (ht : t ∈ M) (p A : Z) :
    Row3 M r t p A ↔ P₂ (P₂ r t) p ∈ A :=
  ⟨fun ⟨_,_,ha,h⟩ => ha ▸ h,fun h => ⟨_,m.ordered hr ht,rfl,h⟩⟩

theorem row5_iff (m : ModelsZF M) {r t p n : Z}
    (hr : r ∈ M) (ht : t ∈ M) (hp : p ∈ M) (hn : n ∈ M) (x A : Z) :
    Row5 M r t p n x A ↔ P₂ (P₂ (P₂ (P₂ r t) p) n) x ∈ A := by
  have a := m.ordered hr ht
  have b := m.ordered a hp
  exact ⟨fun ⟨_,_,_,_,_,_,e,f,g,h⟩ => e ▸ f ▸ g ▸ h,fun h =>
    ⟨_,a,_,b,_,m.ordered b hn,rfl,rfl,rfl,h⟩⟩

def Earlier (M D Ω R T P A u n r t p : Z) :=
  ∀ i ∈ n, ∃ q ∈ D, TripleAt Ω R T P u i r t q ∧ Row3 M r p q A

theorem earlier_iff (m : ModelsZF M) (hd : D ∈ M) (f : Decoder Ω D)
    (l : Stems X Ω) {n : ℕ} (hn : n ≤ l.length) (A : Z) (r t p : El D) :
    Earlier M D Ω (RCode f) (TCode f) (PCode f) A (posZ (l.map Prod.snd)) (natZ n)
      r.val t.val p.val ↔
    ∀ b ∈ (l.take n).map (Prod.map id f), r = b.2.1 ∧ t = b.2.2.1 ∧
      P₂ (P₂ r.val p.val) b.2.2.2.val ∈ A := by
  have test := row3_iff m (m.trans _ hd r.property) (m.trans _ hd p.property)
  constructor
  · intro h b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    have hi' : i < n := by simpa [min_eq_left hn] using hi
    obtain ⟨q,_,tr,below⟩ := h (natZ i) (natZ_lt.mpr hi')
    obtain ⟨er,et,rfl⟩ := (tripleAt_iff f l (hi'.trans_le hn) _ _ _).mp tr
    rw [List.getElem_map,List.getElem_take]
    exact ⟨Subtype.ext er.symm,Subtype.ext et.symm,(test _ _).mp below⟩
  · intro h i hi
    obtain ⟨k,hk,rfl⟩ := natZ_cases hi
    have mem := List.getElem_mem (l := (l.take n).map (Prod.map id f)) (n := k)
      (by simpa [min_eq_left hn] using hk)
    have b := h _ mem
    rw [List.getElem_map,List.getElem_take] at b
    refine ⟨_,(f l[k].2).2.2.property,(tripleAt_iff f l (hk.trans_le hn) _ _ _).mpr ?_,
      (test _ _).mpr b.2.2⟩
    exact ⟨congrArg Subtype.val b.1.symm,congrArg Subtype.val b.2.1.symm,rfl⟩

def Scheduled (M X D Ω E F H ω s u n r p : Z) :=
  ∀ i ∈ ω, (i ∈ n ∨ i = n) → ∀ k ∈ ω, (k ∈ n ∨ k = n) →
    ∃ L ∈ M, ∃ d ∈ D, Lookup M X Ω E s u i L ∧ P₂ k d ∈ L ∧
      (P₂ r d ∈ F → P₂ d p ∈ H)

private theorem index_le (i n : ℕ) :
    (natZ i ∈ natZ n ∨ natZ i = natZ n) ↔ i ≤ n := by
  rw [natZ_lt,natZ_inj]
  omega

theorem scheduled_iff (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M)
    (e : Enums X Ω D) (he : enumGraph e ∈ M)
    (l : Stems X Ω) {n : ℕ} (hn : n ≤ l.length) (F H r p : Z) :
    Scheduled M X D Ω (enumGraph e) F H omegaZ (posZ (l.map Prod.fst))
      (posZ (l.map Prod.snd)) (natZ n) r p ↔
    ∀ i ≤ n, ∀ k ≤ n, P₂ r (e (l.take i) k).val ∈ F → P₂ (e (l.take i) k).val p ∈ H := by
  constructor
  · intro h i hi k hk
    obtain ⟨L,_,d,_,hl,hd,hit⟩ := h _ (natZ_in_omega i) ((index_le _ _).mpr hi)
      _ (natZ_in_omega k) ((index_le _ _).mpr hk)
    rw [← (lookup_iff m hx ho e l (hi.trans hn) _).mp hl] at hd
    obtain rfl := (at_nat _ _).mp hd
    exact hit
  · intro h i hi i' k hk k'
    obtain ⟨a,rfl⟩ := omegaZ_cases hi
    obtain ⟨b,rfl⟩ := omegaZ_cases hk
    have ha := (index_le _ _).mp i'
    exact ⟨_,enum_old m he (l.take a),_,(e (l.take a) b).property,
      (lookup_iff m hx ho e l (ha.trans hn) _).mpr rfl,(at_nat _ _).mpr rfl,
      h a ha b ((index_le _ _).mp k')⟩

def Round (M X D Ω R T P E V C A F H B Y ω s u n : Z) :=
  ∃ x ∈ X, ∃ r ∈ D, ∃ t ∈ D, ∃ p ∈ D,
    P₂ n x ∈ s ∧ TripleAt Ω R T P u n r t p ∧ P₂ r t ∈ V ∧ P₂ r p ∈ C ∧
    Earlier M D Ω R T P A u n r t p ∧ Scheduled M X D Ω E F H ω s u n r p ∧
    Row3 M r t p B ∧ Row5 M r t p n x Y

theorem round_iff (w : Ground M c) (f : Decoder Ω (c 0)) (ho : Ω ∈ M)
    (e : Enums (c 1) Ω (c 0)) (he : enumGraph e ∈ M)
    (l : Stems (c 1) Ω) {n : ℕ} (hn : n < l.length) (s : Bool) :
    Round M (c 1) (c 0) Ω (RCode f) (TCode f) (PCode f) (enumGraph e) (c 2) (c 3) (c 4)
      (c 5) (c 6) (c (signIndex s)) (c 9) omegaZ (posZ (l.map Prod.fst))
      (posZ (l.map Prod.snd)) (natZ n) ↔
    Check (tbl w) (unname f e) s ((l.take n).map (Prod.map id f)) (l[n].1,f l[n].2) := by
  let r := (f l[n].2).1
  let t := (f l[n].2).2.1
  let p := (f l[n].2).2.2
  let a := (l.take n).map (Prod.map id f)
  have len : a.length = n := by simp [a,min_eq_left hn.le]
  have hr := w.model.trans _ (w.inside 0) r.property
  have ht := w.model.trans _ (w.inside 0) t.property
  have hp := w.model.trans _ (w.inside 0) p.property
  have cut (i : ℕ) (hi : i ≤ n) : unname f e (a.take i) = e (l.take i) := by
    simp only [a,← List.map_take,List.take_take,min_eq_left hi,unname_map]
  have prev := earlier_iff w.model (w.inside 0) f l hn.le (c 4) r t p
  have meet := scheduled_iff w.model (w.inside 1) ho e he l hn.le (c 5) (c 6) r.val p.val
  have v := row3_iff w.model hr ht p.val (c (signIndex s))
  have y := row5_iff w.model hr ht hp (natZ_mem w.model n) l[n].1.val (c 9)
  constructor
  · rintro ⟨x,_,r',_,t',_,p',_,hx,hb,valid,cond,fol,op,ver,read⟩
    obtain rfl := (leftAt_iff l hn _).mp hx
    obtain ⟨rfl,rfl,rfl⟩ := (tripleAt_iff f l hn _ _ _).mp hb
    refine ⟨valid,cond,prev.mp fol,?_,v.mp ver,?_⟩
    · intro i hi k hk
      have hi' := hi.trans_eq len
      rw [cut i hi']
      exact meet.mp op i hi' k (hk.trans_eq len)
    · rw [len]
      exact y.mp read
  · intro h
    refine ⟨_,l[n].1.property,_,r.property,_,t.property,_,p.property,(leftAt_iff l hn _).mpr rfl,
      (tripleAt_iff f l hn _ _ _).mpr ⟨rfl,rfl,rfl⟩,h.valid,h.cond,prev.mpr h.follows,
      meet.mpr ?_,v.mpr h.verdict,y.mpr ?_⟩
    · intro i hi k hk
      have b := h.meets i (hi.trans_eq len.symm) k (hk.trans_eq len.symm)
      rw [cut i hi] at b
      exact b
    · have b := h.reads
      rw [len] at b
      exact b

end
end UniversalDet.Search.Code
