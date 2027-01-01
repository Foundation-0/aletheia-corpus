import Foundations.TowerRepeat

/-! A ground-model walk through the countable list, preserving a
prescribed trace. Its union captures every request simultaneously. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

theorem EndExtends.keep (e : EndExtends (rankIn M κ) a b) (k : Supports (rankIn M κ) a)
    (m : ModelsZF M) (sk : SupercompactIn M κ) (hp : p ∈ space M κ) (r : Captures M a p) :
    Captures M b p := by
  obtain ⟨X,hx,A,rfl,h⟩ := unpack m hp
  obtain ⟨u,v⟩ := (captures_iff m hp).mp r
  exact (captures_iff m hp).mpr ⟨e.1 _ u,by
    rwa [e.agree (k _ u _ hx _ (h.small (Magidor.cut m sk) hx) rfl) hx]⟩

def endSteps (K E : Z) := filterPairs (prod E E) fun b a => EndExtends K a b

theorem step_base (m : ModelsZF M) (hk : K ∈ M) (he : E ∈ M) : Base M E (endSteps K E) := by
  refine ⟨m,he,?_,by unfold endSteps filterPairs; exact sep_subset,?_,?_⟩
  · apply table_mem m (m.product he he) ![K] (by intro i; fin_cases i; exact hk) _
      (fun _ v => EndExtends (v (some (some (some 0)))) (v none) (v (some none)))
    · unfold EndExtends
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  · intro p hp
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,hp⟩,fun _ r => r,fun _ _ _ _ r _ => r⟩
  intro p q r l t
  obtain ⟨w,h⟩ := pair_filterPairs.mp l
  obtain ⟨v,k⟩ := pair_filterPairs.mp t
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(pair_mem_prod.mp w).1,(pair_mem_prod.mp v).2⟩,
    k.trans h⟩

theorem EndExtends.limit {w : ℕ → Z} (e : ∀ i, EndExtends K (w i) (w (i+1))) (i : ℕ) :
    EndExtends K (w i) (⋃₀ ZFSet.range w) := by
  refine ⟨fun _ t => chain_iff.mpr ⟨_,t⟩,?_⟩
  intro X hx k x l h
  obtain ⟨j,r⟩ := chain_iff.mp l
  rcases le_total j i with z|z
  · exact chain_mono (fun n _ => (e n).1 _) z r
  have t : EndExtends K (w i) (w j) := by
    clear r
    induction z with
    | refl => exact ⟨fun _ r => r,fun _ _ _ _ r _ => r⟩
    | step _ ih => exact ih.trans (e _)
  exact t.2 _ hx k _ r h

theorem walk (m : ModelsZFC M) (hk : K ∈ M) (he : E ∈ M) (hl : L ∈ CountableIn M I)
    (ne : E.Nonempty) (nl : L.Nonempty)
    (add : ∀ a ∈ E, ∀ D ∈ L, Good M K D E a) :
    ∃ w : ℕ → Z, seqZ w ∈ M ∧ (∀ n, w n ∈ E) ∧ (∀ i, EndExtends K (w i) (w (i+1))) ∧
      ∀ D ∈ L, ∃ i, ∃ p ∈ D, Captures M (w i) p := by
  let O := filterPairs (prod E L) fun b D => ∃ p ∈ D, Captures M b p
  have ho : O ∈ M := by
    apply table_mem m.1 (m.1.product he (countable_parts hl).1) ![] (fun i => i.elim0) _
      (fun W v => ∃ p ∈ v none, Captures W (v (some none)) p)
    · unfold Captures Restricts
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,k,u⟩ := cover_countable (step_base m.1 hk he) (dc_zfc m) ho hl nl ne (by
    intro a ha D hd
    obtain ⟨b,h,e,r⟩ := add _ ha _ hd
    exact ⟨_,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,ha⟩,e⟩,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hd⟩,r⟩⟩)
  refine ⟨fun n => (f n).val,hf,fun n => (f n).property,fun n => (pair_filterPairs.mp (k n)).2,?_⟩
  intro D hd
  obtain ⟨i,h⟩ := u _ hd
  exact ⟨_,(pair_filterPairs.mp h).2⟩


theorem walk_capture (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (unb : UnboundedSupercompacts M) (hl : L ∈ CountableIn M I) (nl : L.Nonempty)
    (d : ∀ D ∈ L, D ⊆ space M κ ∧ DenseSet M κ D)
    (hp : p ∈ space M κ) (t : ClosedUnbounded M (rankIn M κ) T) :
    ∃ a ∈ T, Captures M a p ∧ ∀ D ∈ L, ∃ q ∈ D, Captures M a q := by
  let K := rankIn M κ
  have hk := m.1.rank_mem sk.2.1.1
  obtain ⟨W,s,_⟩ := stage_exists m unb hk (Magidor.cut m.1 sk) hk
  obtain ⟨C,c,u⟩ := repeat_capture s sk unb hl d
    ((s.maintain s.cut t).and s (s.includes (s.sub (mem_sep.mp hp).1)))
  let E := C.sep fun a => Captures M a p
  have he : E ∈ M := by
    have k : Expressible (fun V (v : Option (Fin 1) → Z) => Captures V (v none) (v (some 0))) := by
      unfold Captures Restricts
      firstOrder
    exact k.sep m.1 c.member ![p] (by intro i; fin_cases i; exact low (mem_sep.mp hp).1)
  have ne : E.Nonempty := by
    obtain ⟨X,hx,A,rfl,h⟩ := unpack m.1 hp
    obtain ⟨a,ha,v⟩ := (h.lift m (low hx) s.member (fun _ l => s.sub (inside m.1 sk hx l))).meets _ c
    exact ⟨_,mem_sep.mpr ⟨ha,(captures_iff m.1 hp).mpr
      ⟨(u _ ha).1.2,(pull_iff (c.domain ha)).mp v⟩⟩⟩
  obtain ⟨w,hw,l,e,r⟩ := walk m hk he hl ne nl (by
    intro a ha D hd
    obtain ⟨v,z⟩ := mem_sep.mp ha
    obtain ⟨b,hb,j,k⟩ := (u _ v).2.2 _ hd
    exact ⟨_,mem_sep.mpr ⟨hb,j.keep (u _ v).2.1 m.1 sk hp z⟩,j,k⟩)
  let b := ⋃₀ ZFSet.range w
  have hb : b ∈ C := c.closed _ hw (fun i => (mem_sep.mp (l i)).1) (fun i _ => (e i).1 _)
  have keep (i : ℕ) (q) (hq : q ∈ space M κ) (z : Captures M (w i) q) :
      Captures M (b ∩ K) q :=
    (captures_transfer m.1 sk hq (trace_trace (X := K) (Y := K) (fun _ v => v))).mpr
      ((EndExtends.limit e i).keep (u _ (mem_sep.mp (l i)).1).2.1 m.1 sk hq z)
  refine ⟨_,(u _ hb).1.1,keep 0 _ hp (mem_sep.mp (l 0)).2,?_⟩
  intro D hd
  obtain ⟨i,q,hq,v⟩ := r _ hd
  exact ⟨_,hq,keep i _ ((d _ hd).1 hq) v⟩

end
end UniversalDet.Foundations.Tower
