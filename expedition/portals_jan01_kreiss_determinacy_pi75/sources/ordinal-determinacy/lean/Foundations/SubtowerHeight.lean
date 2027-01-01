import Foundations.SubtowerRows

/-! The height becomes the first uncountable ordinal. Countability
below it comes from the seeds. No countable cofinal sequence is
added, by localization to small forcing. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
open Limit.Packing

theorem count_below (w : Founded M κ g) (hx : X ∈ rankIn M κ) :
    Lists (extension M g) omegaZ X := by
  let V := extension M g
  let S := imageSupport w.map X
  have b := w.forcing
  have v := b.zf w.gen
  have m := w.model
  have x := low hx
  have a := (Persist.club_image m.1 w.image w.model_target.1 x (full_club m x)).domain (w.domain hx)
  have l : Lists V omegaZ S := by
    obtain ⟨f,hf,u,d⟩ := lists_of_count w.model_target.1 a
    exact ⟨_,w.internal hf,u,d⟩
  have s := w.internal (w.seed_mem hx)
  obtain ⟨n,hn,e⟩ := map_name m w.card x
  have r : graphOn X w.map ∈ V := (eval_extension _ _ _).mpr ⟨_,hn,e g w⟩
  let F := filterPairs (prod S X) fun y z => pair z y ∈ graphOn X w.map
  have z := b.ground w.gen x
  have h : F ∈ V := by
    apply table_mem v (v.product s z) ![graphOn X w.map] (by intro i; fin_cases i; exact r) _
      (fun _ u => pair (u none) (u (some none)) ∈ u (some (some (some 0))))
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  apply l.chain _ v v.omega_mem s z
  refine ⟨_,h,?_,?_⟩
  · intro i y z p q
    obtain ⟨a,t⟩ := pair_graphOn.mp (pair_filterPairs.mp p).2
    obtain ⟨k,u⟩ := pair_graphOn.mp (pair_filterPairs.mp q).2
    exact w.image.inj (m.1.trans _ x a) (m.1.trans _ x k) (t.symm.trans u)
  intro y hy
  have a : w.map y ∈ S := mem_range.mpr ⟨⟨_,hy⟩,rfl⟩
  exact ⟨_,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,hy⟩,pair_graphOn.mpr ⟨hy,rfl⟩⟩⟩

theorem bounded (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (gen : Generic M (space M κ) (Tower.order M κ) g)
    (f : Play (Letter κ.toZFSet)) (h : playZ f ∈ extension M g) :
    ∃ α < κ, ∀ i, (f i).val ∈ α.toZFSet := by
  obtain ⟨Q,q,S,s,b,r,v⟩ := localized m cnt unb sk gen sk.2.1.1 f h
  have sc := supercompact_preserved b r unb sk (max_lt (rankIn_iff.mp q).2 (rankIn_iff.mp s).2)
  obtain ⟨α,l,k⟩ := Magidor.regular (b.zf r) sc _ sc.1 _ v (play_isFunc f)
  refine ⟨_,(sk.2.1.limit m.1 sk.1.le).succ_lt l,?_⟩
  intro i
  have e := k _ (natZ_in_omega i) _ ((at_nat f i).mpr rfl)
  have z := (rank_mono e).trans_eq (Ordinal.rank_toZFSet α)
  have y := Ordinal.toZFSet_mem_toZFSet_iff.mpr (z.trans_lt (lt_succ _))
  rwa [((isOrdinal_toZFSet _).mem (f i).property).toZFSet_rank_eq] at y

theorem first_uncountable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (gen : Generic M (space M κ) (Tower.order M κ) g) (α : Ord) :
    α.toZFSet ∈ CountableIn (extension M g) α.toZFSet ↔ α < κ := by
  let w : Founded M κ g := ⟨⟨m,sk,gen⟩,precipitous m cnt unb sk _ gen⟩
  have b := w.forcing
  have d := b.zf gen
  constructor
  · intro h
    by_contra! l
    have k := (lists_of_count d h).adjust (fun _ z => z : omegaZ ⊆ omegaZ)
      (Limit.Packing.sub l)
    have p := count_of_lists d (b.ground gen sk.2.1.1) (fun _ y => y : κ.toZFSet ⊆ κ.toZFSet) k
    obtain ⟨F,hf,u,v⟩ := (mem_sep.mp p).2.resolve_left
      (fun t => t ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr sk.1,rfl⟩)
    obtain ⟨f,rfl⟩ := isFunc_iff_play.mp u
    obtain ⟨β,r,e⟩ := bounded m cnt unb sk gen f hf
    obtain ⟨i,hi,o⟩ := v _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr r)
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact mem_irrefl _ ((at_nat f n).mp o ▸ e n)
  intro h
  have a := m.1.trans _ sk.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  exact count_of_lists d (b.ground gen a) (fun _ y => y) (count_below w (Magidor.ranked a h))

end
end UniversalDet.Foundations.Subtower
