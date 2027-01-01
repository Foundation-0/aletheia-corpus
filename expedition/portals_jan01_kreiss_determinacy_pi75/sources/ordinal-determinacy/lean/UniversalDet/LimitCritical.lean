import UniversalDet.LimitFrame

/-!
# Critical points and cofinal supplies of padded sources

The elementary maps are between actual transitive ranks. Their critical
points must be nonzero limits strictly above ω. For any requested bound
we use an even higher limit as source, so every finite tag is present.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order
variable {M N : Z} {κ η ζ Θ : Ord} {S : Z → Prop} {q : Z → Z}
    {Ω : Cardinal.{0}} {D : Ord → Z}

theorem critical (e : Elementary S M N q) (m : M.IsTransitive) (n : N.IsTransitive)
    (h : κ.toZFSet ∈ M) (lt : κ < η) (jump : MovesPast q κ η) :
    IsSuccLimit κ ∧ Ordinal.omega0 < κ := by
  have ord := Iteration.maps_ordinal e m n h (isOrdinal_toZFSet _)
  have move := ord.isTransitive _ jump.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have p : Expressible (fun _ (v : Fin 1 → Z) => ∃ y ∈ v 0, y = y) := by firstOrder
  have pos : ∃ y ∈ κ.toZFSet, y = y :=
    (p.transfer e m n (fun _ => _) (fun _ => h)).mpr ⟨_,move,rfl⟩
  obtain ⟨x,hx,_⟩ := pos
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have lim : IsSuccLimit κ := by
    rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨(bot_le.trans_lt hi).ne',?_⟩
    intro a ha
    have above : a.toZFSet ∈ M := m _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    let v := ![a.toZFSet,κ.toZFSet]
    have hv : InModel M v := by
      intro k
      fin_cases k
      · exact above
      · exact h
    have t : Expressible (fun _ (w : Fin 2 → Z) => ∃ y ∈ w 1, w 0 ∈ y) := by firstOrder
    have hi' : q a.toZFSet ∈ κ.toZFSet := by
      rw [jump.1 _ ha]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    have ex : ∃ y ∈ κ.toZFSet, a.toZFSet ∈ y :=
      (t.transfer e m n v hv).mpr ⟨_,move,hi'⟩
    obtain ⟨y,hy,hay⟩ := ex
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact ⟨j,Ordinal.toZFSet_mem_toZFSet_iff.mp hay,hj⟩
  refine ⟨lim,(Ordinal.omega0_le_of_isSuccLimit lim).lt_of_ne ?_⟩
  intro he
  subst κ
  have t : Expressible (fun _ (w : Fin 1 → Z) => ∃ y ∈ w 0, NoLast y) := by
    unfold NoLast
    firstOrder
  have ex : ∃ y ∈ Ordinal.omega0.toZFSet, NoLast y :=
    (t.transfer e m n (fun _ => _) (fun _ => h)).mpr ⟨_,move,(noLast_iff _).mpr lim⟩
  obtain ⟨y,hy,hy'⟩ := ex
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  exact hj.not_ge (Ordinal.omega0_le_of_isSuccLimit ((noLast_iff j).mp hy'))

theorem limit_above (hΩ : Ω.IsInaccessible) (h : η < Ω.ord) :
    ∃ ρ < Ω.ord, η < ρ ∧ IsSuccLimit ρ := by
  have lim := Cardinal.isSuccLimit_ord hΩ.aleph0_lt.le
  let f (n : ℕ) := η + n
  have hf (n : ℕ) : f n < Ω.ord := by
    induction n with
    | zero => simpa only [f,Nat.cast_zero,add_zero] using h
    | succ n ih =>
      rw [show f (n+1) = f n + 1 by simp [f,add_assoc]]
      exact lim.succ_lt ih
  let ξ := ⨆ n, f n + 1
  have hi (n : ℕ) : f n < ξ := Ordinal.lt_iSup_add_one f n
  have hi' : η < ξ := by simpa only [f,Nat.cast_zero,add_zero] using hi 0
  refine ⟨ξ,countable_sup_small hΩ hf,hi',?_⟩
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(bot_le.trans_lt hi').ne',?_⟩
  intro i h'
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_add_one_iff.mp h'
  refine ⟨_,?_,hi (n+1)⟩
  rw [show f (n+1) = f n + 1 by simp [f,add_assoc]]
  exact hn.trans_lt (lt_succ _)

theorem full_cut (h : η < Θ) : rankIn (vonNeumann Θ) η = vonNeumann η := by
  ext x
  rw [rankIn_iff,mem_vonNeumann,mem_vonNeumann]
  exact and_iff_right_of_imp (fun h' => h'.trans h)

def Supply (Ω : Cardinal.{0}) (D : Ord → Z) (P : Z → Prop) (κ : Ord) : Prop :=
  κ < Ω.ord ∧ IsSuccLimit κ ∧ Ordinal.omega0 < κ ∧
  ∀ b < Ω.ord, ∃ η > b, η < Ω.ord ∧ ∃ ζ < Ω.ord, ∃ q : Z → Z,
    Tagged (vonNeumann Ω.ord) D P κ η ζ q ∧ graphOn (rankIn (vonNeumann Ω.ord) η) q ∈ vonNeumann Ω.ord

theorem supply (v : Vopenka Ω) (D : Ord → Z) (P : Z → Prop) :
    ∃ κ, Supply Ω D P κ := by
  obtain ⟨κ,hκ,_,elem⟩ := v.2 (tagSet D P)
  obtain ⟨η,hη,lt,_⟩ := limit_above v.1 hκ
  obtain ⟨ζ,_,q,e,jump⟩ := elem η lt hη
  obtain ⟨lim,big⟩ := critical e (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (mem_vonNeumann.mpr ((Ordinal.rank_toZFSet κ).trans_lt lt)) lt jump
  refine ⟨κ,hκ,lim,big,?_⟩
  intro b hb
  obtain ⟨r,hr,above,limr⟩ := limit_above v.1 (max_lt hκ hb)
  obtain ⟨hk,hi⟩ := max_lt_iff.mp above
  obtain ⟨s,hs,j,e',jump'⟩ := elem r hk hr
  have tag : Tagged (vonNeumann Ω.ord) D P κ r s j :=
    ⟨base_zf v.1,fun _ h => base_ord _ (h.trans hr),limr,big,hk,jump',
      by rwa [full_cut hr,full_cut hs]⟩
  refine ⟨r,hi,hr,s,hs,j,tag,?_⟩
  have mem : rankIn (vonNeumann Ω.ord) r ∈ vonNeumann Ω.ord :=
    tag.model.rank_mem (base_ord _ hr)
  exact base_range v.1 mem _ fun x => tag.model.ordered
    (rankIn_iff.mp x.property).1 (rankIn_iff.mp (tag.elem.maps x.property)).1

end
end UniversalDet.Limit
