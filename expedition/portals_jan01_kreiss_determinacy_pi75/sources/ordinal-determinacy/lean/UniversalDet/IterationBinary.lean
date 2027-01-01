import UniversalDet.IterationMatching

/-! Combining two coordinatewise compatible conditions with a
prescribed stronger prefix, using the same literal union as above. -/
namespace UniversalDet.Iteration
open ZFSet Order
noncomputable section

variable {U : Set (Set Z)} {X Y : Z}

theorem Row.two_domains (r : Row U) (h : (2 : Ord) < r.κ)
    (hx : X ∈ r.W) (hy : Y ∈ r.W) (sx : (X : Set Z) ∈ U) (sy : (Y : Set Z) ∈ U)
    {L : Set Z} (sub : ∀ z ∈ L, z ∈ X ∨ z ∈ Y) : L ∈ U := by
  let m := r.model
  let a := (0 : Ord).toZFSet
  let b := (1 : Ord).toZFSet
  let I := (2 : Ord).toZFSet
  let V := ({X,Y} : Z)
  let R := ({pair a X,pair b Y} : Z)
  have hai : a ∈ I := Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact zero_lt_one.trans one_lt_two)
  have hbi : b ∈ I := Ordinal.toZFSet_mem_toZFSet_iff.mpr one_lt_two
  have ne : a ≠ b := fun he => zero_ne_one (Ordinal.toZFSet_injective he)
  have hi := m.trans _ r.inside (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  have hr : R ∈ r.W := m.pair _ (m.ordered (m.trans _ hi hai) hx)
    _ (m.ordered (m.trans _ hi hbi) hy)
  have hf : IsFunc I V R := by
    constructor
    · intro z hz
      rcases mem_pair.mp hz with rfl|rfl
      · exact pair_mem_prod.mpr ⟨hai,mem_pair.mpr (.inl rfl)⟩
      · exact pair_mem_prod.mpr ⟨hbi,mem_pair.mpr (.inr rfl)⟩
    · intro z hz
      have eq : z = a ∨ z = b := by
        obtain ⟨i,hit,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        have h1 : i ≤ (1 : Ord) := lt_succ_iff.mp (show i < (1 : Ord) + 1 from by rwa [one_add_one_eq_two])
        rcases h1.eq_or_lt with rfl|lt
        · exact Or.inr rfl
        · exact Or.inl (congrArg Ordinal.toZFSet
            (le_bot_iff.mp (show i ≤ (0 : Ord) from lt_succ_iff.mp (show i < (0 : Ord) + 1 from by rwa [zero_add]))))
      rcases eq with rfl|rfl
      · refine ⟨X,mem_pair.mpr (.inl rfl),?_⟩
        intro y he
        rcases mem_pair.mp he with h|h
        · exact (pair_inj.mp h).2
        · exact (ne (pair_inj.mp h).1).elim
      · refine ⟨Y,mem_pair.mpr (.inr rfl),?_⟩
        intro y he
        rcases mem_pair.mp he with h|h
        · exact (ne (pair_inj.mp h).1.symm).elim
        · exact (pair_inj.mp h).2
  apply (r.criterion _).mpr
  apply small_union m r.inside r.choice r.regular r.productBound h (m.pair _ hx _ hy) hr hf
  · intro i Z' hz
    rcases mem_pair.mp hz with h|h
    · rw [(pair_inj.mp h).2]
      exact (r.criterion _).mp sx
    · rw [(pair_inj.mp h).2]
      exact (r.criterion _).mp sy
  · intro z hz
    rcases sub z hz with h|h
    · exact ⟨a,X,mem_pair.mpr (.inl rfl),h⟩
    · exact ⟨b,Y,mem_pair.mpr (.inr rfl),h⟩

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z} {C : Coding D T}
  {p q r : P} {b : Ord}

def both (r p q : P) : Set (P × P) := {e | e.1 = r ∧ (e.2 = p ∨ e.2 = q)}

theorem both_native (A : T.Presentation) (d : ModelsZF D) (a : Alphabet C)
    (hb : b ≤ T.endPt) : ∀ i ≤ T.endPt, T.native i (T.merge b r (both r p q)) := by
  have base := d.trans _ C.known (a.contains (T.proj b r))
  have hp := d.ordered base (d.trans _ C.known (a.contains p))
  have hq := d.ordered base (d.trans _ C.known (a.contains q))
  apply C.formation _ _ (typed_merge A)
  · intro h hh
    obtain ⟨x,hx,hp⟩ := C.bounded h hh p
    obtain ⟨y,hy,hq⟩ := C.bounded h hh q
    apply bounded_merge (C.bounded h hh r)
    refine ⟨max x y,max_lt hx hy,?_⟩
    intro t s he j hj act
    rcases (show s = p ∨ s = q from he.2) with rfl|rfl
    · exact (hp j hj act).trans_le (le_max_left _ _)
    · exact (hq j hj act).trans_le (le_max_right _ _)
  · apply merge_ground d a hb (d.pair _ hp _ hq)
    intro u v
    rw [mem_pair]
    constructor
    · intro h
      rcases h with h|h
      · obtain ⟨he,hv⟩ := pair_inj.mp h
        exact ⟨r,(code_injective A a he).symm,rfl,.inl (code_injective A a hv)⟩
      · obtain ⟨he,hv⟩ := pair_inj.mp h
        exact ⟨r,(code_injective A a he).symm,rfl,.inr (code_injective A a hv)⟩
    · rintro ⟨t,rfl,h⟩
      have he := (show t = r ∧ (v = p ∨ v = q) from h)
      rw [he.1]
      exact he.2.imp (fun h => by rw [h]) (fun h => by rw [h])

def AtLeastThree (worlds : Tower C) : Prop :=
  ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds, (2 : Ord) < (worlds.atCut i hi g hg).row.κ

theorem compatible_pair (A : T.Presentation) (d : ModelsZF D) (a : Alphabet C)
    (worlds : Tower C) (size : AtLeastThree worlds) (hb : b ≤ T.endPt)
    (rp : T.proj b r ≤ T.proj b p) (rq : T.proj b r ≤ T.proj b q)
    (agree : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      Agree (T.entries p j g) (T.entries q j g)) : ∃ t : P, t ≤ p ∧ t ≤ q := by
  let F := both r p q
  let v := T.merge b r F
  have raw : ∀ i ≤ T.endPt, T.native i v := both_native A d a hb
  have base : ∀ s t : P, (s,t) ∈ F → T.proj b s ≤ T.proj b t := by
    intro s t h
    rcases (show s = r ∧ (t = p ∨ t = q) from h) with ⟨rfl,rfl|rfl⟩
    · exact rp
    · exact rq
  have legal : T.legal T.endPt v := by
    apply merge_legal A hb raw base
    · intro j hj hje g hg _ _ hit s hs t ht
      have hs' := (A.readLegal s j hje g hg (hit s hs)).1
      obtain ⟨_,h₁,_⟩ := hs
      obtain ⟨_,h₂,_⟩ := ht
      rcases (show s = p ∨ s = q from h₁.2) with rfl|rfl <;>
        rcases (show t = _ ∨ t = _ from h₂.2) with e|e <;> subst t
      · exact hs'
      · exact agree j hj hje g hg
      · exact (agree j hj hje g hg).flip
      · exact hs'
    · intro j _ hje g hg _ _ _
      let w := worlds.atCut j hje g hg
      let dom := domainsAt a A w.row.model w.extendsGround w.generic hje
      obtain ⟨X,hX,_⟩ := dom.function.2 _ (a.contains p)
      obtain ⟨Y,hY,_⟩ := dom.function.2 _ (a.contains q)
      have hx := w.row.model.trans _ dom.has_values (pair_mem_prod.mp (dom.function.1 hX)).2
      have hy := w.row.model.trans _ dom.has_values (pair_mem_prod.mp (dom.function.1 hY)).2
      have valid (s) := global_valid A (fun k hk u hu => (worlds.atCut k hk u hu).row) s hje hg
      apply w.row.two_domains (size j hje g hg) hx hy
        ((dom.matchesValue _ _ hX).symm ▸ (valid p).2.2)
        ((dom.matchesValue _ _ hY).symm ▸ (valid q).2.2)
      intro z hz
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hz
      obtain ⟨⟨_,h,_⟩,he⟩ := Set.mem_iUnion.mp ht
      change z ∈ (X : Set Z) ∨ z ∈ (Y : Set Z)
      rw [dom.matchesValue _ _ hX,dom.matchesValue _ _ hY]
      rcases (show t = p ∨ t = q from h.2) with e|e
      · exact Or.inl (e ▸ he)
      · exact Or.inr (e ▸ he)
  let t := T.stem T.endPt v
  have te : T.proj b t = T.proj b r :=
    (cut_code A (raw _ le_rfl) legal hb).trans (initial A le_rfl hb)
  have ts : t ≤ T.proj b r := te ▸ A.proj_le hb t
  have lower : ∀ s, (r,s) ∈ F → t ≤ s := by
    intro s hs
    have hit := literal A hb le_rfl (raw _ le_rfl) legal hs (base r s hs) (le_refl t) ts
    rwa [A.last] at hit
  exact ⟨t,lower _ ⟨rfl,.inl rfl⟩,lower _ ⟨rfl,.inr rfl⟩⟩

end Frame
end
end UniversalDet.Iteration
