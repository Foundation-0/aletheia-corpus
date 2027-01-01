import Foundations.MasterSamples

/-! The reverse master condition argument of Lemma 2.27. Detect a
club of good ground samples by the old tower. In the extension every
new tower supplies a common lower bound of the images of the generic,
so the same samples witness the desired new club test. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
variable {B T U : Z}

def AllMasters (P R p X A : Z) (s : OrdinaryTower M δ) :=
  ∀ k : s.Index, let j := s.images k
    ∀ q, Master M P R j q → relates (j.map R) q (j.map p) →
      ∀ h, Generic j.target (j.map P) (j.map R) h → q ∈ h →
        imageSupport j.map X ∈ val h (j.map A)

theorem old_samples (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (b : Base M P R) (ht : IsTop P R t) (hp : p ∈ P) (hx : X ∈ M) (ha : A ∈ M)
    (hu : U ∈ M) (hT : T ∈ M) (table : TruthTable M P R t A (CountableIn M X) T)
    (ps : P ⊆ U) (ds : openSets M P R ⊆ U) (xs : X ⊆ U)
    (s : OrdinaryTower M δ) (lt : U.rank < δ) (all : AllMasters P R p X A s) :
    OnClub M U (samples M U P R p (openSets M P R) X (CountableIn M X) T) := by
  have hd := openSets_in m.1 b.order.conditions b.order.order
  have hb := countable_in m.1 hx
  apply s.criterion U hu lt _ (samples_in b hu hp hd hx hb hT) sep_subset
  intro k
  let j := s.images k
  have n := target_model m j
  have a := map_base b j n.1
  have c : (j.target : Set Z).Countable :=
    (extension_countable cnt (s.filters k)).mono (fun _ h => s.target k h)
  have w := s.domain _ hx ((rank_mono xs).trans_lt lt) k
  apply (samples_iff b hu hp hd hx hb hT ps ds xs s k lt w).mpr
  intro q hq l e
  have mq : Master M P R j q := by
    refine ⟨hq,?_⟩
    intro d h
    obtain ⟨r,_,k',le⟩ := e d h
    exact ⟨r,k',le⟩
  exact (table.transfer b j ht ha hb hT).complete a c (transfer_top b j ht)
    (j.elem.maps ha) (j.elem.maps hb) hq w (all k q mq l)

theorem new_samples (m : ModelsZFC M) (b : Base M P R) (ht : IsTop P R t)
    (cl : Total M P R) (gen : Generic M P R g) (hp : p ∈ g) (hx : X ∈ M) (ha : A ∈ M)
    (hu : U ∈ M) (hT : T ∈ M) (table : TruthTable M P R t A (CountableIn M X) T)
    (ps : P ⊆ U) (ds : openSets M P R ⊆ U) (xs : X ⊆ U)
    (u : OrdinaryTower (extension M g) δ) (lim : IsSuccLimit δ) (lt : U.rank < δ)
    (club : OnClub M U (samples M U P R p (openSets M P R) X (CountableIn M X) T)) :
    ∀ k, imageSupport (u.images k).map X ∈ (u.images k).map (val g A) := by
  let V := extension M g
  have sub := b.ground gen
  have old := cl.old b gen
  have v := b.zfc gen m.2
  have a : Base V P R := ⟨v.1,(Limit.laws b.order).order (sub b.order.conditions) (sub b.order.order)⟩
  have hpg := gen.cond _ hp
  have hd := openSets_in m.1 b.order.conditions b.order.order
  have hb := countable_in m.1 hx
  have new : OnClub V U (samples V U P R p (openSets M P R) X (CountableIn M X) T) := by
    unfold samples
    rw [same_countable m.1 sub old hu]
    exact club_up m.1 sub old hu club
  have mem := samples_in a (sub hu) hpg (sub hd) (sub hx) (sub hb) (sub hT)
  have img := (seed_iff v (sub hu) lim lt u mem sep_subset).mp new
  have test : ∀ q ∈ g, ∀ y ∈ CountableIn M X, pair q y ∈ T → y ∈ val g A :=
    fun _ h _ k => table.sound b ht ha hb gen h k
  have code : Expressible (fun _ (z : Fin 4 → Z) =>
      ∀ q ∈ z 0, ∀ y ∈ z 1, pair q y ∈ z 2 → y ∈ z 3) := by firstOrder
  intro k
  let j := u.images k
  have hg := b.generic_mem gen
  have valA := (eval_extension M g _).mpr ⟨_,ha,rfl⟩
  have trans := (code.transfer j.elem v.1.trans j.trans ![g,CountableIn M X,T,val g A] (by
    intro i; fin_cases i; exact hg; exact sub hb; exact sub hT; exact valA)).mp test
  have w := u.domain _ (sub hx) ((rank_mono xs).trans_lt lt) k
  rw [same_countable m.1 sub old hx] at w
  obtain ⟨q,hq,l⟩ := seed_bound m b cl gen u k ((rank_mono ps).trans_lt lt)
  apply trans q hq _ w
  have pq := map_subset v.1 j hg (sub b.order.conditions) (fun _ h => gen.cond _ h) hq
  apply (samples_iff a (sub hu) hpg (sub hd) (sub hx) (sub hb) (sub hT)
    ps ds xs u k lt w).mp (img k) q pq (l p hp)
  intro d h
  obtain ⟨h',dense⟩ := openSets_iff.mp h
  obtain ⟨r,hr,rd⟩ := gen.meet d h' dense
  exact ⟨r,gen.cond _ hr,rd,l _ hr⟩

end
end UniversalDet.Foundations.Persist
