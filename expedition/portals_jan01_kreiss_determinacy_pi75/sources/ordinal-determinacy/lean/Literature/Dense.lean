import Literature.Sparse
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
open CodesAD
namespace Sparse


/-- The game keeps the witnesses themselves. Coverage is measured at
their ordinal ranks, validity at the level of the actual reals. -/
def Ranks (P A : Z) := im A (ev P)
def Improves (P A B C : Z) :=
  (∀ i ∈ B, i ∈ A) → ((∀ i ∈ C, i ∈ A) ∧ ∀ i ∈ Ranks P A,
    (∀ j ∈ Ranks P A, j ∈ i → j ∈ Ranks P B) → i ∈ Ranks P C)

theorem rank_iff : i ∈ Ranks P A ↔ ∃ x ∈ A, ev P x = i := im_iff

theorem game_pred (m : ModelsZF D) (a : A ∈ D) (hp : P ∈ D) :
    Pred D (fun x => ¬ Improves P A (output D P (side .first x)) (output D P (side .second x))) := by
  have s := side_fn m .first
  have t := side_fn m .second
  have u := output_fn m hp
  generalize side Seat.first = s1 at s ⊢
  generalize side Seat.second = s2 at t ⊢
  generalize output D P = v at u ⊢
  have b : Fn D (Ranks P) := by unfold Ranks; uniform
  unfold Improves
  generalize Ranks P = e at b ⊢
  model

variable {σ : Strat}

theorem first (m : ModelsZF D) (ord : I.IsOrdinal)
    (hp : P ∈ D) (f : IsFunc (Cantor D) I P) (a : A ⊆ Cantor D)
    (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ replies D .first σ, ¬ Improves P A
      (output D P (side .first q)) (output D P (side .second q))) :
    ∃ e ∈ Cantor D, output D P e ⊆ A ∧ Ranks P A ⊆ Ranks P (output D P e) := by
  let c := start D (negative D (strategyZ σ))
  have r := negative_real m hs
  have old : c ∈ Cantor D := (links m 1 r r).1
  have s : output D P c ⊆ A := by
    intro i y
    obtain ⟨q,l,t⟩ := (start_iff m hp (real y) hs).mp y
    by_contra w
    exact win q l fun h => (w (h i t)).elim
  refine ⟨_,old,s,?_⟩
  intro i hi
  by_contra z
  obtain ⟨b,⟨t,v⟩,min⟩ := ZFSet.mem_wf.has_min
    {u : Z | u ∈ Ranks P A ∧ u ∉ Ranks P (output D P c)} ⟨_,hi,z⟩
  obtain ⟨y,r,rfl⟩ := rank_iff.mp t
  obtain ⟨q,l,h⟩ := against_one m (show singletonAdd D c y ∈ Cantor D from (links m 0 old (a r)).1) hs
  apply win q l
  rw [h]
  intro _
  constructor
  · intro j e
    exact ((add_iff m hp (real e) old (a r)).mp e).elim (fun g => g.symm ▸ r) (fun g => s g)
  intro j hj p
  obtain ⟨x,k,rfl⟩ := rank_iff.mp hj
  rcases (ord.mem (value f (a k))).mem_trichotomous (ord.mem (value f (a r))) with w|w|w
  · have d := Classical.byContradiction fun bad => min _ ⟨hj,bad⟩ w
    obtain ⟨u,h',b⟩ := rank_iff.mp d
    exact rank_iff.mpr ⟨_,(add_iff m hp (real h') old (a r)).mpr (.inr h'),b⟩
  · exact rank_iff.mpr ⟨y,(add_iff m hp (a r) old (a r)).mpr (.inl rfl),w.symm⟩
  obtain ⟨u,h',e⟩ := rank_iff.mp (p _ t w)
  exact (v (rank_iff.mpr ⟨_,(start_iff m hp (real h') hs).mpr ⟨_,l,h'⟩,e⟩)).elim

theorem second (m : ModelsZF D) (ord : I.IsOrdinal)
    (hp : P ∈ D) (f : IsFunc (Cantor D) I P) (a : A ⊆ Cantor D) (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ replies D .second σ, Improves P A
      (output D P (side .first q)) (output D P (side .second q))) :
    ∃ e ∈ Cantor D, output D P e ⊆ A ∧ Ranks P A ⊆ Ranks P (output D P e) := by
  let s := negative D (strategyZ σ)
  have e := negative_real m hs
  let outcome := fun q => output D P (side .second q)
  have step (i : Z) (hi : i ∈ I) (x : Z) (hx : x ∈ Cantor D) (eq : ev P x = i)
      (q : Z) (l : q ∈ replies D .second σ) (b : side .first q = stage D s x) :
      outcome q ⊆ A ∧ CoversThrough (Ranks P A) (Ranks P (outcome q)) i := by
    induction i using ZFSet.mem_wf.induction generalizing x q with
    | h i ih =>
      have p := win q l
      rw [b] at p
      have sub : output D P (stage D s x) ⊆ A := by
        intro j t
        obtain ⟨z,r,m',w,u,k,d⟩ := (stage_iff m hp (real t) hs hx).mp t
        rw [eq] at m'
        exact (ih _ m' (value f r) _ r rfl w u k).1 d
      obtain ⟨h,r⟩ := p (fun _ y => sub y)
      refine ⟨fun _ y => h _ y,?_⟩
      intro j y le
      apply r j y
      intro v hv t
      have less : v ∈ i := le.elim (fun g => ord.mem_trans' t g hi) (fun g => g ▸ t)
      obtain ⟨z,d,n⟩ := rank_iff.mp hv
      obtain ⟨w,u,k⟩ := against_two m (show stage D s z ∈ Cantor D from (links m 2 e (a d)).1) hs
      obtain ⟨y,b',g⟩ := rank_iff.mp ((ih _ less (n ▸ value f (a d)) _ (a d) n _ u k).2 _ hv (.inr rfl))
      exact rank_iff.mpr ⟨_,(stage_iff m hp (real b') hs hx).mpr
        ⟨_,a d,by rwa [n,eq],_,u,k,b'⟩,g⟩
  refine ⟨_,(links m 3 e e).1,?_,?_⟩
  · intro i h
    obtain ⟨x,t,q,l,b,v⟩ := (finish_iff m hp (real h) hs).mp h
    exact (step _ (value f t) _ t rfl _ l b).1 v
  intro i h
  obtain ⟨x,t,rfl⟩ := rank_iff.mp h
  obtain ⟨q,l,b⟩ := against_two m (show stage D s x ∈ Cantor D from (links m 2 e (a t)).1) hs
  obtain ⟨y,u,p⟩ := rank_iff.mp ((step _ (value f (a t)) _ (a t) rfl _ l b).2 _ h (.inr rfl))
  exact rank_iff.mpr ⟨_,(finish_iff m hp (real u) hs).mpr ⟨_,a t,_,l,b,u⟩,p⟩

theorem thin (m : ModelsZF D) (ad : AD D) (hp : P ∈ D)
    (f : IsFunc (Cantor D) I P) (ord : I.IsOrdinal) (a : A ∈ powers D (Cantor D)) :
    ∃ e ∈ Cantor D, output D P e ⊆ A ∧ Ranks P A = Ranks P (output D P e) := by
  obtain ⟨old,sub⟩ := mem_powers.mp a
  have r : ∃ e ∈ Cantor D, output D P e ⊆ A ∧ Ranks P A ⊆ Ranks P (output D P e) := by
    rcases determines m ad (game_pred m old hp) with ⟨σ,t,l⟩|⟨σ,t,l⟩
    · exact first m ord hp f sub t l
    exact second m ord hp f sub t fun _ e => not_not.mp (l _ e)
  obtain ⟨x,b,h,y⟩ := r
  refine ⟨_,b,h,ZFSet.ext fun _ => ⟨fun a => y a,?_⟩⟩
  intro a
  obtain ⟨z,t,r⟩ := rank_iff.mp a
  exact rank_iff.mpr ⟨_,h t,r⟩

end Sparse

end
end UniversalDet.Literature
