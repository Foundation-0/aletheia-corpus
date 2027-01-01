import Literature.Operations

/-! Coding arbitrary subsets of a real-image ordinal by reals.
The game requires II to cover the first missing element of the target.
The recursion on the input ordinal is realized by edges of one fixed
language, independently of the target set. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD


def CoversThrough (A B i : Z) := ∀ j ∈ A, (j ∈ i ∨ j = i) → j ∈ B
def Advances (A B C : Z) :=
  (∀ i ∈ B, i ∈ A) → ((∀ i ∈ C, i ∈ A) ∧
    ∀ i ∈ A, (∀ j ∈ A, j ∈ i → j ∈ B) → i ∈ C)

theorem pred (m : ModelsZF D) (a : A ∈ D) {f : Z → Z} (u : Fn D f) :
    Pred D (fun x => ¬ Advances A (f (side .first x)) (f (side .second x))) := by
  have s := side_fn m .first
  have t := side_fn m .second
  generalize side Seat.first = s1 at s ⊢
  generalize side Seat.second = s2 at t ⊢
  unfold Advances
  model

variable {σ : Strat}

theorem read_sub (e : i ∈ read D I P x) : i ∈ I := by
  unfold read decode at e
  exact (mem_sep.mp e).1

theorem left_win (m : ModelsZF D) (o : I ∈ D) (ord : I.IsOrdinal)
    (hp : P ∈ D) (onto : ∀ i ∈ I, ∃ x ∈ Cantor D, ev P x = i) (a : A ⊆ I)
    (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ replies D .first σ, ¬ Advances A
      (read D I P (side .first q)) (read D I P (side .second q))) :
    ∃ x ∈ Cantor D, read D I P x = A := by
  let c := start D (negative D (strategyZ σ))
  have e := negative_real m hs
  have old : c ∈ Cantor D := (links m 1 e e).1
  have valid (q : Z) (l : q ∈ replies D .first σ) : read D I P (side .first q) ⊆ A := by
    intro i y
    by_contra t
    exact win q l fun h => (t (h i y)).elim
  have s : read D I P c ⊆ A := by
    intro i y
    obtain ⟨q,l,t⟩ := (start_iff m o hp (read_sub y) hs).mp y
    exact valid q l t
  refine ⟨_,old,ZFSet.ext fun i => ⟨fun h => s h,?_⟩⟩
  intro hi
  by_contra z
  obtain ⟨b,⟨t,v⟩,min⟩ := ZFSet.mem_wf.has_min {u : Z | u ∈ A ∧ u ∉ read D I P c} ⟨_,hi,z⟩
  obtain ⟨y,r,rfl⟩ := onto b (a t)
  obtain ⟨q,l,h⟩ := against_one m (show singletonAdd D c y ∈ Cantor D from (links m 0 old r).1) hs
  apply win q l
  rw [h]
  intro _
  constructor
  · intro j e
    exact ((add_iff m o hp (read_sub e) old r).mp e).elim (fun g => g.symm ▸ t) (fun g => s g)
  intro j hj p
  apply (add_iff m o hp (a hj) old r).mpr
  rcases (ord.mem (a hj)).mem_trichotomous (ord.mem (a t)) with w|w|w
  · exact .inr (Classical.byContradiction fun b => min j ⟨hj,b⟩ w)
  · exact .inl w
  exact (v ((start_iff m o hp (a t) hs).mpr ⟨_,l,p _ t w⟩)).elim

theorem right_win (m : ModelsZF D) (o : I ∈ D) (ord : I.IsOrdinal)
    (hp : P ∈ D) (f : IsFunc (Cantor D) I P) (onto : ∀ i ∈ I, ∃ x ∈ Cantor D, ev P x = i)
    (a : A ⊆ I) (hs : strategyZ σ ∈ D)
    (win : ∀ q ∈ replies D .second σ, Advances A
      (read D I P (side .first q)) (read D I P (side .second q))) :
    ∃ x ∈ Cantor D, read D I P x = A := by
  let s := negative D (strategyZ σ)
  have e := negative_real m hs
  let outcome := fun q => read D I P (side .second q)
  have step (i : Z) (hi : i ∈ I) (x : Z) (hx : x ∈ Cantor D) (eq : ev P x = i)
      (q : Z) (l : q ∈ replies D .second σ) (b : side .first q = stage D s x) :
      outcome q ⊆ A ∧ CoversThrough A (outcome q) i := by
    induction i using ZFSet.mem_wf.induction generalizing x q with
    | h i ih =>
      have p := win q l
      rw [b] at p
      have sub : read D I P (stage D s x) ⊆ A := by
        intro j t
        obtain ⟨z,r,m',w,u,k,d⟩ := (stage_iff m o hp (read_sub t) hs hx).mp t
        rw [eq] at m'
        exact (ih _ m' (value f r) _ r rfl w u k).1 d
      obtain ⟨h,r⟩ := p (fun _ y => sub y)
      refine ⟨fun _ y => h _ y,?_⟩
      intro j y le
      apply r j y
      intro v hv t
      have less : v ∈ i := le.elim (fun g => ord.mem_trans' t g hi) (fun g => g ▸ t)
      obtain ⟨z,d,n⟩ := onto v (a hv)
      obtain ⟨w,u,k⟩ := against_two m (show stage D s z ∈ Cantor D from (links m 2 e d).1) hs
      apply (stage_iff m o hp (a hv) hs hx).mpr
      exact ⟨_,d,by rwa [n,eq],_,u,k,(ih _ less (a hv) _ d n _ u k).2 _ hv (.inr rfl)⟩
  refine ⟨_,(links m 3 e e).1,ZFSet.ext fun i => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,t,q,l,b,v⟩ := (finish_iff m o hp (read_sub h) hs).mp h
    exact (step _ (value f t) _ t rfl _ l b).1 v
  intro h
  obtain ⟨x,t,p⟩ := onto _ (a h)
  obtain ⟨q,l,b⟩ := against_two m (show stage D s x ∈ Cantor D from (links m 2 e t).1) hs
  exact (finish_iff m o hp (a h) hs).mpr ⟨_,t,_,l,b,(step _ (a h) _ t p _ l b).2 _ h (.inr rfl)⟩

end CodesAD

theorem coding (m : ModelsZF D) (ad : AD D) (h : I ∈ D) (o : I.IsOrdinal)
    (v : ImageOf D (Cantor D) I) : ImageOf D (Cantor D) (powers D I) := by
  obtain ⟨P,hp,f,q⟩ := v
  have d := CodesAD.read_fn m h hp
  apply image_fn m (cantor_mem m) d
  · intro x hx
    exact mem_powers.mpr ⟨d.val (mem_powers.mp hx).1,fun _ e => CodesAD.read_sub e⟩
  intro A a
  obtain ⟨ha,s⟩ := mem_powers.mp a
  rcases determines m ad (CodesAD.pred m ha d) with ⟨σ,t,l⟩|⟨σ,t,l⟩
  · exact CodesAD.left_win m h o hp q s t l
  exact CodesAD.right_win m h o hp f q s t fun _ e => not_not.mp (l _ e)

end
end UniversalDet.Literature
