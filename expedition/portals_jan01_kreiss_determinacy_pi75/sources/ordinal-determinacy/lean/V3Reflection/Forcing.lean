import V3Reflection.World
import Continuum.TwoStep
import Continuum.ArbitraryTop
import UniversalDet.LimitClosed
import UniversalDet.LimitOrder
import UniversalDet.ZFCUp
import ExteriorHigh.Winner
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

variable {σ : Seat} {π₀ : Z → Z}

namespace ClosedGame

/-- This finite formula keeps the winning seat fixed. Its only object
    parameters are the alphabet and payoff. -/
def Takes (σ : Seat) (M X A : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ z ∈ M, (∀ u ∈ z, u ≠ u) ∧
  ∃ p ∈ M, (∀ y ∈ M, y ∈ p ↔ ∃ n ∈ w, IsFunc n X y) ∧
  ∃ f ∈ M, IsFunc p X f ∧ Weak.Safe σ M w z X A f

set_option maxHeartbeats 1800000 in
theorem takes_code (σ : Seat) : Expressible (fun M (v : Fin 2 → Z) => Takes σ M (v 0) (v 1)) := by
  unfold Takes
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  cases σ <;> unfold Weak.Safe Weak.Obeys Weak.Own Match.alt <;> simp only [Weak.Outcome] <;> firstOrder

theorem takes_iff (m : ModelsZF M) (a : X ∈ M) :
    Takes σ M X A ↔ Wins M X A σ := by
  constructor
  · rintro ⟨w,_,w',z,_,z',p,i,h,f,j,b,d⟩
    obtain rfl := Seed.omega_iff.mp w'
    have l : z = natZ 0 := by
      ext u
      exact iff_of_false (fun k => z' u k rfl) (by simp [natZ])
    have r : p = Positions M X := by
      ext y
      rw [ExteriorHigh.positions_spec m a]
      exact ⟨fun k => (h _ (m.trans _ i k)).mp k,fun k =>
        (h _ (m.trans _ (positions_in m a) ((ExteriorHigh.positions_spec m a y).mpr k))).mpr k⟩
    rw [l] at d
    rw [r] at b
    obtain ⟨s,rfl⟩ := (ExteriorHigh.strategy_iff m a).mp b
    refine ⟨s,j,?_⟩
    intro x k q
    have g := d.play m a x k (fun n b => (strategyZ_at _ _ _).mpr
      (congrArg Subtype.val (q _ b)).symm)
    cases σ <;> exact g
  rintro ⟨s,b,h⟩
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_mem m 0,by simp [natZ],
    _,positions_in m a,fun y _ => ExteriorHigh.positions_spec m a y,_,b,
    (ExteriorHigh.strategy_iff m a).mpr ⟨_,rfl⟩,Weak.safe_of_wins m a ?_⟩
  intro x i e
  have c := h x i e
  cases σ <;> exact c

def test (σ : Seat) := (takes_code σ).choose

theorem test_iff (m : ModelsZF M) (a : X ∈ M) (d : A ∈ M) :
    Holds M (test σ) ![X,A] ↔ Wins M X A σ := by
  have b : InModel M ![X,A] := by intro i;fin_cases i;exact a;exact d
  exact ((takes_code σ).choose_spec _ m.trans _ _ b).trans (takes_iff m a)

theorem reads (b : Base M P R) (t₀ : IsTop P R t) (g : Generic M P R G)
    (x : X ∈ M) (a : A ∈ M) :
    Wins (extension M G) X A σ ↔ ∃ p ∈ G, forces M P R p (test σ) (check t ∘ ![X,A]) := by
  have i := b.point t₀.1
  have u : InModel M (check t ∘ ![X,A]) := by
    intro j;fin_cases j;exact check_mem b.model i x;exact check_mem b.model i a
  have r : val G ∘ (check t ∘ ![X,A]) = ![X,A] := funext fun _ => val_check (t₀.member g) _
  rw [← test_iff (b.zf g) (b.ground g x) (b.ground g a),← b.truth g _ _ u,r]

theorem probable (b : Base M P R) (t₀ : IsTop P R t) (g : Generic M P R G)
    (x : X ∈ M) (a : A ∈ M) (v : Wins (extension M G) X A σ) :
    topTwo M P R t (test σ) X A := by
  obtain ⟨p,j,h⟩ := (reads b t₀ g x a).mp v
  exact (topTwo_iff b.model (b.point t₀.1) x a _).mpr ⟨_,g.cond _ j,h⟩

theorem small (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (o : GroundOrder M P R) (t₀ : IsTop P R t) (l : LiteralClosed M P R)
    (x : X ∈ M) (a : A ∈ M) (v : topTwo M P R t (test σ) X A) :
    Wins M X A σ := by
  have b : Base M P R := ⟨m.1,o⟩
  obtain ⟨p,i,h⟩ := (topTwo_iff m.1 (b.point t₀.1) x a _).mp v
  obtain ⟨G,g,j⟩ := b.through cnt i
  exact (closed_win_iff m cnt o t₀ l g x a).mp ((reads b t₀ g x a).mpr ⟨p,j,h⟩)

/-- Only the ground order, a top, the move set and the payoff have
    to be in the range. No reflected actual generic is required. -/
theorem descent (m : ModelsZFC N) (f : Limit.Map M N π₀) (p : P ∈ M) (r : R ∈ M)
    (z : t ∈ M) (x : X ∈ M) (a : A ∈ M)
    (o : GroundOrder N (π₀ P) (π₀ R)) (t₀ : IsTop (π₀ P) (π₀ R) (π₀ t))
    (l : LiteralClosed N (π₀ P) (π₀ R))
    (v : topTwo N (π₀ P) (π₀ R) (π₀ t) (test σ) (π₀ X) (π₀ A)) :
    Wins N (π₀ X) (π₀ A) σ := by
  have e := f.elem
  have q := Limit.Down.model e f.left m.1 f.omega
  have j : ModelsZFC M := ⟨q,(e.choice q m.1).mpr m.2⟩
  have b := f.order_down p r (Limit.laws o)
  have t' : IsTop P R t := ((Referee.top_code (0 : Fin 3) 1 2).transfer
    e f.left f.right ![P,R,t] (by intro i;fin_cases i;exact p;exact r;exact z)).mpr t₀
  have c : Expressible (fun U (v : Fin 3 → Z) => Limit.Lists U (v 0) (v 1) (v 2)) := by
    unfold Limit.Lists Succ
    firstOrder
  have d : Limit.Lists M P R W₀ ↔ Limit.Lists N (π₀ P) (π₀ R) (π₀ W₀) :=
    c.transfer e f.left f.right ![P,R,W₀] (by intro i;fin_cases i;exact p;exact r;exact f.omega)
  rw [f.fix,Limit.lists_iff,Limit.lists_iff] at d
  have h : topTwo M P R t (test σ) X A :=
    ((topTwo_code (test σ) (0 : Fin 5) 1 2 3 4).transfer e f.left f.right ![P,R,t,X,A]
      (by intro i;fin_cases i;exact p;exact r;exact z;exact x;exact a)).mpr v
  have win := small j f.count b t' (d.mpr l) x a h
  exact (takes_iff m.1 (e.maps x)).mp (((takes_code σ).transfer
    e f.left f.right ![X,A] (by intro i;fin_cases i;exact x;exact a)).mp ((takes_iff q x).mpr win))

theorem reflects_top (m : ModelsZFC B) (o : GroundOrder B P R) (t₀ : IsTop P R t)
    (l : LiteralClosed B P R) (g : Generic B P R G) (x : X ∈ B) (a : A ∈ B)
    (v : Wins (extension B G) X A σ) : Wins B X A σ := by
  have b : Base B P R := ⟨m.1,o⟩
  have q := probable b t₀ g x a v
  have d : ({P,R,t,X,A} : Set Z) ⊆ (B : Set Z) := by
    rintro y (rfl|rfl|rfl|rfl|rfl)
    · exact o.conditions
    · exact o.order
    · exact b.point t₀.1
    · exact x
    exact a
  obtain ⟨M,f,e,h,_⟩ := Limit.map_in m.1.trans m.1.omega_mem d (by simp)
    (fun _ _ => False)
  obtain ⟨p,i,rfl⟩ := h P (by simp)
  obtain ⟨r,j,rfl⟩ := h R (by simp)
  obtain ⟨u,k,rfl⟩ := h t (by simp)
  obtain ⟨Y,y,rfl⟩ := h X (by simp)
  obtain ⟨D,w,rfl⟩ := h A (by simp)
  exact descent m e i j k y w o t₀ l q

/-- The adjoined greatest condition is P itself. -/
def completeOrder (P R : Z) := R ∪ prod (insert P P) {P}

local notation "P₊" => insert P P
local notation "R₊" => completeOrder P R
local notation "G₊" => insert P G

theorem complete_iff :
    relates R₊ x y ↔ relates R x y ∨ x ∈ P₊ ∧ y = P := by
  unfold completeOrder relates
  rw [mem_union,pair_mem_prod,mem_singleton]

theorem top : Forcing.IsTop P₊ R₊ P :=
  ⟨mem_insert _ _,fun _ i => complete_iff.mpr (.inr ⟨i,rfl⟩)⟩

theorem sub : P ⊆ P₊ := fun _ i => mem_insert_iff.mpr (.inr i)

theorem restrict_order (i : y ∈ P) (e : relates R₊ x y) : relates R x y := by
  rcases complete_iff.mp e with h|⟨_,rfl⟩
  · exact h
  exact (mem_irrefl _ i).elim

theorem complete_base (b : Base B P R) : Base B P₊ R₊ := by
  have m := b.model
  have p := b.order.conditions
  have q := m.adjoin p p
  refine ⟨m,q,?_,?_,?_,?_⟩
  · unfold completeOrder
    rw [← sUnion_pair]
    exact m.union _ (m.pair _ b.order.order _ (m.product q (m.sing p)))
  · intro z h
    rcases mem_union.mp h with h|h
    · obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (b.order.domain h)
      exact pair_mem_prod.mpr ⟨sub i,sub j⟩
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
    rw [mem_singleton.mp j]
    exact pair_mem_prod.mpr ⟨i,mem_insert _ _⟩
  · intro x h
    rcases mem_insert_iff.mp h with rfl|h
    · exact top.2 _ (mem_insert _ _)
    exact complete_iff.mpr (.inl (b.reflexive h))
  intro x y z a d
  rcases complete_iff.mp d with d|⟨_,rfl⟩
  · exact complete_iff.mpr (.inl (b.chain (restrict_order (b.left d) a) d))
  apply top.2
  exact (complete_iff.mp a).elim (fun j => sub (b.left j)) And.left

theorem complete_generic (b : Base B P R) (g : Generic B P R G) : Generic B P₊ R₊ G₊ := by
  have i : G ⊆ G₊ := fun _ h => mem_insert_iff.mpr (.inr h)
  refine ⟨⟨_,mem_insert _ _⟩,?_,?_,?_,?_⟩
  · intro x j
    rcases mem_insert_iff.mp j with rfl|h
    · exact mem_insert _ _
    exact sub (g.cond _ h)
  · intro x j y q l
    rcases mem_insert_iff.mp q with rfl|q
    · exact mem_insert _ _
    have e := restrict_order q l
    rcases mem_insert_iff.mp j with rfl|j
    · exact (mem_irrefl _ (b.left e)).elim
    exact i (g.upward _ j _ q e)
  · intro x j₀ y k₀
    rcases mem_insert_iff.mp j₀ with rfl|j <;> rcases mem_insert_iff.mp k₀ with rfl|k
    · exact ⟨_,mem_insert _ _,top.2 _ (mem_insert _ _),top.2 _ (mem_insert _ _)⟩
    · exact ⟨_,i k,top.2 _ (sub (g.cond _ k)),complete_iff.mpr (.inl (b.reflexive (g.cond _ k)))⟩
    · exact ⟨_,i j,complete_iff.mpr (.inl (b.reflexive (g.cond _ j))),top.2 _ (sub (g.cond _ j))⟩
    obtain ⟨z,l,a,c⟩ := g.directed _ j _ k
    exact ⟨_,i l,complete_iff.mpr (.inl a),complete_iff.mpr (.inl c)⟩
  intro D d h
  have e : Dense (fun x => x ∈ P) (relates R) (D ∩ P) := by
    refine ⟨fun _ s => (mem_inter.mp s).2,?_,?_⟩
    · intro x j
      obtain ⟨y,k,l⟩ := h.2.1 _ (sub j)
      have r := restrict_order j l
      exact ⟨_,mem_inter.mpr ⟨k,b.left r⟩,r⟩
    exact fun _ s _ j q => mem_inter.mpr ⟨h.2.2 _ (mem_inter.mp s).1 _ (sub j)
      (complete_iff.mpr (.inl q)),j⟩
  obtain ⟨_,j,k⟩ := g.meet _ (b.model.intersection d b.order.conditions) e
  exact ⟨_,i j,(mem_inter.mp k).1⟩

theorem extension_eq (b : Base B P R) (g : Generic B P R G) :
    extension B G₊ = extension B G := by
  have d := complete_base b
  have h := complete_generic b g
  have e : G₊ ∩ P = G := by
    ext x
    rw [mem_inter,mem_insert_iff]
    exact ⟨fun ⟨a,p⟩ => a.elim (fun l => (mem_irrefl _ (l ▸ p)).elim) id,
      fun i => ⟨.inr i,g.cond _ i⟩⟩
  apply ZFSet.ext
  intro x
  refine ⟨fun i => evaluations_subset (eval_extension _ _) (b.zf g) (b.ground g)
    ((b.zf g).adjoin (b.ground g b.order.conditions) (b.generic_mem g)) i,?_⟩
  have t : G ∈ extension B G₊ :=
    by
      have s := (d.zf h).intersection (d.generic_mem h) (d.ground h b.order.conditions)
      rwa [e] at s
  exact fun i => evaluations_subset (eval_extension _ _) (d.zf h) (d.ground h) t i

theorem shift (m : ModelsZF M) (x : X ∈ M) (f : Play (Letter X)) (a : playZ f ∈ M)
    (n : ℕ) : playZ (fun j => f (n+j)) ∈ M := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    let w := fun i : Fin 2 => some (some (some i))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 2) → Z) =>
      ∃ k ∈ v (w 0), Succ (v (some none)) k ∧ pair k (v none) ∈ v (w 1)
    have e : Expressible P := by unfold P Succ; firstOrder
    let y := fun j => f (n+j)
    have i : InModel M ![W₀,playZ y] := by intro i;fin_cases i;exact m.omega_mem;exact ih
    let F := filterPairs (prod W₀ X) fun j t =>
      ∃ k ∈ W₀, Succ j k ∧ pair k t ∈ playZ y
    have r : F ∈ M := Long.filter_in m (m.product m.omega_mem x) e i (fun _ _ _ => Iff.rfl)
    suffices F = playZ (fun j => f (n+1+j)) by rwa [← this]
    ext z
    constructor
    · intro h
      obtain ⟨j,c,t,_,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
      obtain ⟨k,_,p,l⟩ := (pair_filterPairs.mp h).2
      obtain ⟨j,rfl⟩ := omegaZ_cases c
      obtain rfl := (succ_iff _ _).mp p
      apply (at_nat _ _).mpr
      rw [← (at_nat _ _).mp l]
      simp [y,show n+1+j=n+(j+1) by omega]
    intro h
    obtain ⟨j,rfl⟩ := mem_range.mp h
    change pair (natZ j) (f (n+1+j)).val ∈ F
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,(f _).property⟩,
      _,natZ_in_omega _,(succ_iff _ _).mpr rfl,(at_nat _ _).mpr (by
        simp [y,show n+1+j=n+(j+1) by omega])⟩

theorem descending {f : Play (Letter X)} (b : Base B X R)
    (d : ∀ n, relates R (f (n+1)).val (f n).val) {i j : ℕ} (h : i ≤ j) :
    relates R (f j).val (f i).val := by
  induction j, h using Nat.le_induction with
  | base => exact b.reflexive (f _).property
  | succ j _ ih => exact b.chain (d _) ih

theorem complete_closed (b : Base B P R) (h : LiteralClosed B P R) :
    LiteralClosed B P₊ R₊ := by
  intro f i d
  have e := complete_base b
  by_cases a : ∃ n, (f n).val ∈ P
  · obtain ⟨n,v⟩ := a
    have q (j : ℕ) : (f (n+j)).val ∈ P :=
      b.left (restrict_order v (descending e d (Nat.le_add_right _ _)))
    let y : Play (Letter P) := fun j => ⟨_,q j⟩
    have j : playZ y ∈ B := shift b.model e.order.conditions f i n
    have s (l : ℕ) : relates R (y (l+1)).val (y l).val := by
      apply restrict_order (q _)
      change relates R₊ (f (n+(l+1))).val (f (n+l)).val
      rw [← Nat.add_assoc]
      exact d _
    obtain ⟨r,t,u⟩ := h y j s
    exact ⟨_,sub t,fun l => e.chain (complete_iff.mpr (.inl (u l)))
      (descending e d (Nat.le_add_left _ _))⟩
  refine ⟨_,mem_insert _ _,?_⟩
  intro j
  rcases mem_insert_iff.mp (f j).property with h|h
  · exact complete_iff.mpr (.inr ⟨mem_insert _ _,h⟩)
  exact (a ⟨_,h⟩).elim

theorem descend (m : ModelsZFC B) (o : GroundOrder B P R)
    (l : LiteralClosed B P R) (g : Generic B P R G) (x : X ∈ B) (a : A ∈ B)
    (v : Wins (extension B G) X A σ) : Wins B X A σ := by
  have b : Base B P R := ⟨m.1,o⟩
  rw [← extension_eq b g] at v
  exact reflects_top m (complete_base b).order top (complete_closed b l)
    (complete_generic b g) x a v

end ClosedGame

def StrategyWins (M X A : Z) (σ : Seat) (s : Strategy (Letter X)) :=
  strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M → Follows σ s x → Companion.Outcome σ A (playZ x)

/-- Lemma 22.11. The base may have arbitrary external cardinality and
    the forcing order need have no greatest condition. -/
theorem closed_games (m : ModelsZFC B) (o : GroundOrder B P R)
    (l : LiteralClosed B P R) (g : Generic B P R G) :
    OldPlays B (extension B G) ∧
    ∀ X ∈ B, X.Nonempty → ∀ A, IsPayoff B X A →
      IsPayoff (extension B G) X A ∧
      (∀ i, ∀ s : Strategy (Letter X), strategyZ s ∈ B →
        (StrategyWins (extension B G) X A i s ↔ StrategyWins B X A i s)) ∧
      (∀ i, Wins (extension B G) X A i ↔ Wins B X A i) ∧
      (WinnerIn (extension B G) X A ↔ WinnerIn B X A) ∧
      (¬ WinnerIn (extension B G) X A ↔ ¬ WinnerIn B X A) ∧
      ¬ (Wins (extension B G) X A .first ∧ Wins (extension B G) X A .second) := by
  have b : Base B P R := ⟨m.1,o⟩
  have h := b.old (dc_zfc m) l g (eval_extension _ _)
  refine ⟨h,?_⟩
  intro X u _ A a
  have e (i : Seat) : Wins (extension B G) X A i ↔ Wins B X A i :=
    ⟨ClosedGame.descend m o l g u a.1,lift_win (b.ground g) h u⟩
  exact ⟨⟨b.ground g a.1,a.2⟩,
    fun _ _ j => ⟨fun t => ⟨j,fun _ k => t.2 _ (b.ground g k)⟩,
      fun t => ⟨b.ground g j,fun y k => t.2 _ (h X u y k)⟩⟩,e,outcomes m.1 u e⟩

theorem closed_iff (m : ModelsZFC B) (o : GroundOrder B P R)
    (l : LiteralClosed B P R) (g : Generic B P R G) (x : X ∈ B) (a : A ∈ B) :
    Wins (extension B G) X A σ ↔ Wins B X A σ :=
  let b : Base B P R := ⟨m.1,o⟩
  ⟨ClosedGame.descend m o l g x a,lift_win (b.ground g) (closed_games m o l g).1 x⟩

end
end V3Reflection
