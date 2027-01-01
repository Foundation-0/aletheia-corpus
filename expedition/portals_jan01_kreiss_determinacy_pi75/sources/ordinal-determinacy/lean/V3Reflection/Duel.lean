import V3Reflection.Base
import V3Main.Arrows
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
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

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure

open CanonicalContinuum.Arithmetic
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M
local notation "F₀" => rounds Seat.first
local notation "S₀" => rounds Seat.second
local notation "R₀" => reals M

def Point (w F S I B C z : Z) :=
  ∃ u ∈ I, ∃ v ∈ I, Trace w w F z u ∧ Trace w w S z v ∧ (u ∈ B ↔ v ∉ C)

def duel (I B C : Z) := I.sep (Point W₀ F₀ S₀ I B C)

theorem duel_at (h : Ideal M I) {z : Stream} (i : playZ z ∈ I) :
    playZ z ∈ duel I B C ↔
      (playZ (track .first z) ∈ B ↔ playZ (track .second z) ∉ C) := by
  rw [duel,mem_sep,and_iff_right i]
  constructor
  · rintro ⟨u,a,v,b,x,y,k⟩
    obtain ⟨u,_,rfl⟩ := as_play (h.sub a)
    obtain ⟨v,_,rfl⟩ := as_play (h.sub b)
    rwa [← (trace_iff _ _ _).mp x,← (trace_iff _ _ _).mp y]
  exact fun t => ⟨_,h.down i (track_le _ _),_,h.down i (track_le _ _),
    (trace_iff _ _ _).mpr rfl,(trace_iff _ _ _).mpr rfl,t⟩

theorem duel_def (m : ModelsZF M) (a : Def M (Params {x}) I)
    (b : Def M (Params {x}) B) (c : Def M (Params {x}) C) :
    Def M (Params {x}) (duel I B C) := by
  let P := fun (_ : Z) (v : Option (Fin 6) → Z) => v none ∈ v (some 0) ∧
    Point (v (some 1)) (v (some 2)) (v (some 3)) (v (some 0)) (v (some 4)) (v (some 5)) (v none)
  have e : Expressible P := by unfold P Point Trace; firstOrder
  apply Def.subsets m a (show duel I B C ⊆ I from sep_subset) e ![I,W₀,F₀,S₀,B,C]
  · intro j; fin_cases j; exact a; exact omega_def m; exact plain (rounds_od m _)
    exact plain (rounds_od m _);exact b;exact c
  exact fun _ _ => mem_sep.symm

theorem duel_settled (h : Ideal M I) {X Y : Z}
    (g : ∀ z : Stream, playZ z ∈ I → (playZ z ∈ B ↔ playZ z ∈ X))
    (f : ∀ z : Stream, playZ z ∈ I → (playZ z ∈ C ↔ playZ z ∈ Y))
    (h' : Ideal M J) (s : I ⊆ J) (q : Settled I (duel J B C)) :
    Settled I (duel I X Y) := by
  obtain ⟨i,p,a,b⟩ := q
  refine ⟨i,p,a,?_⟩
  intro z t r
  have l := h.outcome a t r
  apply (score _ _ _).mp
  refine Iff.trans ?_ ((score _ _ _).mpr (b z t r))
  rw [duel_at h l,duel_at h' (s l)]
  exact iff_congr (g _ (h.down l (track_le _ _))).symm
    (not_congr (f _ (h.down l (track_le _ _))).symm)

def Compare (w P H F S I B C : Z) (i : Seat) (p : Z) :=
  ∀ z ∈ I, Allowed w P H (if isFirst i then F else S) (if isFirst i then S else F) I p z →
    (if isFirst i then Point w F S I B C z else ¬ Point w F S I B C z)

theorem compare_iff (m : ModelsZF M) (h : Ideal M I) (i : Seat) {p : Stream} (a : playZ p ∈ I) :
    Compare W₀ P₀ B₀ F₀ S₀ I B C i (playZ p) ↔ Succeeds I (duel I B C) i p := by
  rw [← success m h i a]
  unfold Compare Success
  apply forall_congr'
  intro z
  apply forall_congr'
  intro j
  cases i <;> simp only [isFirst,ite_true,Bool.false_eq_true,ite_false,other,
    duel,mem_sep,and_iff_right j]

def ComparableOn (w P H F S I B C : Z) :=
  (∃ p ∈ I, Compare w P H F S I B C .first p) ∨ ∃ p ∈ I, Compare w P H F S I B C .second p

theorem compare_code (w p h f s i b c y : ι) (a : Seat) :
    Expressible (fun _ v =>
      Compare (v w) (v p) (v h) (v f) (v s) (v i) (v b) (v c) a (v y)) := by
  cases a <;> unfold Compare Point Allowed Act Trace <;>
    simp only [isFirst,ite_true,Bool.false_eq_true,ite_false] <;> firstOrder

theorem comparable_code (w p h f s i b c : ι) :
    Expressible (fun _ v =>
      ComparableOn (v w) (v p) (v h) (v f) (v s) (v i) (v b) (v c)) := by
  unfold ComparableOn
  apply Expressible.disj <;> apply Expressible.bounded <;> apply compare_code

theorem comparable_iff (m : ModelsZF M) (h : Ideal M I) :
    ComparableOn W₀ P₀ B₀ F₀ S₀ I B C ↔ Settled I (duel I B C) := by
  constructor
  · rintro (⟨p,a,b⟩|⟨p,a,b⟩)
    · obtain ⟨p,_,rfl⟩ := as_play (h.sub a)
      exact ⟨.first,_,a,(compare_iff m h .first a).mp b⟩
    obtain ⟨p,_,rfl⟩ := as_play (h.sub a)
    exact ⟨.second,_,a,(compare_iff m h .second a).mp b⟩
  rintro ⟨i,p,a,b⟩
  cases i
  · exact .inl ⟨_,a,(compare_iff m h .first a).mpr b⟩
  exact .inr ⟨_,a,(compare_iff m h .second a).mpr b⟩

def Flag (M w T q : Z) :=
  ∃ o ∈ M, o = natZ 0 ∧ ∃ b ∈ w, ∃ k ∈ w, pair o k ∈ q ∧ Triple M T b o k

theorem flag (m : ModelsZF M) (p : Stream) (k : ℕ) :
    Flag M W₀ (numTable M) (playZ (zipped p (fun _ => digit k))) ↔ k = 0 := by
  constructor
  · rintro ⟨_,_,rfl,b,h,_,_,j,v⟩
    obtain rfl := (at_nat _ _).mp j
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    have a := (triple m (natZ_in_omega _) (natZ_in_omega 0)).mp v
    rw [num_eq m] at a
    change natZ _ = natZ _ at a
    simpa using (Nat.pair_eq_pair.mp (natZ_inj.mp a)).2.symm
  rintro rfl
  exact ⟨_,natZ_mem m _,rfl,_,(p 0).property,_,(zipped p (fun _ => digit 0) 0).property,
    (at_nat _ _).mpr rfl,(triple m (p 0).property (natZ_in_omega 0)).mpr
      (by rw [← val_spec (p 0),num_eq m];change natZ _ = natZ _; rw [val_digit])⟩

def Arrow (M w T P H F S I B C q : Z) :=
  ∃ p ∈ I, Primary M w T q p ∧
    ((Flag M w T q ∧ Compare w P H F S I B C .second p) ∨
      (¬ Flag M w T q ∧ Compare w P H F S I C B .first p))

theorem arrow_code (w t p h f s i b c q : ι) :
    Expressible (fun M v => Arrow M (v w) (v t) (v p) (v h) (v f) (v s) (v i) (v b) (v c) (v q)) := by
  unfold Arrow Flag Primary Triple
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.disj <;> apply Expressible.conj
  · firstOrder; apply Referee.number_code
  · apply compare_code
  · firstOrder; apply Referee.number_code
  apply compare_code

def arrowsIn (M I A : Z) := filterPairs (prod A (prod I A)) fun X t =>
  ∃ Y ∈ A, ∃ q ∈ I, t = pair q Y ∧ Arrow M W₀ (numTable M) (Positions M W₀) (Book M) F₀ S₀ I X Y q

theorem arrows_mem (m : ModelsZF M) (i : I ∈ M) (a : A ∈ M) : arrowsIn M I A ∈ M := by
  let w := fun j : Fin 8 => some (some (some j))
  let P := fun M (v : Forcing.Three (Fin 8) → Z) =>
    ∃ y ∈ v (w 0), ∃ q ∈ v (w 1), v none = pair q y ∧
      Arrow M (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) (v (w 6)) (v (w 7))
        (v (w 1)) (v (some none)) y q
  have e : Expressible P := by
    unfold P
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply arrow_code
  have v : InModel M ![A,I,W₀,numTable M,P₀,B₀,F₀,S₀] := by
    intro j;fin_cases j;exact a; exact i; exact m.omega_mem; exact Boundary.table_mem m
    exact positions_in m m.omega_mem; exact book_mem m;exact rounds_mem m _;exact rounds_mem m _
  unfold arrowsIn
  exact Long.filter_in m (m.product a (m.product i a)) e v (fun _ _ _ => Iff.rfl)

theorem arrows_at (b : B ∈ A) (c : C ∈ A) (q' : q ∈ I) :
    pair B (pair q C) ∈ arrowsIn M I A ↔
      Arrow M W₀ (numTable M) P₀ B₀ F₀ S₀ I B C q := by
  rw [arrowsIn,pair_filterPairs,and_iff_right
    (pair_mem_prod.mpr ⟨b,pair_mem_prod.mpr ⟨q',c⟩⟩)]
  exact ⟨by rintro ⟨_,_,_,_,e,h⟩;obtain ⟨rfl,rfl⟩ := pair_inj.mp e;exact h,
    fun h => ⟨_,c,_,q',rfl,h⟩⟩

theorem unique_arrow (m : ModelsZF M) (h : Ideal M I) (v : q ∈ I)
    (b : B ⊆ I) (d : D ⊆ I)
    (g : Arrow M W₀ (numTable M) P₀ B₀ F₀ S₀ I B C q)
    (k : Arrow M W₀ (numTable M) P₀ B₀ F₀ S₀ I D C q) : B = D := by
  obtain ⟨q,_,rfl⟩ := as_play (h.sub v)
  obtain ⟨p,a,j,y⟩ := g
  obtain ⟨r,l,t,u⟩ := k
  obtain ⟨p,_,rfl⟩ := as_play (h.sub a)
  obtain ⟨r,_,rfl⟩ := as_play (h.sub l)
  obtain rfl := ((primary m q p).mp j).symm.trans ((primary m q r).mp t)
  ext x
  by_cases i : x ∈ I
  · obtain ⟨x,_,rfl⟩ := as_play (h.sub i)
    rcases y with ⟨y,s⟩|⟨y,s⟩ <;> rcases u with ⟨u,t⟩|⟨u,t⟩
    · obtain ⟨z,f,o⟩ := external_run .second p (fun _ x => x) x
      have e : track .first z = x := funext o
      have e' : playZ (track (other .second) z) ∈ I := e.symm ▸ i
      have r := h.outcome a e' f
      have j := (score _ _ _).mpr ((compare_iff m h .second a).mp s z e' f)
      have l := (score _ _ _).mpr ((compare_iff m h .second a).mp t z e' f)
      unfold Score at j l
      rw [duel_at h r,e] at j l
      tauto
    · exact (u y).elim
    · exact (y u).elim
    obtain ⟨z,f,o⟩ := external_run .first p (fun _ x => x) x
    have e : track .second z = x := funext o
    have e' : playZ (track (other .first) z) ∈ I := e.symm ▸ i
    have r := h.outcome a e' f
    have j := (duel_at h r).mp (show playZ z ∈ duel I C B from
      (compare_iff m h .first a).mp s z e' f)
    have l := (duel_at h r).mp (show playZ z ∈ duel I C D from
      (compare_iff m h .first a).mp t z e' f)
    rw [e] at j l
    tauto
  exact iff_of_false (fun e => i (b e)) (fun e => i (d e))

theorem Ideal.constant (h : Ideal M I) (k : ℕ) : playZ (fun _ => digit k) ∈ I := by
  obtain ⟨p,i⟩ := h.nonempty
  obtain ⟨p,_,rfl⟩ := as_play (h.sub i)
  exact h.down i (Rec.const k).produces

theorem compare_bound (m : ModelsZFC M) (h : Ideal M I) (a : A ∈ M) (b : ∀ x ∈ A, x ⊆ I)
    (ia : α.toZFSet ∈ M) (e : Ω₀ ≤ α) (n : Next M α β) (s : Lists M α.toZFSet I)
    (c : ∀ B ∈ A, ∀ C ∈ A, Settled I (duel I B C)) : Lists M β.toZFSet A := by
  apply V3Main.arrows m a h.mem ia e n s (arrows_mem m.1 h.mem a)
  · intro C t q v B j D k f g
    exact unique_arrow m.1 h v (b _ j) (b _ k) ((arrows_at j t v).mp f) ((arrows_at k t v).mp g)
  intro B j C k
  obtain ⟨i,p,l,t⟩ := c _ j _ k
  have pr (k : ℕ) :
      Primary M W₀ (numTable M) (playZ (zipped p (fun _ => digit k))) (playZ p) := by
    apply (primary m.1 _ _).mpr
    exact funext fun i => ordinary_pair (fun _ => digit k) i (p i)
  cases i
  · exact .inr ⟨_,h.zip l (h.constant 1),(arrows_at k j (h.zip l (h.constant 1))).mpr
      ⟨_,l,pr _,.inr ⟨fun u => Nat.one_ne_zero ((flag m.1 _ _).mp u),
        (compare_iff m.1 h .first l).mpr t⟩⟩⟩
  exact .inl ⟨_,h.zip l (h.constant 0),(arrows_at j k (h.zip l (h.constant 0))).mpr
    ⟨_,l,pr _,.inl ⟨(flag m.1 _ _).mpr rfl,(compare_iff m.1 h .second l).mpr t⟩⟩⟩

def traceFamily (M I : Z) := (space M I).sep fun B =>
  ∃ A ∈ M, IsPayoff M W₀ A ∧ OD M A ∧ B = A ∩ I

theorem traces_mem (m : ModelsZF M) (h : I ∈ M) : traceFamily M I ∈ M := by
  let P := fun M (v : Option (Fin 3) → Z) =>
    ∃ A ∈ M, (∀ u ∈ A, u ∈ v (some 0)) ∧ From M (v (some 1)) A ∧
      ∀ z ∈ M, z ∈ v none ↔ z ∈ A ∧ z ∈ v (some 2)
  have c : Expressible P := by
    unfold P
    apply Expressible.bound
    apply Expressible.conj (by firstOrder)
    apply Expressible.conj (from_code _ _) (by firstOrder)
  let v := ![R₀,∅,I]
  have e : traceFamily M I = (space M I).sep fun z => P M (bindVar z v) := by
    ext z
    rw [traceFamily,mem_sep,mem_sep]
    apply and_congr_right
    intro i
    constructor
    · rintro ⟨A,a,b,d,rfl⟩
      exact ⟨_,a,fun _ j => payoff_sub m b j,(from_iff m m.empty a).mpr (plain d),
        fun _ _ => mem_inter⟩
    rintro ⟨A,a,b,d,u⟩
    refine ⟨_,a,payoff_of_sub m a (fun _ j => b _ j),
      unparam m ((from_iff m m.empty a).mp d),?_⟩
    ext w
    rw [mem_inter]
    exact ⟨fun j => (u _ (m.trans _ (in_space.mp i).2 j)).mp j,
      fun j => (u _ (m.trans _ a j.1)).mpr j⟩
  rw [e]
  exact c.sep m (m.power _ h) v (by
    intro j;fin_cases j;exact (real_ideal m).mem;exact m.empty;exact h)

theorem traces (m : ModelsZFC M) (h : Ideal M I) (d : WinningIdeal M I)
    (ia : α.toZFSet ∈ M) (b : Ω₀ ≤ α) (n : Next M α β) (s : EqualSize M α.toZFSet I) :
    Lists M β.toZFSet (traceFamily M I) := by
  obtain ⟨_,w,⟨f,g⟩,_⟩ := s
  apply compare_bound m h (traces_mem m.1 h.mem) (fun _ i => (in_space.mp (mem_sep.mp i).1).1)
    ia b n ⟨_,w,(isFunc_iff.mp f).2.1,g⟩
  intro B j C k
  obtain ⟨_,X,_,a,u,rfl⟩ := mem_sep.mp j
  obtain ⟨_,Y,_,c,v,rfl⟩ := mem_sep.mp k
  have p := duel_def (x := ∅) m.1 (reals_def m.1) (plain u) (plain v)
  have q := d _ (payoff_of_sub m.1 p.1 sep_subset) (unparam m.1 p)
  exact duel_settled h (fun _ i => (and_iff_left i).symm.trans mem_inter.symm)
    (fun _ i => (and_iff_left i).symm.trans mem_inter.symm) (real_ideal m.1) h.sub q

end
end V3Reflection
