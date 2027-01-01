import V3Reflection.Maps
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

open V3Main
local notation "F₀" => rounds Seat.first
local notation "S₀" => rounds Seat.second

def Flat (w K B R S p r : Z) := ∀ i ∈ w, ∀ u ∈ B, ∀ a ∈ K, ∀ b ∈ K, u = pair a b →
  (pair i u ∈ p ↔ ∃ j ∈ w, ∃ k ∈ w, pair i j ∈ R ∧ pair i k ∈ S ∧ pair j a ∈ r ∧ pair k b ∈ r)

def flatten (z : Play (Letter (prod K K))) : Play (Letter K) :=
  fun n => if n % 2 = 0 then (unpack (z (n/2))).1 else (unpack (z (n/2))).2

theorem flat (z : Play (Letter (prod K K))) (n : ℕ) :
    Flat W₀ K (prod K K) F₀ S₀ (posZ (prefixAt z n)) (posZ (prefixAt (flatten z) (2*n))) := by
  intro i t u _ a _ b _ l
  obtain ⟨i,rfl⟩ := omegaZ_cases t
  have x : flatten z (2*i) = (unpack (z i)).1 := by
    rw [flatten,ite_eq_left (by omega : 2*i % 2 = 0),show 2*i/2 = i by omega]
  have y : flatten z (2*i+1) = (unpack (z i)).2 := by
    rw [flatten,ite_eq_right (by omega : ¬(2*i+1)%2 = 0),show (2*i+1)/2 = i by omega]
  constructor
  · intro h
    obtain ⟨j,g,h⟩ := (Match.history_mem z n _).mp h
    obtain ⟨d,rfl⟩ := pair_inj.mp h
    obtain rfl := natZ_inj.mp d
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((parts (z i)).symm.trans l)
    refine ⟨_,natZ_in_omega _,_,natZ_in_omega _,(rounds_at .first i _).mpr rfl,
      (rounds_at .second i _).mpr rfl,?_,?_⟩
    · exact (Match.history_mem _ _ _).mpr ⟨2*i,by omega,by rw [x];rfl⟩
    exact (Match.history_mem _ _ _).mpr ⟨2*i+1,by omega,by rw [y];rfl⟩
  rintro ⟨j,_,k,_,d,e,p,q⟩
  obtain rfl := (rounds_at _ _ _).mp d
  obtain rfl := (rounds_at _ _ _).mp e
  obtain ⟨r,g,h⟩ := (Match.history_mem _ _ _).mp p
  obtain ⟨s,_,t⟩ := (Match.history_mem _ _ _).mp q
  obtain ⟨d,rfl⟩ := pair_inj.mp h
  obtain ⟨e,rfl⟩ := pair_inj.mp t
  obtain rfl := natZ_inj.mp d
  obtain rfl := natZ_inj.mp e
  change 2*i < 2*n at g
  change u = pair (flatten z (2*i)).val (flatten z (2*i+1)).val at l
  rw [x,y,← parts] at l
  exact (Match.history_mem _ _ _).mpr ⟨i,by omega,by rw [l]⟩

theorem restrict_pos (m : ModelsZF M) (k : K ∈ M)
    {z : Play (Letter K)} (q : ∀ j < n, (z j).val ∈ L) :
    posZ (prefixAt z n) ∈ Positions M L := by
  have e : posZ (prefixAt z n) ⊆ prod (natZ n) L := by
    intro u t
    obtain ⟨j,h,rfl⟩ := (Match.history_mem _ _ _).mp t
    exact pair_mem_prod.mpr ⟨natZ_lt.mpr h,q j h⟩
  have d := isFunc_iff.mp (Match.history z n)
  have i := position m k (prefixAt z n)
  apply mem_sep.mpr
  refine ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,(mem_inter.mp (mem_sep.mp i).1).2⟩,
    _,natZ_in_omega n,isFunc_iff.mpr ⟨e,d.2.1,?_⟩⟩
  · intro u t
    obtain ⟨j,h,rfl⟩ := (Match.history_mem _ _ _).mp t
    exact pair_mem_prod.mpr ⟨natZ_in_omega j,q j h⟩
  intro u t
  obtain ⟨a,_,h⟩ := d.2.2 _ t
  exact ⟨a,(pair_mem_prod.mp (e h)).2,h⟩

theorem pos_sub {T : Z} (i : p ∈ Positions T B) : p ⊆ prod W₀ B :=
  mem_powerset.mp (mem_inter.mp (mem_sep.mp i).1).1

theorem flat_unique (a : p ∈ Positions M (prod K K)) (b : q ∈ Positions M (prod K K))
    (c : Flat W₀ K (prod K K) F₀ S₀ p r) (d : Flat W₀ K (prod K K) F₀ S₀ q r) : p = q := by
  have e (x) (h : x ∈ prod W₀ (prod K K)) : x ∈ p ↔ x ∈ q := by
    obtain ⟨i,j,u,g,rfl⟩ := mem_prod.mp h
    obtain ⟨s,w,t,v,rfl⟩ := mem_prod.mp g
    exact (c _ j _ g _ w _ v rfl).trans (d _ j _ g _ w _ v rfl).symm
  ext x
  exact ⟨fun z => (e _ (pos_sub a z)).mp z,fun z => (e _ (pos_sub b z)).mpr z⟩

def Query (w K B R S P H o x y : Z) :=
  ∃ i ∈ w, ∃ r ∈ P, x = pair i r ∧ ∃ p ∈ H, Flat w K B R S p r ∧
    ∃ u ∈ B, ∃ a ∈ K, ∃ b ∈ K, pair p u ∈ o ∧ u = pair a b ∧
      ((i = natZ 0 ∧ y = a) ∨ (i ≠ natZ 0 ∧ y = b))

theorem request_code (w k b r s p h o x y : ι) :
    Expressible (fun _ v =>
      Query (v w) (v k) (v b) (v r) (v s) (v p) (v h) (v o) (v x) (v y)) := by
  unfold Query Flat
  firstOrder
  all_goals apply Referee.number_code

def requests (M K H : Z) :=
  filterPairs (prod (prod W₀ (Positions M K)) K)
    (Query W₀ K (prod K K) F₀ S₀ (Positions M K) (Positions M (prod K K)) H)

theorem requests_mem (m : ModelsZF M) (k : K ∈ M) (h : H ∈ M) : requests M K H ∈ M := by
  let w := fun j : Fin 8 => some (some (some j))
  have p := positions_in m k
  have b := m.product k k
  have env : InModel M ![W₀,K,prod K K,F₀,S₀,Positions M K,Positions M (prod K K),H] := by
    intro j;fin_cases j;exact m.omega_mem;exact k;exact b;exact rounds_mem m _;exact rounds_mem m _
    exact p;exact positions_in m b;exact h
  unfold requests
  exact Long.filter_in m (m.product (m.product m.omega_mem p) k)
    (request_code (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (some none) none)
    env (fun _ _ _ => Iff.rfl)

theorem requests_unique (u : UniqueValues H) : UniqueValues (requests M K H) := by
  intro x y z a b
  obtain ⟨_,i,_,r,_,g,p,t,c,_,_,v,_,w,_,e,rfl,f⟩ := pair_filterPairs.mp a
  obtain ⟨_,_,_,_,_,l,q,s,d,_,_,_,_,_,_,k,rfl,j⟩ := pair_filterPairs.mp b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (g.symm.trans l)
  obtain rfl := flat_unique t s c d
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (u e k)
  by_cases h : i = natZ 0 <;> simp [h] at f j <;> exact f.trans j.symm

theorem fill (m : ModelsZF M) (x : X ∈ M) (k : K ∈ M)
    (o : a ∈ K) (b : H ∈ M) (u : UniqueValues H) :
    ∃ F ∈ M, IsFunc X K F ∧ ∀ p ∈ X, ∀ y ∈ K, pair p y ∈ H → pair p y ∈ F := by
  let R := fun p y => pair p y ∈ H ∨ y = a ∧ ¬ ∃ v ∈ K, pair p v ∈ H
  let F := filterPairs (prod X K) R
  have e : F ∈ M := by
    let w := fun j : Fin 3 => some (some (some j))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 3) → Z) =>
      pair (v (some none)) (v none) ∈ v (w 0) ∨
        v none = v (w 1) ∧ ¬ ∃ z ∈ v (w 2), pair (v (some none)) z ∈ v (w 0)
    have c : Expressible P := by unfold P;firstOrder
    have r : InModel M ![H,a,K] := by intro j;fin_cases j;exact b;exact m.trans _ k o;exact k
    unfold F
    exact Long.filter_in m (m.product x k) c r (fun _ _ _ => Iff.rfl)
  refine ⟨_,e,isFunc_iff.mpr ⟨sep_subset,?_,?_⟩,fun _ i _ j h =>
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,.inl h⟩⟩
  · intro p y z h g
    obtain ⟨j,r⟩ := pair_filterPairs.mp h
    obtain ⟨l,t⟩ := pair_filterPairs.mp g
    rcases r with r|r <;> rcases t with t|t
    · exact u r t
    · exact (t.2 ⟨_,(pair_mem_prod.mp j).2,r⟩).elim
    · exact (r.2 ⟨_,(pair_mem_prod.mp l).2,t⟩).elim
    exact r.1.trans t.1.symm
  intro p j
  by_cases h : ∃ v ∈ K, pair p v ∈ H
  · obtain ⟨v,i,d⟩ := h
    exact ⟨_,i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,i⟩,.inl d⟩⟩
  exact ⟨_,o,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,o⟩,.inr ⟨rfl,h⟩⟩⟩

def Stays (L : Z) (σ : Strategy (Letter (prod K K))) :=
  ∀ z : Play (Letter (prod K K)), ∀ n, (∀ i < n, (z i).val ∈ prod L L) →
    (σ (prefixAt z n)).val ∈ prod L L

theorem stays_club (m : ModelsZF M) (k : K ∈ M) (w : W₀ ⊆ K)
    {σ : Strategy (Letter (prod K K))} (s : strategyZ σ ∈ M) :
    Club M K (fun L => Stays L σ) := by
  have p := positions_in m k
  obtain ⟨F,g,f,c⟩ := fill m (m.product m.omega_mem p) k (w (natZ_in_omega 0))
    (requests_mem m k s) (requests_unique (strategy_unique σ))
  refine ⟨_,g,f,?_⟩
  intro L _ h z n t
  let r := posZ (prefixAt (flatten z) (2*n))
  let q := σ (prefixAt z n)
  have e : r ∈ Positions M L := by
    apply restrict_pos m k
    intro j l
    have a := t (j/2) (by omega)
    rw [parts] at a
    obtain ⟨a,b⟩ := pair_mem_prod.mp a
    unfold flatten
    split
    · exact a
    exact b
  have d : r ∈ Positions M K := position m k _
  have l : ∀ i ∈ W₀, ∀ y ∈ K, ((i = natZ 0 ∧ y = (unpack q).1.val) ∨
      (i ≠ natZ 0 ∧ y = (unpack q).2.val)) → y ∈ L := by
    intro i j y b a
    apply h i j r e y b
    have x := pair_mem_prod.mpr ⟨j,d⟩
    apply c _ x _ b
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x,b⟩,_,j,_,d,rfl,_,
      position m (m.product k k) (prefixAt z n),flat z n,_,q.property,_,
      (unpack q).1.property,_,(unpack q).2.property,(strategyZ_at σ _ _).mpr rfl,parts q,a⟩
  change q.val ∈ _
  rw [parts]
  exact pair_mem_prod.mpr ⟨l _ (natZ_in_omega 0) _ (unpack q).1.property (.inl ⟨rfl,rfl⟩),
    l _ (natZ_in_omega 1) _ (unpack q).2.property (.inr ⟨by simp [natZ_inj],rfl⟩)⟩

end
end V3Reflection
