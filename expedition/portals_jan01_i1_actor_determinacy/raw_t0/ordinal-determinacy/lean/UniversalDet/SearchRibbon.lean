import UniversalDet.SearchVertex

/-! Decoding a chain of synchronized vertices, with all three resulting
plays internal. -/
namespace UniversalDet.Search.Code.Foundation
noncomputable section
open ZFSet Descriptive
local notation "P₂" => ZFSet.pair
variable {M J X Ω S : Z}

theorem union_initial (x : Play (El X)) (z : Z) :
    z ∈ playZ x ↔ ∃ n, z ∈ initial x n := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := mem_range.mp h
    refine ⟨i+1,?_⟩
    have h : i < (prefixAt x (i+1)).length := by rw [prefix_length]; omega
    simpa only [initial,prefixAt,List.getElem_ofFn] using posZ_at _ _ h
  · rintro ⟨n,h⟩
    exact initial_sub _ _ h

theorem thread (g : ℕ → Z) (fn : ∀ n, IsFunc (natZ n) X (g n))
    (inc : ∀ n, g n ⊆ g (n+1)) :
    ∃ x : Play (El X), ∀ n, initial x n = g n := by
  have get (n) : ∃ y : El X, P₂ (natZ n) y.val ∈ g (n+1) := by
    obtain ⟨y,hy,_⟩ := (fn (n+1)).2 _ (natZ_lt.mpr (Nat.lt_succ_self _))
    exact ⟨⟨y,(pair_mem_prod.mp ((fn _).1 hy)).2⟩,hy⟩
  let x : Play (El X) := fun i => (get i).choose
  have hit (n i : ℕ) (hi : i < n) : P₂ (natZ i) (x i).val ∈ g n := by
    induction n, hi using Nat.le_induction with
    | base => exact (get _).choose_spec
    | succ n _ ih => exact inc n ih
  refine ⟨x,fun n => (cut_play _ _).mp ⟨fn n,?_⟩⟩
  intro z hz
  obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp ((fn n).1 hz)
  obtain ⟨j,hj,rfl⟩ := natZ_cases hi
  exact (at_nat x j).mpr (((fn _).2 _ hi).unique (hit n j hj) hz)

theorem decode_chain (f : Play (El S))
    (step : ∀ n, Edge M X Ω J (f n).val (f (n+1)).val)
    (start : ∃ x u v, (f 0).val = mark (natZ 0) x u v) :
    ∃ (x : Play (El X)) (u v : Play (El Ω)), (∀ n, (f n).val = ribbon x u v n) ∧
      ∀ a ∈ J, playZ x ⊆ a := by
  have indices (n) : ∃ s t p, Point M X Ω J (f n).val (natZ n) s t p := by
    induction n with
    | zero =>
      obtain ⟨x,u,v,e⟩ := start
      obtain ⟨_,_,_,_,s,_,t,_,p,_,_,_,_,_,_,_,h,_⟩ := step 0
      have hi := (mark_inj.mp ((point_eq h).symm.trans e)).1
      rw [← hi]
      exact ⟨_,_,_,h⟩
    | succ n ih =>
      obtain ⟨s,t,p,h⟩ := ih
      obtain ⟨i,_,j,_,_,_,_,_,_,_,_,_,_,_,_,_,l,r,hj,_⟩ := step n
      obtain rfl := (mark_inj.mp ((point_eq l).symm.trans (point_eq h))).1
      obtain rfl := (succ_iff _ _).mp hj
      exact ⟨_,_,_,r⟩
  choose s t p h using indices
  have inc (n) : s n ⊆ s (n+1) ∧ t n ⊆ t (n+1) ∧ p n ⊆ p (n+1) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,r,_,a,b,c⟩ := step n
    obtain ⟨rfl,rfl,rfl,rfl⟩ := mark_inj.mp ((point_eq l).symm.trans (point_eq (h n)))
    obtain ⟨rfl,rfl,rfl,rfl⟩ := mark_inj.mp ((point_eq r).symm.trans (point_eq (h (n+1))))
    exact ⟨fun {_} => a _,fun {_} => b _,fun {_} => c _⟩
  obtain ⟨x,hx⟩ := thread s (fun n => (h n).1) (fun n => (inc n).1)
  obtain ⟨u,hu⟩ := thread t (fun n => (h n).2.1) (fun n => (inc n).2.1)
  obtain ⟨v,hv⟩ := thread p (fun n => (h n).2.2.1) (fun n => (inc n).2.2)
  refine ⟨x,u,v,?_,?_⟩
  · intro n
    rw [ribbon,hx,hu,hv]
    exact point_eq (h n)
  · intro a ha z hz
    obtain ⟨n,k⟩ := (union_initial x z).mp hz
    rw [hx] at k
    exact (h n).2.2.2.1 a ha z k

def spot (i : Fin 3) (x u v : Z) := if i = 0 then x else if i = 1 then u else v

def SpotTest (i : Fin 3) (M : Z) (w : Option (Fin 2) → Z) :=
  ∃ n ∈ w (some 0), ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M, ∃ y ∈ M, ∃ x ∈ M, ∃ u ∈ M, ∃ v ∈ M,
    b = P₂ x u ∧ c = P₂ x v ∧ d = P₂ b c ∧ y = P₂ n d ∧ P₂ n y ∈ w (some 1) ∧
      w none ∈ spot i x u v

set_option maxHeartbeats 1200000 in
theorem spot_expressible (i : Fin 3) : Expressible (SpotTest i) := by
  fin_cases i <;> firstOrder

theorem spot_iff (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M) (f : Play (El S))
    (x : Play (El X)) (u v : Play (El Ω)) (h : ∀ n, (f n).val = ribbon x u v n)
    (i : Fin 3) (z : Z) :
    SpotTest i M (bindVar z ![omegaZ,playZ f]) ↔
      ∃ n, z ∈ spot i (initial x n) (initial u n) (initial v n) := by
  constructor
  · rintro ⟨k,hk,b,_,c,_,d,_,y,_,a,_,t,_,p,_,rfl,rfl,rfl,rfl,entry,hz⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hk
    have eq := (at_nat f n).mp entry
    obtain ⟨_,rfl,rfl,rfl⟩ := mark_inj.mp ((h n).symm.trans eq)
    exact ⟨n,hz⟩
  · rintro ⟨n,hz⟩
    have a := initial_in m hx x n
    have t := initial_in m ho u n
    have p := initial_in m ho v n
    have b := m.ordered a t
    have c := m.ordered a p
    have d := m.ordered b c
    exact ⟨_,natZ_in_omega n,_,b,_,c,_,d,_,m.ordered (natZ_mem m n) d,
      _,a,_,t,_,p,rfl,rfl,rfl,rfl,(at_nat _ _).mpr (h n),hz⟩

theorem old_ribbon (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M) (f : Play (El S))
    (hf : old M f) (x : Play (El X)) (u v : Play (El Ω))
    (h : ∀ n, (f n).val = ribbon x u v n) :
    old M x ∧ old M u ∧ old M v := by
  have one {D : Z} (hd : D ∈ M) (a : Play (El D)) (i : Fin 3)
      (spec : ∀ n, initial a n = spot i (initial x n) (initial u n) (initial v n)) :
      old M a := by
    let w := ![omegaZ,playZ f]
    have hw : InModel M w := by intro j; fin_cases j; exact m.omega_mem; exact hf
    have eq : playZ a = (prod omegaZ D).sep (fun z => SpotTest i M (bindVar z w)) := by
      ext z
      rw [mem_sep,spot_iff m hx ho f x u v h i]
      constructor
      · intro hz
        exact ⟨(play_isFunc a).1 hz,by simpa only [spec] using (union_initial a z).mp hz⟩
      · intro hz
        exact (union_initial a z).mpr (by simpa only [spec] using hz.2)
    change playZ a ∈ M
    rw [eq]
    exact (spot_expressible i).sep m (m.product m.omega_mem hd) w hw
  exact ⟨one hx x 0 (fun _ => rfl),one ho u 1 (fun _ => rfl),one ho v 2 (fun _ => rfl)⟩

end
end UniversalDet.Search.Code.Foundation
