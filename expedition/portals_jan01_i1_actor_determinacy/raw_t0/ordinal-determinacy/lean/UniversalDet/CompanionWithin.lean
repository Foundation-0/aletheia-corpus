import UniversalDet.CompanionSeed

/-! Keeping a play within the supported moves ensures its first stream
and every unique output letter belong to the trace. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {W X Y H T a g F : Z}

def Within (a : Z) (x : Play (Letter X)) := ∀ n, (x n).val ∈ a

theorem leftSub (X a : Z) : X ∩ a ⊆ X := fun _ h => (mem_inter.mp h).1

def narrow {x : Play (Letter X)} (h : Within a x) : Play (Letter (X ∩ a)) :=
  fun n => ⟨(x n).val,mem_inter.mpr ⟨(x n).property,h n⟩⟩

def widenPlay (x : Play (Letter (X ∩ a))) : Play (Letter X) := incl (leftSub X a) ∘ x

theorem within_widen (x : Play (Letter (X ∩ a))) : Within a (widenPlay x) :=
  fun n => (mem_inter.mp (x n).property).2

theorem to_wide {x y : Play (Letter (X ∩ a))} {i : ℕ} :
    widenPlay x i = widenPlay y i ↔ x i = y i :=
  ⟨fun e => Subtype.ext (congrArg (fun z : Letter X => z.val) e),fun e => congrArg (incl (leftSub X a)) e⟩

theorem wide_seq {p : Z} (e : p ∈ sequences W (X ∩ a)) : p ∈ sequences W X := by
  obtain ⟨x,hx,rfl⟩ := as_play e
  exact all_sequences (widenPlay x) hx

theorem inside_play {x : Play (Letter X)} (h : playZ x ∈ sequences W (X ∩ a)) :
    Within a x := by
  obtain ⟨y,_,e⟩ := as_play h
  obtain rfl := playZ_injective (show playZ (widenPlay y) = playZ x from e)
  exact within_widen y

theorem reached (m : ModelsZF W) (ht : T ∈ W) {s : Strategy (Letter T)}
    (cl : Closes W omegaZ T (strategyZ s) g) {i : Seat} {z : Play (Letter T)}
    (fl : Follows i s z) (opp : ∀ n, (z (playerIndex (other i) n)).val ∈ g) :
    Within g z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases eq : turn n = i
    · have fn : IsFunc (natZ n) g (posZ (prefixAt z n)) := by
        refine ⟨?_,(Match.history z n).2⟩
        intro p h
        obtain ⟨j,hj,rfl⟩ := (Match.history_mem _ _ _).mp h
        exact pair_mem_prod.mpr ⟨natZ_lt.mpr hj,ih j hj⟩
      rw [fl n eq]
      exact cl _ (natZ_in_omega n) _ (posZ_internal m ht _) fn _ (s _).property
        ((strategyZ_at s _ _).mpr rfl)
    have e : turn n = other i := by cases i <;> cases h : turn n <;> simp_all [other]
    exact (turn_index e).symm ▸ opp (n/2)

theorem within_input {z : Play (Letter (prod X H))} (h : Within g z)
    (marks : Marks omegaZ X Y H a g) : Within a (input z) := by
  intro i
  let u := z (playerIndex .first i)
  have e : u.val ∈ g := h _
  rw [parts u] at e
  exact (marks _ (unpack u).1.property _ (unpack u).2.property e).1

theorem within_output {z : Play (Letter (prod X H))} (h : Within g z)
    (marks : Marks omegaZ X Y H a g) {y : Play (Letter Y)} (e : Sends z y) :
    Within a y := by
  intro n
  have p := pair_mem_prod.mpr ⟨natZ_in_omega n,(y n).property⟩
  obtain ⟨i,hi⟩ := (e _ p).mp ((at_nat _ _).mpr rfl)
  let u := z (playerIndex .second i)
  have k : u.val ∈ g := h _
  rw [parts u] at k
  refine (marks _ (unpack u).1.property _ (unpack u).2.property k).2 _
    (natZ_in_omega n) _ (y n).property hi ?_
  intro q hq r
  exact ((at_nat y n).mp ((e _ (pair_mem_prod.mpr ⟨natZ_in_omega n,hq⟩)).mpr ⟨i,r⟩)).symm

theorem narrow_maps (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (ha : a ∈ W)
    (fn : MapsIn W X Y F)
    (preserve : ∀ x : Play (Letter X), ∀ y : Play (Letter Y), pair (playZ x) (playZ y) ∈ F →
      Within a x → Within a y) :
    MapsIn W (X ∩ a) (Y ∩ a) (F ∩ prod (sequences W (X ∩ a)) (sequences W (Y ∩ a))) := by
  refine ⟨m.intersection fn.1 (m.product (sequences_in m (m.intersection hx ha))
    (sequences_in m (m.intersection hy ha))),fun _ h => (mem_inter.mp h).2,?_⟩
  intro p hp
  obtain ⟨x,hx',rfl⟩ := as_play hp
  obtain ⟨y,hy',e⟩ := fn.image (x := widenPlay x) hx'
  have k := preserve _ _ e (within_widen x)
  have v := all_sequences (narrow k) hy'
  refine ⟨_,mem_inter.mpr ⟨e,pair_mem_prod.mpr ⟨hp,v⟩⟩,?_⟩
  intro q hq
  exact (isFunc_iff.mp fn.2).2.1 (mem_inter.mp hq).1 e

end
end UniversalDet.Companion
