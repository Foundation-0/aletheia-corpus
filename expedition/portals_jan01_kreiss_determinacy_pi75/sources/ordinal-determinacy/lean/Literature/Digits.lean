import Literature.Replies
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

def side (r : Seat) (x : Z) :=
  omegaZ.sep fun i => ∃ j ∈ omegaZ, pair i j ∈ rounds r ∧ ev x j = natZ 1

theorem side_fn (m : ModelsZF D) (r : Seat) : Fn D (side r) := by
  have o := m.omega_mem
  have a := Companion.rounds_mem m r
  have l := natZ_mem m 1
  unfold side
  model

theorem side_real (m : ModelsZF D) (r : Seat) (h : x ∈ D) : side r x ∈ Cantor D :=
  mem_powers.mpr ⟨(side_fn m r).val h,sep_subset⟩

theorem side_nat (r : Seat) (n : ℕ) : natZ n ∈ side r x ↔ ev x (natZ (playerIndex r n)) = natZ 1 := by
  rw [side,mem_sep,and_iff_right (natZ_in_omega _)]
  simp_rw [rounds_at]
  exact ⟨by rintro ⟨_,_,rfl,h⟩; exact h,fun e => ⟨_,natZ_in_omega _,rfl,e⟩⟩

theorem side_cont (r : Seat) : Continuous (D := D) X (side r) := by
  intro p _ y _ ap i h
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  exact (ap _ (natZ_in_omega (playerIndex r n))).mono fun x e => by rw [side_nat,side_nat,e]

theorem written (m : ModelsZF D) (h : x ∈ Cantor D) {r : Seat} {q : PlayNat}
    (e : Follows r (send D x) q) : side r (playZ q) = x := by
  ext i
  by_cases l : i ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases l
    have t : playerIndex r n / 2 = n := by cases r <;> simp [playerIndex]; omega
    rw [side_nat,at_play,e _ (player_turn _ _),← val_spec,natZ_inj,send_val m h,Search.prefix_length,t]
    simp [bit]
  exact iff_of_false (fun a => l (mem_sep.mp a).1) (fun a => l ((mem_powers.mp h).2 a))

def col (D i x : Z) := omegaZ.sep fun j => num D i j ∈ x

theorem col_fn (m : ModelsZF D) (hi : i ∈ D) : Fn D (col D i) := by
  have w := m.omega_mem
  have t := table_mem m
  unfold col num
  model

theorem unjoin (m : ModelsZF D) (hi : i ∈ omegaZ) (h : ev F i ∈ Cantor D) :
    col D i (joinReal D F) = ev F i := by
  ext j
  constructor
  · intro r
    obtain ⟨l,v⟩ := mem_sep.mp r
    obtain ⟨_,a,ha,b,hb,e,g⟩ := mem_sep.mp v
    obtain ⟨rfl,rfl⟩ := (num_inj m ha hb hi l).mp e
    exact g
  intro r
  have l := (mem_powers.mp h).2 r
  exact mem_sep.mpr ⟨l,mem_sep.mpr ⟨num_mem m hi l,_,hi,_,l,rfl,r⟩⟩

def out (D : Z) (r : Seat) (i x : Z) := col D i (side r x)

theorem out_fn (m : ModelsZF D) (r : Seat) (hi : i ∈ D) : Fn D (out D r i) :=
  (col_fn m hi).use (side_fn m r)

theorem out_cont (m : ModelsZF D) (r : Seat) (hi : i ∈ omegaZ) :
    Continuous (D := D) X (out D r i) := by
  intro p h y b ap j l
  apply (side_cont r p h y b ap _ (num_mem m hi l)).mono
  intro x t
  simp only [out,col,mem_sep,l,and_iff_right,t]

theorem against_one (m : ModelsZF D) (h : x ∈ Cantor D) {σ : Strat} (s : strategyZ σ ∈ D) :
    ∃ q ∈ replies D .first σ, side .second q = x :=
  ⟨_,(follows m (Match.internal m m.omega_mem s (send_old m h))).mpr (against_first _ _),
    written m h (against_second _ _)⟩

theorem against_two (m : ModelsZF D) (h : x ∈ Cantor D) {σ : Strat} (s : strategyZ σ ∈ D) :
    ∃ q ∈ replies D .second σ, side .first q = x :=
  ⟨_,(follows m (Match.internal m m.omega_mem (send_old m h) s)).mpr (against_second _ _),
    written m h (against_first _ _)⟩

theorem determines (m : ModelsZF D) (ad : AD D) {P : Z → Prop} (a : Pred D P) :
    (∃ σ : Strat, strategyZ σ ∈ D ∧ ∀ x ∈ replies D .first σ, P x) ∨
    (∃ σ : Strat, strategyZ σ ∈ D ∧ ∀ x ∈ replies D .second σ, ¬ P x) := by
  have legal : IsPayoff D omegaZ ((sequences D omegaZ).sep P) :=
    ⟨Rel.sep m (sequences_in m m.omega_mem) a,fun _ e => isFunc_iff_play.mp (play_fn (mem_sep.mp e).1)⟩
  rcases ad _ legal with ⟨σ,b,h⟩|⟨σ,b,h⟩
  · left
    refine ⟨σ,b,fun x r => ?_⟩
    obtain ⟨q,e,f,rfl⟩ := follow_play m r
    exact (mem_sep.mp (h q e f)).2
  right
  refine ⟨σ,b,fun x r t => ?_⟩
  obtain ⟨q,e,f,rfl⟩ := follow_play m r
  exact h q e f (mem_sep.mpr ⟨seq r,t⟩)

end Game

end
end UniversalDet.Literature
