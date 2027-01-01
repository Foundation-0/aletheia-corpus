import UniversalDet.CompanionRuns

/-!
# The two streams of the comparison game

The alphabet is X × H, where H consists of old sets of pairs (n,y).
The first component of each even move supplies an X-letter. The second
component of each odd move supplies any number of addressed Y-letters.
The empty set is a pass. The total output must be the graph of a play,
so conflicting messages or missing letters lose for the second player.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X H Y : Z}

def packets (D Y : Z) := (prod omegaZ Y).powerset ∩ D

theorem packets_in (m : ModelsZF D) (hy : Y ∈ D) : packets D Y ∈ D :=
  m.power _ (m.product m.omega_mem hy)

def move (a : Letter X) (b : Letter H) : Letter (prod X H) :=
  ⟨pair a.val b.val,pair_mem_prod.mpr ⟨a.property,b.property⟩⟩

def unpack (z : Letter (prod X H)) : Letter X × Letter H :=
  let k := mem_prod.mp z.property
  ⟨⟨k.choose,k.choose_spec.1⟩,⟨k.choose_spec.2.choose,k.choose_spec.2.choose_spec.1⟩⟩

theorem parts (z : Letter (prod X H)) : z.val = pair (unpack z).1.val (unpack z).2.val :=
  (mem_prod.mp z.property).choose_spec.2.choose_spec.2

theorem unpack_move (a : Letter X) (b : Letter H) : unpack (move a b) = (a,b) := by
  obtain ⟨p,q⟩ := pair_inj.mp (parts (move a b))
  exact Prod.ext (Subtype.ext p.symm) (Subtype.ext q.symm)

def pass (d : ModelsZF D) (Y : Z) : Letter (packets D Y) :=
  ⟨∅,mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => (notMem_empty _ k).elim),d.empty⟩⟩

def send (d : ModelsZF D) (hy : Y ∈ D) (n : ℕ) (y : Letter Y) : Letter (packets D Y) :=
  ⟨{pair (natZ n) y.val},mem_inter.mpr ⟨mem_powerset.mpr (by
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact pair_mem_prod.mpr ⟨natZ_in_omega n,y.property⟩),
    d.sing (d.ordered (natZ_mem d n) (d.trans _ hy y.property))⟩⟩

def feed (d : ModelsZF D) (X Y : Z) : Script X (prod X (packets D Y)) :=
  fun _ x => move x (pass d Y)

def reply (d : ModelsZF D) (hy : Y ∈ D) (x : Letter X) : Script Y (prod X (packets D Y)) :=
  fun n y => move x (send d hy n y)

theorem script_internal {B T : Z} (m : ModelsZF W) (hb : B ∈ W) (ht : T ∈ W)
    (s : Script B T) (a b : Z) (ha : a ∈ W) (h2 : b ∈ W) (f : Z → Z → Z → Z → Z → Z → Prop)
    (defn : ∀ {α : Type} (a b i x p u : α), Expressible (fun _ v => f (v a) (v b) (v i) (v x) (v p) (v u)))
    (eval : ∀ i (x : Letter B), ∀ u ∈ T,
      f a b (natZ i) x.val (pair (natZ i) x.val) u ↔ (s i x).val = u) : scriptZ s ∈ W := by
  let v := ![omegaZ,B,prod omegaZ B,T,a,b]
  let C := fun (_ : Z) (r : Option (Fin 6) → Z) =>
    ∃ i ∈ r (some 0), ∃ y ∈ r (some 1), ∃ p ∈ r (some 2), ∃ u ∈ r (some 3),
      r none = pair p u ∧ p = pair i y ∧ f (r (some 4)) (r (some 5)) i y p u
  have e : scriptZ s = (prod (prod omegaZ B) T).sep fun z => C W (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨⟨i,y⟩,rfl⟩ := mem_range.mp h
      have p := pair_mem_prod.mpr ⟨natZ_in_omega i,y.property⟩
      have u := (s i y).property
      exact ⟨pair_mem_prod.mpr ⟨p,u⟩,_,natZ_in_omega i,_,y.property,_,p,_,u,rfl,rfl,
        (eval i y _ u).mpr rfl⟩
    rintro ⟨_,i,hi,y,h,p,_,u,hu,k,rfl,b⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases (show i ∈ omegaZ from hi)
    change z = _ at k
    rw [k]
    exact (script_at s n ⟨y,h⟩ u).mpr ((eval n ⟨y,h⟩ _ hu).mp b)
  have code : Expressible C := by
    unfold C
    firstOrder
    apply defn
  rw [e]
  exact code.sep m (m.product (m.product m.omega_mem hb) ht) v (by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hb
    · exact m.product m.omega_mem hb
    · exact ht
    · exact ha
    · exact h2)

theorem feed_mem (m : ModelsZF W) (hx : X ∈ W) (hp : packets D Y ∈ W) (d : ModelsZF D) :
    scriptZ (feed d X Y) ∈ W := by
  apply script_internal m hx (m.product hx hp) _ _ _ m.empty m.empty
    (fun e _ _ x _ u => u = pair x e) (by intros;firstOrder)
  exact fun _ _ _ _ => eq_comm

theorem reply_mem (m : ModelsZF W) (hx : X ∈ W) (hp : packets D Y ∈ W)
    (sub : D ⊆ W) (d : ModelsZF D) (hy : Y ∈ D) (x : Letter X) :
    scriptZ (reply d hy x) ∈ W := by
  apply script_internal m (sub hy) (m.product hx hp) _ _ _ (m.trans _ hx x.property) hp
    (fun r t _ _ p u => ∃ b ∈ t, u = pair r b ∧ p ∈ b ∧ ∀ z ∈ b, z = p) (by intros;firstOrder)
  intro i y u _
  constructor
  · rintro ⟨b,_,rfl,h,f⟩
    have e : b = {pair (natZ i) y.val} := by
      ext z
      exact ⟨fun hz => mem_singleton.mpr (f _ hz),
        fun hz => (mem_singleton.mp hz).symm ▸ h⟩
    rw [e]
    rfl
  rintro rfl
  exact ⟨_,(send d hy i y).property,rfl,mem_singleton.mpr rfl,
    fun _ hz => mem_singleton.mp hz⟩

end
end UniversalDet.Companion
