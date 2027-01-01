import SupportBase.Operations

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

open OrdinalDefinition
variable {Y J n i k M p : Z} {fixed : Bool} {r : Family D} {N : ℕ}

theorem Area.map (t : Area D J Y) (s : X ⊆ J)
    (hp : p ∈ D) (h : IsFunc (natZ N) X p) : p ∈ Y := by
  apply t.maps
  apply mem_powers.mpr
  refine ⟨hp,?_⟩
  intro z hz
  obtain ⟨i,e,y,u,rfl⟩ := mem_prod.mp (h.1 hz)
  obtain ⟨j,_,rfl⟩ := natZ_cases e
  exact pair_mem_prod.mpr ⟨natZ_in_omega j,s u⟩

theorem table_eq (m : ModelsZF D) {P : Z → Prop} (ha : A ∈ D) (hb : B ∈ D)
    (a : Table D n X A P) (b : Table D n X B P) : A = B := by
  ext z
  exact ⟨fun h => (b _ (m.trans _ ha h)).mpr ((a _ (m.trans _ ha h)).mp h),
    fun h => (a _ (m.trans _ hb h)).mpr ((b _ (m.trans _ hb h)).mp h)⟩

theorem table_result (m : ModelsZF D) (t : Area D J Y) (s : X ⊆ J)
    (h : A ∈ D) {P : Z → Prop} (v : Table D (natZ N) X A P) :
    A ∈ Y ∧ ∀ B ∈ D, Table D (natZ N) X B P → B = A := by
  refine ⟨t.tables (mem_powers.mpr ⟨h,?_⟩),fun _ b w => table_eq m b h w v⟩
  intro p k
  have hp := m.trans _ h k
  have e := ((v _ hp).mp k).1
  refine mem_powers.mpr ⟨hp,?_⟩
  intro z hz
  obtain ⟨i,hi,y,u,rfl⟩ := mem_prod.mp (e.1 hz)
  obtain ⟨j,_,rfl⟩ := natZ_cases hi
  exact pair_mem_prod.mpr ⟨natZ_in_omega j,s u⟩

theorem derived (m : ModelsZF D) (t : Area D J Y) (s : X ⊆ J)
    (o : Ops fixed r Y) (v : Seen fixed r Y X) (z : Seen fixed r Y F)
    (nats : ∀ j : ℕ, Seen fixed r Y (natZ j)) (ha : A ∈ D)
    (h : Derived D X F (natZ N) A) : Seen fixed r Y A := by
  obtain ⟨e,ne⟩ := o
  obtain ⟨q,b,w,u,j,l,_⟩ := ne
  obtain ⟨H,_,g,i,hi,p⟩ := h
  induction i using ZFSet.inductionOn generalizing N A with
  | _ i ih =>
    have prev : ∀ {k : ℕ} {B : Z}, B ∈ D → Prev H i (natZ k) B → Seen fixed r Y B := by
      rintro k B hb ⟨j,hj,d⟩
      exact ih j hj hb (m.trans _ hi hj) d
    rcases g i hi _ (natZ_mem m N) _ ha p with a|⟨_,hb,c,f⟩|⟨_,hb,_,hc,c,d,f⟩|⟨_,_,k,_,hb,c,f⟩
    · rcases a with ⟨_,a,_,a',k⟩|⟨_,a,k⟩
      · obtain ⟨i,_,rfl⟩ := natZ_cases a
        obtain ⟨j,_,rfl⟩ := natZ_cases a'
        rcases k with k|k
        · have b' := table_result m t s ha k
          exact get q (nats N) v (nats i) (nats j) b'.1 ⟨k,b'.2⟩
        have b' := table_result m t s ha k
        exact get b (nats N) v (nats i) (nats j) b'.1 ⟨k,b'.2⟩
      obtain ⟨i,_,rfl⟩ := natZ_cases a
      have b' := table_result m t s ha k
      exact get w (nats N) v (nats i) z b'.1 ⟨k,b'.2⟩
    · have b' := table_result m t s ha f
      exact get u (nats N) v (prev hb c) (prev hb c) b'.1 ⟨f,b'.2⟩
    · have b' := table_result m t s ha f
      exact get j (nats N) v (prev hb c) (prev hc d) b'.1 ⟨f,b'.2⟩
    obtain rfl := (succ_iff N _).mp k
    have b' := table_result m t s ha f
    exact get l (nats N) v (prev hb c) (prev hb c) b'.1 ⟨f,b'.2⟩

end
end VerificationMaster.Support
