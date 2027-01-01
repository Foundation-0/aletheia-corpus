import Foundations.StretchAvoid

/-! A record in the reachability game stores a challenge, the small
response to it and the visible letter. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def record (v w x : Z) := pair v (pair w x)

def Record (K v w x z : Z) := ∃ y ∈ K, y = pair w x ∧ z = pair v y

def Tag (K i k u v : Z) := ∃ t ∈ K, t = pair i k ∧ v = pair t u

def Entry (K p i v w x : Z) := ∃ z ∈ K, pair i z ∈ p ∧ Record K v w x z

theorem record_mem (d : ModelsZF K) (a : v ∈ K) (b : w ∈ K) (c : x ∈ K) :
    record v w x ∈ K :=
  d.ordered a (d.ordered b c)

theorem record_iff (d : ModelsZF K) (b : w ∈ K) (c : x ∈ K) :
    Record K v w x z ↔ z = record v w x :=
  ⟨fun ⟨_,_,e,t⟩ => by rw [e] at t; exact t,
    fun t => ⟨_,d.ordered b c,rfl,t⟩⟩

theorem tag_iff (d : ModelsZF K) {i k : ℕ} :
    Tag K (natZ i) (natZ k) (pair I A) v ↔ v = proposal i k I A :=
  ⟨fun ⟨_,_,e,t⟩ => by rw [e] at t; exact t,
    fun t => ⟨_,d.ordered (natZ_mem d i) (natZ_mem d k),rfl,t⟩⟩

theorem entry_iff (d : ModelsZF K) (a : v ∈ K) (b : w ∈ K) (c : x ∈ K) :
    Entry K p y v w x ↔ pair y (record v w x) ∈ p := by
  constructor
  · rintro ⟨_,_,e,r⟩
    rwa [← (record_iff d b c).mp r]
  exact fun h => ⟨_,record_mem d a b c,h,(record_iff d b c).mpr rfl⟩

theorem proposal_eq {i k l n : ℕ} (e : proposal i k I A = proposal l n J B) :
    i = l ∧ k = n ∧ I = J ∧ A = B := by
  obtain ⟨r,s⟩ := pair_inj.mp e
  exact ⟨natZ_inj.mp (pair_inj.mp r).1,natZ_inj.mp (pair_inj.mp r).2,pair_inj.mp s⟩

def Response (K v w : Z) :=
  ∃ t ∈ K, ∃ u ∈ K, ∃ I ∈ K, ∃ A ∈ K, v = pair t u ∧ u = pair I A ∧ w ∈ A

theorem response_iff (d : ModelsZF K) (i k : ℕ) (h : I ∈ K) (a : A ∈ K) :
    Response K (proposal i k I A) w ↔ w ∈ A := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,e,f,g⟩
    obtain ⟨_,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact g
  exact fun g => ⟨_,d.ordered (natZ_mem d _) (natZ_mem d _),_,d.ordered h a,_,h,_,a,rfl,rfl,g⟩

theorem member_of_entry (h : Level omegaZ I) (g : p ⊆ I) (e : Entry K p y v w x) :
    v ∈ I ∧ w ∈ I ∧ x ∈ I := by
  obtain ⟨_,_,r,_,_,rfl,rfl⟩ := e
  have q := snd_in h.trans (g r)
  have u := snd_in h.trans q
  exact ⟨fst_in h.trans q,fst_in h.trans u,snd_in h.trans u⟩

end
end UniversalDet.Foundations.Auxiliary
