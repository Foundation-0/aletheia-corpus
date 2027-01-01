import Boundary.Decoder
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace Machine
variable {f g : ℕ →. ℕ}
open Classical

theorem zero : Encodes (compute D x (natZ 0) F G) (fun _ => 0) := by
  intro i j
  simp [check_rule,Rule,natZ_inj]
  exact Part.mem_some_iff.symm

theorem succ : Encodes (compute D x (natZ 1) F G) Nat.succ := by
  intro i j
  simp [check_rule,Rule,← natZ_step,natZ_inj]

theorem left (m : ModelsZF D) :
    Encodes (compute D x (natZ 2) F G) (fun i => (Nat.unpair i).1) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,num_eq m]
  exact ⟨by rintro ⟨k,rfl⟩; simp,by rintro rfl; exact ⟨_,Nat.pair_unpair _⟩⟩

theorem right (m : ModelsZF D) :
    Encodes (compute D x (natZ 3) F G) (fun i => (Nat.unpair i).2) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,num_eq m]
  exact ⟨by rintro ⟨k,rfl⟩; simp,by rintro rfl; exact ⟨_,Nat.pair_unpair _⟩⟩

theorem read : Encodes (compute D x (natZ 4) F G) (oracle x) := by
  intro i j
  by_cases h : natZ i ∈ x <;> simp [check_rule,Rule,natZ_inj,oracle,bit,h]

theorem paired (m : ModelsZF D) (p : Encodes F f) (q : Encodes G g) :
    Encodes (compute D x (natZ 5) F G) (fun n => Nat.pair <$> f n <*> g n) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,num_eq m,p _ _,q _ _]
  change _ ↔ j ∈ Part.bind (Part.map Nat.pair (f i)) (fun r => Part.map r (g i))
  rw [Part.mem_bind_iff]
  simp only [Part.mem_map_iff]
  constructor
  · rintro ⟨a,h,b,k,e⟩
    exact ⟨_,⟨_,h,rfl⟩,_,k,e⟩
  · rintro ⟨_,⟨a,h,rfl⟩,b,k,e⟩
    exact ⟨_,h,_,k,e⟩

theorem composed (p : Encodes F f) (q : Encodes G g) :
    Encodes (compute D x (natZ 6) F G) (fun n => g n >>= f) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,p _ _,q _ _]
  exact Part.mem_bind_iff.symm

theorem primitive (m : ModelsZF D) (p : Encodes F f) (q : Encodes G g) :
    Encodes (compute D x (natZ 7) F G)
      (fun i => recurse f g (Nat.unpair i).1 (Nat.unpair i).2) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,num_eq m,trail_iff m p q]
  exact ⟨by rintro ⟨a,b,rfl,h⟩; simpa using h,
    fun h => ⟨_,_,Nat.pair_unpair _,h⟩⟩

def mu (f : ℕ →. ℕ) := fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

theorem find (m : ModelsZF D) (p : Encodes F f) :
    Encodes (compute D x (natZ 8) F G) (mu f) := by
  intro i j
  simp [check_rule,Rule,natZ_inj,exists_nat,num_eq m,p _ _,all_lt,mu]
  refine Iff.trans ?_ (Nat.mem_rfind (n := j) (p := fun n => Part.map (fun k => decide (k = 0)) (f (Nat.pair i n)))).symm
  simp [Part.mem_map_iff]

end Machine


end
end UniversalDet.Boundary

