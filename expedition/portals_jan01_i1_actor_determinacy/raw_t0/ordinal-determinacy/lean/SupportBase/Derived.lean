import SupportBase.Named

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}

def Includes (R : Z → Prop) := ∀ x : Z, x.IsOrdinal → R x

theorem number (m : ModelsZF D) (h : Includes R) (n : ℕ) : Named D R (natZ n) :=
  atom (natZ_mem m n) (h _ (isOrdinal_toZFSet _))

theorem inferOp {G : Operation} (m : ModelsZF D) (code : OrdinalDefinition.Code G)
    (ha : Named D R a) (hb : Named D R b) (hc : Named D R c) (hd : Named D R d)
    (hx : x ∈ D) (ok : OrdinalDefinition.only G D a b c d x) : Named D R x :=
  Names.apply_four m code ha hb hc hd hx fun _ hy => ⟨ok.2 _ hy,fun e => e.symm ▸ ok.1⟩

theorem table_result_od (m : ModelsZF D) (h : A ∈ D) {P : Z → Prop}
    (v : Table D n X A P) : ∀ B ∈ D, Table D n X B P → B = A :=
  fun _ b w => table_eq m b h w v

theorem derived_named (m : ModelsZF D) (v : Named D R X) (z : Named D R F)
    (nats : ∀ j : ℕ, Named D R (natZ j)) (ha : A ∈ D)
    (h : Derived D X F (natZ N) A) : Named D R A := by
  obtain ⟨H,_,g,i,hi,p⟩ := h
  induction i using ZFSet.inductionOn generalizing N A with
  | _ i ih =>
    have prev : ∀ {k : ℕ} {B : Z}, B ∈ D → Prev H i (natZ k) B → Named D R B := by
      rintro k B hb ⟨j,hj,d⟩
      exact ih j hj hb (m.trans _ hi hj) d
    rcases g i hi _ (natZ_mem m N) _ ha p with a|⟨_,hb,c,f⟩|⟨_,hb,_,hc,c,d,f⟩|⟨_,_,k,_,hb,c,f⟩
    · rcases a with ⟨_,a,_,a',k⟩|⟨_,a,k⟩
      · obtain ⟨i,_,rfl⟩ := natZ_cases a
        obtain ⟨j,_,rfl⟩ := natZ_cases a'
        rcases k with k|k
        · have b' := table_result_od m ha k
          exact inferOp m code_eq (nats N) v (nats i) (nats j) ha ⟨k,b'⟩
        have b' := table_result_od m ha k
        exact inferOp m code_mem (nats N) v (nats i) (nats j) ha ⟨k,b'⟩
      obtain ⟨i,_,rfl⟩ := natZ_cases a
      have b' := table_result_od m ha k
      exact inferOp m Support.tag_code (nats N) v (nats i) z ha ⟨k,b'⟩
    · have b' := table_result_od m ha f
      exact inferOp m code_neg (nats N) v (prev hb c) (prev hb c) ha ⟨f,b'⟩
    · have b' := table_result_od m ha f
      exact inferOp m code_both (nats N) v (prev hb c) (prev hc d) ha ⟨f,b'⟩
    obtain rfl := (succ_iff N _).mp k
    have b' := table_result_od m ha f
    exact inferOp m code_some (nats N) v (prev hb c) (prev hb c) ha ⟨f,b'⟩

end Names
end
end VerificationMaster.Support
