import Foundations.TableBuild

/-! Soundness by foundation on the derivation index. A projection
binds precisely the last column, keeping all earlier columns fixed. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet OrdinalDefinition Search.Code
variable {M X F A : Z} {n : ℕ}

def lastVar (i : Fin (n+1)) : Option (Fin n) :=
  Fin.lastCases none (fun j => some j) i

theorem last_truth {φ : Form (Fin (n+1))} (t : Truth M X F φ Fin.val (n+1) A) :
    Truth M X F (Search.Code.rename lastVar φ) (fun i => Option.elim i n Fin.val) (n+1) A := by
  refine ⟨t.1,?_⟩
  intro p hp u v k
  rw [Search.Code.sat_rename]
  apply t.2 _ hp u
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply,lastVar,Fin.lastCases_last]
    exact k none
  | cast j =>
    simp only [Function.comp_apply,lastVar,Fin.lastCases_castSucc]
    exact k (some j)

theorem read (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M)
    (h : Derived M X F (natZ n) A) : ∃ φ : Form (Fin n), Truth M X F φ Fin.val n A := by
  obtain ⟨H,_,g,i,hi,e⟩ := h
  induction i using ZFSet.inductionOn generalizing n A with
  | _ i ih =>
    have prev : ∀ {k : ℕ} {B : Z}, B ∈ M → Prev H i (natZ k) B →
        ∃ φ : Form (Fin k), Truth M X F φ Fin.val k B := by
      rintro k B hb ⟨j,hj,d⟩
      exact ih j hj hb (m.trans _ hi hj) d
    rcases g i hi _ (natZ_mem m n) _ ha e with a|⟨_,hb,b,t⟩|⟨_,hb,_,hc,b,c,t⟩|⟨_,_,l,_,hb,b,t⟩
    · rcases a with ⟨j,hj,k,hk,t⟩|⟨j,hj,t⟩
      · obtain ⟨u,hu,rfl⟩ := natZ_cases hj
        obtain ⟨v,hv,rfl⟩ := natZ_cases hk
        let x : Fin n := ⟨u,hu⟩
        let y : Fin n := ⟨v,hv⟩
        rcases t with t|t
        · exact ⟨.eq x y,meaning m ha t fun _ _ l _ z => atom_iff l z x y Eq⟩
        exact ⟨.mem x y,meaning m ha t fun _ _ l _ z => atom_iff l z x y (· ∈ ·)⟩
      obtain ⟨u,hu,rfl⟩ := natZ_cases hj
      exact ⟨_,tag_truth (f := Fin.val) m ha (⟨u,hu⟩ : Fin n) t⟩
    · obtain ⟨_,r⟩ := prev hb b
      exact ⟨_,negation m ha r t⟩
    · obtain ⟨_,r⟩ := prev hb b
      obtain ⟨_,s⟩ := prev hc c
      exact ⟨_,conjunction m ha r s t⟩
    obtain rfl := (succ_iff n _).mp l
    obtain ⟨_,r⟩ := prev hb b
    exact ⟨_,binder m hx ha hb (last_truth r) t⟩

end
end UniversalDet.Foundations.Construct
