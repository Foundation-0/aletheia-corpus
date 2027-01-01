import Foundations.Tables

/-! Realization of every formula by an internal derivation. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet OrdinalDefinition Search.Code
variable {M X F : Z} {ι : Type}

theorem build (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (φ : Form ι) (f : ι → ℕ) (n : ℕ) (lt : ∀ i, f i < n) :
    ∃ A ∈ M, Derived M X F (natZ n) A ∧ Truth M X F φ f n A := by
  induction φ generalizing n with
  | eq i j =>
    obtain ⟨A,ha,t⟩ := table (R := fun X i j p => Match X i j p Eq)
      m hx (by intro ι x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    exact ⟨_,ha,atomic m (natZ_mem m _) ha (.inl ⟨_,natZ_lt.mpr (lt i),
      _,natZ_lt.mpr (lt j),.inl t⟩),meaning m ha t fun _ _ u _ k => atom_iff u k i j Eq⟩
  | mem i j =>
    obtain ⟨A,ha,t⟩ := table (R := fun X i j p => Match X i j p (· ∈ ·))
      m hx (by intro ι x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    exact ⟨_,ha,atomic m (natZ_mem m _) ha (.inl ⟨_,natZ_lt.mpr (lt i),
      _,natZ_lt.mpr (lt j),.inr t⟩),meaning m ha t fun _ _ u _ k => atom_iff u k i j (· ∈ ·)⟩
  | pred i =>
    obtain ⟨A,ha,t⟩ := table (R := fun X i F p => ∃ x ∈ X, pair i x ∈ p ∧ x ∈ F)
      m hx (by intro ι x i j p; firstOrder) (natZ_mem m (f i)) hf n
    exact ⟨_,ha,atomic m (natZ_mem m _) ha (.inr ⟨_,natZ_lt.mpr (lt i),t⟩),tag_truth m ha i t⟩
  | neg φ ih =>
    obtain ⟨B,hb,b,l⟩ := ih f n lt
    obtain ⟨A,ha,t⟩ := table (R := fun _ B _ p => p ∉ B)
      m hx (by intro ι x i j p; firstOrder) hb hb n
    exact ⟨_,ha,join m (natZ_mem m _) ha b b (fun _ _ u _ =>
      .inr (.inl ⟨_,hb,u,t⟩)),negation m ha l t⟩
  | conj φ ψ ih ih' =>
    obtain ⟨B,hb,b,l⟩ := ih f n lt
    obtain ⟨C,hc,c,r⟩ := ih' f n lt
    obtain ⟨A,ha,t⟩ := table (R := fun _ B C p => p ∈ B ∧ p ∈ C)
      m hx (by intro ι x i j p; firstOrder) hb hc n
    exact ⟨_,ha,join m (natZ_mem m _) ha b c (fun _ _ u v =>
      .inr (.inr (.inl ⟨_,hb,_,hc,u,v,t⟩))),conjunction m ha l r t⟩
  | ex φ ih =>
    obtain ⟨B,hb,b,l⟩ := ih (fun i => Option.elim i n f) (n+1)
      (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (lt i))
    obtain ⟨A,ha,t⟩ := table (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
      m hx (by intro ι x i j p; firstOrder) hb hb n
    exact ⟨_,ha,join m (natZ_mem m _) ha b b (fun _ _ u _ =>
      .inr (.inr (.inr ⟨_,natZ_mem m _,(succ_iff n _).mpr rfl,_,hb,u,t⟩))),binder m hx ha hb l t⟩

end
end UniversalDet.Foundations.Construct
