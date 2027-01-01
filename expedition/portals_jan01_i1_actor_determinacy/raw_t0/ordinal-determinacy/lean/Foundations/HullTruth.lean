import Foundations.HullTables

/-! The hypothesis on the six operations is enough at every finite
arity, with no enumeration of formulas supplied from outside. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open OrdinalDefinition

theorem truth (m : ModelsZF M) (hx : X ∈ M) (s : H ⊆ M) (w : omegaZ ⊆ H)
    (d : Tables M X H) (φ : Form ι) (f : ι → ℕ) (n : ℕ) (u : ∀ i, f i < n) :
    ∃ A ∈ H, Construct.Truth M X ∅ φ f n A := by
  have t (n) := w (natZ_in_omega n)
  have z : (∅ : Z) ∈ H := by simpa [natZ] using t 0
  induction φ generalizing n with
  | eq i j =>
    obtain ⟨_,a,p⟩ := Construct.table (R := fun X i j p => Match X i j p Eq)
      m hx (by intro α x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    obtain ⟨_,b,h⟩ := d.eq _ (t n) _ (t (f i)) _ (t (f j)) ⟨_,table m a p,p⟩
    exact ⟨_,b,Construct.meaning m (s b) h fun _ _ l _ k => atom_iff l k i j Eq⟩
  | mem i j =>
    obtain ⟨_,a,p⟩ := Construct.table (R := fun X i j p => Match X i j p (· ∈ ·))
      m hx (by intro α x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    obtain ⟨_,b,h⟩ := d.mem _ (t n) _ (t (f i)) _ (t (f j)) ⟨_,table m a p,p⟩
    exact ⟨_,b,Construct.meaning m (s b) h fun _ _ l _ k => atom_iff l k i j (· ∈ ·)⟩
  | pred i =>
    obtain ⟨_,a,p⟩ := Construct.table (R := fun X i F p => ∃ x ∈ X, pair i x ∈ p ∧ x ∈ F)
      m hx (by intro α x i j p; firstOrder) (natZ_mem m (f i)) m.empty n
    obtain ⟨_,b,h⟩ := d.tag _ (t n) _ (t (f i)) _ z ⟨_,table m a p,p⟩
    exact ⟨_,b,Construct.tag_truth m (s b) i h⟩
  | neg φ ih =>
    obtain ⟨_,b,r⟩ := ih f n u
    obtain ⟨_,a,p⟩ := Construct.table (R := fun _ B _ p => p ∉ B)
      m hx (by intro α x i j p; firstOrder) (s b) (s b) n
    obtain ⟨_,k,h⟩ := d.neg _ (t n) _ b _ b ⟨_,table m a p,p⟩
    exact ⟨_,k,Construct.negation m (s k) r h⟩
  | conj φ ψ ih ik =>
    obtain ⟨_,b,r⟩ := ih f n u
    obtain ⟨_,c,y⟩ := ik f n u
    obtain ⟨_,a,p⟩ := Construct.table (R := fun _ B C p => p ∈ B ∧ p ∈ C)
      m hx (by intro α x i j p; firstOrder) (s b) (s c) n
    obtain ⟨_,k,h⟩ := d.conj _ (t n) _ b _ c ⟨_,table m a p,p⟩
    exact ⟨_,k,Construct.conjunction m (s k) r y h⟩
  | ex φ ih =>
    obtain ⟨_,b,r⟩ := ih (fun i => Option.elim i n f) (n+1)
      (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (u i))
    obtain ⟨_,a,p⟩ := Construct.table (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
      m hx (by intro α x i j p; firstOrder) (s b) (s b) n
    obtain ⟨_,k,h⟩ := d.ex _ (t n) _ b _ b ⟨_,table m a p,p⟩
    exact ⟨_,k,Construct.binder m hx (s k) (s b) r h⟩

end
end UniversalDet.Foundations.Hull
