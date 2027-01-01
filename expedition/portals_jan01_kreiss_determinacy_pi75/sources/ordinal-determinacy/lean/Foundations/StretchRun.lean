import Foundations.StretchRequests

/-! Infinite legal runs and the ordinal obstruction. The visible tree
may have new branches in the extension. All requests used against a
given branch are constructed from individual ground sets. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}

def Challenge (K : Z) (i : ℕ) (v : Z) :=
  ∃ k I A, I ∈ K ∧ A ∈ K ∧ v = proposal i k I A

def Path (M K T E : Z) (x t : ℕ → Z) :=
  (∀ n, t n ∈ T) ∧ (∀ n, x n ∈ K) ∧ ∀ n, Edge M E (t n) (x n) (t (n+1))

structure Run (M K T E L t : Z) (x r v w : ℕ → Z) : Prop where
  start : ∃ I A, v 0 = proposal 0 0 I A ∧ Codes M omegaZ K (pair I A) (upper M K T E t)
  progress : ∀ n, ∃ i k I A, v (n+1) = proposal i k I A ∧ v n ∈ I
  answer : ∀ n i k I A, v n = proposal i k I A → w n ∈ A
  legal : ∀ i k, Challenge K i (v k) → ∀ n ≥ k, ∀ I ∈ K, ∀ A ∈ K,
    v n ∈ I → Level omegaZ I → A ⊆ I →
    Presents K omegaZ (w k) (pair (x i) (pair I A)) →
      pair (r (n+1)) (proposal (i+1) (k+1) I A) ∈ L

variable {positions letters states plays replies : ℕ → Z}

theorem Run.injective (h : Run M K T E L t letters states plays replies) :
    Function.Injective plays := by
  have c : StrictMono (fun i => (plays i).rank) := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨i,k,I,A,e,p⟩ := h.progress n
    rw [e]
    exact grows p
  exact fun _ _ e => c.injective (congrArg ZFSet.rank e)

def At (K T F : Z) (positions plays replies : ℕ → Z) (i k : ℕ) (α : Ord) :=
  Challenge K i (plays k) ∧ replies k ∈ K ∧ Below T K F (positions i) (replies k) α

theorem initial (d : System M K T E F) (i : positions 0 ∈ T)
    (h : Run M K T E L (positions 0) letters states plays replies) :
    At K T F positions plays replies 0 0 F.rank := by
  obtain ⟨I,A,e,c⟩ := h.start
  obtain ⟨p,y⟩ := member d.model d.cut d.large (d.up i) c (h.answer _ _ _ _ _ e)
  obtain ⟨_,r,_,s,u,_⟩ := c
  obtain ⟨rfl,rfl⟩ := pair_inj.mp u
  exact ⟨⟨_,_,_,r,s,e⟩,p,d.start y⟩

theorem advance (d : System M (rankIn M δ) T E F) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (p : Path M (rankIn M δ) T E letters positions)
    (h : Run M (rankIn M δ) T E L (positions 0) letters states plays replies)
    {i k : ℕ} (q : At (rankIn M δ) T F positions plays replies i k α) :
    ∃ β < α, ∃ R ∈ M, Machine.Cofinal M (rankIn M δ) R δ ∧
      (∀ n ≥ k, ∀ D ∈ M, ∀ a : Letter (rankIn M δ), pair D a.val ∈ R →
        plays n ∈ D → pair (states (n+1)) a.val ∈ L) ∧
      (∀ n > k, ∀ D ∈ M, pair D (plays n) ∈ R →
        At (rankIn M δ) T F positions plays replies (i+1) n β) := by
  obtain ⟨β,b,U,u,l,y,z⟩ := descent d unb sc (p.1 _) q.2.1 q.2.2 (p.1 _) (p.2.1 _) (p.2.2 i)
  refine ⟨β,b,_,requests_mem d.model d.cut d.large u (i+1) (k+1),
    cofinal_requests d.model unb sc u l _ _,?_,?_⟩
  · intro n g D _ a r v
    obtain ⟨A,j,e,w,c⟩ := request r
    have m := y _ (d.cut.ordered w j) c
    obtain ⟨_,_,_,_,t,level',f⟩ := c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    rw [e]
    exact h.legal i k q.1 n g _ w _ j v level' (fun _ r => f.2.1 _ r) m
  intro n _ D _ r
  obtain ⟨A,j,e,w,c⟩ := request r
  obtain ⟨a,g⟩ := member d.model d.cut d.large u c (h.answer _ _ _ _ _ e)
  exact ⟨⟨_,_,_,w,j,e⟩,a,z _ g⟩

end
end UniversalDet.Foundations.Stretch
