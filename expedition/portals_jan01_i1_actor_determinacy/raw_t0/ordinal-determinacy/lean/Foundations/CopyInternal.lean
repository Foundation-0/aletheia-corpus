import Foundations.CopyTransport

/-! The model and graph operations used in the copying argument. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

theorem trans (e : Elementary (fun _ => False) Q R j)
    (q : Q.IsTransitive) (r : R.IsTransitive) (x : X ∈ Q) :
    X.IsTransitive ↔ (j X).IsTransitive := by
  have c : Expressible (fun _ (v : Fin 1 → Z) => ∀ a ∈ v 0, ∀ b ∈ a, b ∈ v 0) := by firstOrder
  have t := c.transfer e q r (fun _ => X) (fun _ => x)
  exact ⟨fun h _ i _ l => t.mp (fun _ a _ b => h _ a b) _ i _ l,
    fun h _ i _ l => t.mpr (fun _ a _ b => h _ a b) _ i _ l⟩

theorem up (e : Elementary (fun _ => False) Q R j) (q : ModelsZFC Q)
    (r : R.IsTransitive) : ModelsZFC R :=
  let z := e.zf_up q.1 r ((omega e q.1 r) ▸ e.maps q.1.omega_mem)
  ⟨z,(e.choice q.1 z).mp q.2⟩

theorem up_inner (e : Elementary (fun _ => False) Q R j)
    (q : Q.IsTransitive) (r : R.IsTransitive) (x : X ∈ Q) (h : ModelsZFC X) :
    ModelsZFC (j X) := up (restriction e q r x) h ((trans e q r x).mp h.1.trans)

theorem compose (e : Elementary (fun _ => False) Q R j)
    (f : Elementary (fun _ => False) R S k) : Elementary (fun _ => False) Q S (k ∘ j) :=
  ⟨fun _ a => f.maps (e.maps a),fun _ _ _ h =>
    (e.2 _ _ _ h).trans (f.2 _ _ _ fun i => e.maps (h i))⟩

theorem graph_comp (m : ModelsZF M) (q : Q ∈ M) (r : R ∈ M) (s : S ∈ M)
    (e : Elementary (fun _ => False) Q R j) (f : Elementary (fun _ => False) R S k)
    (g : graphOn Q j ∈ M) (l : graphOn R k ∈ M) : graphOn Q (k ∘ j) ∈ M := by
  let T : Forcing.Binary (Fin 3) := fun _ v x z =>
    ∃ y ∈ v 0, pair x y ∈ v 1 ∧ pair y z ∈ v 2
  have c : Definable T := by intro β v x z; unfold T; firstOrder
  have a : graphOn Q (k ∘ j) = Tower.relation T M ![R,graphOn Q j,graphOn R k] Q S := by
    ext z
    constructor
    · intro b
      obtain ⟨_,i,rfl⟩ := mem_graphOn.mp b
      exact relation_iff.mpr ⟨i,f.maps (e.maps i),_,e.maps i,
        pair_graphOn.mpr ⟨i,rfl⟩,pair_graphOn.mpr ⟨e.maps i,rfl⟩⟩
    intro b
    obtain ⟨_,i,_,_,rfl,_,_,u,v⟩ := (mem_sep.mp b).2
    obtain rfl := (pair_graphOn.mp u).2
    exact pair_graphOn.mpr ⟨i,(pair_graphOn.mp v).2⟩
  rw [a]
  exact relation_mem m c (by intro i; fin_cases i; exact r; exact g; exact l) q s

theorem congr (e : Elementary (fun _ => False) Q R j)
    (h : ∀ a ∈ Q, j a = k a) : Elementary (fun _ => False) Q R k := by
  refine ⟨fun _ i => h _ i ▸ e.maps i,?_⟩
  intro n p v l
  rw [← show j ∘ v = k ∘ v from funext fun i => h _ (l i)]
  exact e.2 _ _ _ l

theorem graph_eq (h : ∀ a ∈ Q, j a = k a) : graphOn Q j = graphOn Q k := by
  ext z
  rw [mem_graphOn,mem_graphOn]
  exact exists_congr fun a => and_congr_right fun b => by rw [h a b]

end
end UniversalDet.Foundations.Copy
