import Foundations.StretchFactor

/-! A low code consists of a transitive set I and a subset A of I.
The elementary map certifying it is not part of the small code. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {w u v p q : Z}

def Level (w I : Z) :=
  w ∈ I ∧ (∀ x ∈ I, ∀ y ∈ x, y ∈ I) ∧ ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ I

theorem Level.trans (h : Level w I) : I.IsTransitive := fun _ r _ s => h.2.1 _ r _ s

theorem level (m : ModelsZF M) : Level omegaZ M :=
  ⟨m.omega_mem,fun _ i _ l => m.trans _ i l,fun _ i _ l => m.ordered i l⟩

theorem level_code (w i : ι) : Expressible (fun _ v => Level (v w) (v i)) := by
  unfold Level
  firstOrder

def Codes (M w K u B : Z) :=
  ∃ I ∈ K, ∃ A ∈ K, u = pair I A ∧ Level w I ∧ Maps M w I A K B

theorem codes_code (w k u b : ι) :
    Expressible (fun M v => Codes M (v w) (v k) (v u) (v b)) := by
  unfold Codes
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (level_code _ _)
  apply maps_code

theorem level_of_map (m : ModelsZF M) (k : ModelsZF (rankIn M δ)) (a : A ∈ M)
    (b : B ∈ M) (hk : rankIn M δ ∈ M) (i : rankIn M α ∈ rankIn M δ)
    (h : Maps M omegaZ (rankIn M α) A (rankIn M δ) B)
    (l : Ordinal.omega0 < α) : Level omegaZ (rankIn M α) := by
  have r := rankIn_trans m.trans α
  have o : omegaZ ∈ rankIn M α := rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt l⟩
  obtain ⟨j,_,e,f,g,_⟩ := full m (Preserve.low i) a hk b r k.trans h
  have t {X} (x : X ∈ M) (s : X.IsTransitive) : (ambient M X).IsTransitive := by
    intro y hy z hz
    exact Tower.lower m x s (mem_powerset.mp (mem_inter.mp hy).1 hz)
  have c := (level_code (0 : Fin 2) 1).transfer e (t (Preserve.low i) r) (t hk k.trans)
    ![omegaZ,rankIn M α] (by
      intro n; fin_cases n
      · exact Tower.lower m (Preserve.low i) r o
      exact small_mem (Preserve.low i) (fun _ q => q))
  apply c.mpr
  change Level (j omegaZ) (j (rankIn M α))
  rw [f _ o,g]
  exact level k

theorem many (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ M) (s : B ⊆ rankIn M δ) (lt : β < δ) :
    ∃ I ∈ rankIn M δ, rankIn M β ⊆ I ∧ ∃ A ∈ rankIn M δ,
      Codes M omegaZ (rankIn M δ) (pair I A) B := by
  obtain ⟨α,z,r,h⟩ := cofinal m unb sc b s (max_lt lt sc.1)
  have k := Magidor.cut m sc
  have i := h.1
  have a := m.intersection b (Preserve.low i)
  have u := Cross.subset_in i a (show B ∩ rankIn M α ⊆ rankIn M α from fun _ q => (mem_inter.mp q).2)
  exact ⟨_,i,Magidor.rise (max_lt_iff.mp z).1.le,_,u,_,i,_,u,rfl,
    level_of_map m k a b (m.rank_mem sc.2.1.1) i h (max_lt_iff.mp z).2,h⟩

end
end UniversalDet.Foundations.Stretch
