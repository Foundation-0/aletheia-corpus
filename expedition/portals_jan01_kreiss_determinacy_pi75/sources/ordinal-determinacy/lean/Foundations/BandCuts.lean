import Foundations.BandDeep

/-! A cofinal set of rank cuts above a given parameter. Restriction
of the map of internal power sets supplies ZFC at every cut. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Hierarchy

def cuts (M B : Z) (δ : Ord) := (rankIn M δ).sep fun I =>
  B ∈ I ∧ Level omegaZ I ∧ Stretch.Maps M omegaZ I ∅ (rankIn M δ) ∅ ∧
    ∃ a ∈ δ.toZFSet, Value M a I

theorem cuts_mem (m : ModelsZF M) (sc : SupercompactIn M δ)
    (b : B ∈ rankIn M δ) : cuts M B δ ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 5) → Z) =>
      v (some 0) ∈ v none ∧ Level (v (some 1)) (v none) ∧
      Stretch.Maps W (v (some 1)) (v none) (v (some 2)) (v (some 3)) (v (some 2)) ∧
      ∃ a ∈ v (some 4), Value W a (v none)) := by
    apply Expressible.conj (by firstOrder)
    apply Expressible.conj (level_code _ _)
    apply Expressible.conj (maps_code _ _ _ _ _)
    apply Expressible.bounded
    exact code_value _ _
  have k := m.rank_mem sc.2.1.1
  exact c.sep m k ![B,omegaZ,∅,rankIn M δ,δ.toZFSet] (by
    intro i; fin_cases i; exact Preserve.low b; exact m.omega_mem; exact m.empty; exact k
    exact sc.2.1.1)

theorem height (m : ModelsZF M) (sc : SupercompactIn M δ) (i : I ∈ cuts M B δ) :
    ∃ α < δ, I = rankIn M α := by
  obtain ⟨h,_,_,_,_,u,v⟩ := mem_sep.mp i
  obtain ⟨α,p,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
  exact ⟨_,p,(value_iff m (m.trans _ sc.2.1.1 u) (Preserve.low h)).mp v⟩

theorem part (m : ModelsZFC M) (sc : SupercompactIn M δ) (i : I ∈ cuts M B δ) :
    Deep M I := by
  obtain ⟨h,_,l,p,_⟩ := mem_sep.mp i
  exact (deep_cut m sc).down m.1 (Preserve.low h) (m.1.rank_mem sc.2.1.1) l m.1.empty m.1.empty p

theorem above (m : ModelsZF M) (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ rankIn M δ) (x : X ∈ rankIn M δ) : ∃ I ∈ cuts M B δ, X ∈ I := by
  have r := max_lt sc.1 (max_lt (rankIn_iff.mp b).2 (rankIn_iff.mp x).2)
  obtain ⟨α,a,t,p⟩ := Stretch.cofinal m u sc m.empty (fun _ h => (notMem_empty _ h).elim) r
  rw [show (∅ : Z) ∩ rankIn M α = ∅ by ext z; simp] at p
  obtain ⟨w,k⟩ := max_lt_iff.mp a
  obtain ⟨l,h⟩ := max_lt_iff.mp k
  have i := m.trans _ sc.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  have z := rankIn_iff.mpr ⟨m.rank_mem i,(rankIn_le M α).trans_lt t⟩
  exact ⟨_,mem_sep.mpr ⟨z,rankIn_iff.mpr ⟨Preserve.low b,l⟩,
    level_of_map m (Magidor.cut m sc) m.empty m.empty (m.rank_mem sc.2.1.1) z p w,
    p,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr t,(built m i).2⟩,
    rankIn_iff.mpr ⟨Preserve.low x,h⟩⟩

theorem outside (m : ModelsZF M) (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ rankIn M δ) : cuts M B δ ∉ rankIn M δ := by
  intro a
  obtain ⟨_,i,h⟩ := above m u sc b a
  exact lt_irrefl _ ((rank_lt_of_mem i).trans (rank_lt_of_mem h))

theorem trace (m : ModelsZF M) (sc : SupercompactIn M δ) :
    Comparison.Hull.TraceExtensional (cuts M B δ) := by
  intro I i J j h
  obtain ⟨α,_,rfl⟩ := height m sc i
  obtain ⟨β,_,rfl⟩ := height m sc j
  rcases lt_trichotomy α β with l|rfl|l
  · have p := rankIn_iff.mpr ⟨Preserve.low (mem_sep.mp i).1,(rankIn_le M α).trans_lt l⟩
    exact (lt_irrefl _ (rank_lt_of_mem ((h _ i).mpr p))).elim
  · rfl
  have p := rankIn_iff.mpr ⟨Preserve.low (mem_sep.mp j).1,(rankIn_le M β).trans_lt l⟩
  exact (lt_irrefl _ (rank_lt_of_mem ((h _ j).mp p))).elim

end
end UniversalDet.Foundations.Band
