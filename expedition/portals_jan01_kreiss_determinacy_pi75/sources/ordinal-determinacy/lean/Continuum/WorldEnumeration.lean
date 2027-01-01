import Continuum.LabelSet
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X

theorem LabelSet.enumerate (r : LabelSet M S) (a : A ∈ M) (t : T ∈ M)
    (g : A₀ ∈ M) (l : Lists M S T) (k : Lists M S A₀) (p : ∀ x ∈ A, Room M T A₀ x) :
    Lists M S A := by
  have m := r.model
  have s := r.carrier
  let U := S ∪ (T ∪ A₀)
  have u : U ∈ M := m.un s (m.un t g)
  have w : Lists M S U := r.join s (m.un t g) (Lists.idle m s) (r.join t g l k)
  have q : Lists M U (prod U U) :=
    (r.square.chain (w.square m s u) m s (m.product s s) (m.product u u)).adjust
      (fun _ i => mem_union.mpr (.inl i)) (fun _ i => i)
  exact w.chain (decodable m a p (fun _ i => mem_union.mpr (.inr (mem_union.mpr (.inr i))))
    (fun _ i => mem_union.mpr (.inr (mem_union.mpr (.inl i)))) u q) m s u a

theorem rank_sub (l : α ≤ β) : rankIn J α ⊆ rankIn J β :=
  fun _ h => rankIn_iff.mpr ⟨(rankIn_iff.mp h).1,(rankIn_iff.mp h).2.trans_le l⟩

theorem ord_rank (v : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → i.toZFSet ∈ J)
    (m : ModelsZF V) (i : A₀ ∈ V) (l : α ≤ β) : A₀ ⊆ rankIn J β := by
  intro x h
  obtain ⟨γ,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact rankIn_iff.mpr ⟨v γ (m.trans _ i h),by rw [Ordinal.rank_toZFSet]; exact k.trans_le l⟩

theorem enumerate (c : Setup V J Κ) (v : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → i.toZFSet ∈ J)
    (m : ModelsZF (world V J Κ)) (l : Ω₀ ≤ ρ)
    (a : A ∈ world V J Κ) (k : A₀ ∈ V) (sub' : A ⊆ part V J Κ α) :
    ∃ β : UniversalDet.Ord, β.toZFSet ∈ V ∧
      Lists (world V J Κ) (lists V Κ (rankIn J β)) A := by
  obtain ⟨t,p⟩ := classify c m k
  obtain ⟨γ,g,d⟩ := bound m t a (fun _ j => p _ (sub' j))
  let β := max Ω₀ (max α γ)
  have b : β.toZFSet ∈ V := Width.max_mem c.model.omega_mem (Width.max_mem k (subset g))
  have x := part_in b (c.rank_in b)
  have y := part_in b (c.family_in b)
  obtain ⟨r,z⟩ := labels m subset (c.world_ord c.width) l x
    (ord_rank v c.model c.model.omega_mem (le_max_left _ _)) y
  have w : α ≤ β := (le_max_left α γ).trans (le_max_right _ _)
  have h := r.constants_list (part_in k (c.rank_in k)) (part_in k (c.family_in k))
    (z.adjust (fun _ i => i) (rank_sub w))
    ((Lists.idle m y).adjust (fun _ i => i) (lists_smaller (rank_sub w)))
  have o : γ ≤ β := (le_max_right α γ).trans (le_max_right _ _)
  exact ⟨β,b,r.enumerate a t g h (z.adjust (fun _ i => i) (ord_rank v c.model (subset g) o)) d⟩

end
end CanonicalContinuum.Long
