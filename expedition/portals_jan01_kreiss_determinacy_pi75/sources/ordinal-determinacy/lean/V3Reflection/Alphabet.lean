import V3Reflection.Assignment
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open V3Main

def Undecided (M w o L A : Z) :=
  (∀ x ∈ A, IsFunc w L x) ∧ From M L A ∧ ¬ ExteriorHigh.Win M w o L A

set_option maxHeartbeats 1600000 in
theorem win_code (w o l a : ι) :
    Expressible (fun M v => ExteriorHigh.Win M (v w) (v o) (v l) (v a)) := by
  unfold ExteriorHigh.Win ExteriorHigh.Obeys Match.alt
  firstOrder

theorem undecided_code (w o l a : ι) :
    Expressible (fun M v => Undecided M (v w) (v o) (v l) (v a)) := by
  unfold Undecided
  apply Expressible.conj (by firstOrder)
  exact (from_code _ _).conj (win_code _ _ _ _).neg

def losses (M L : Z) := (space M (sequences M L)).sep fun A =>
  Def M (Params {L}) A ∧ ¬ WinnerIn M L A

theorem undecided (m : ModelsZF M) (l : L ∈ M) (a : A ∈ M) :
    Undecided M W₀ (natZ 0) L A ↔ A ∈ losses M L := by
  rw [Undecided,from_iff m l a,ExteriorHigh.win_iff m l,losses,mem_sep,in_space]
  exact and_congr ⟨fun d => ⟨fun _ i => word.mpr ⟨m.trans _ a i,d _ i⟩,a⟩,
    fun p _ i => (word.mp (p.1 i)).2⟩ Iff.rfl

theorem losses_mem (m : ModelsZF M) (l : L ∈ M) : losses M L ∈ M := by
  have f := undecided_code (some (0 : Fin 3)) (some 1) (some 2) none
  let v := ![W₀,natZ 0,L]
  have b := m.power _ (sequences_in m l)
  have a := f.sep m b v (by intro j;fin_cases j;exact m.omega_mem;exact natZ_mem m 0; exact l)
  have e : losses M L = (space M (sequences M L)).sep (Undecided M W₀ (natZ 0) L) := by
    ext y
    rw [mem_sep]
    exact ⟨fun t => ⟨(mem_sep.mp t).1,(undecided m l (mem_sep.mp t).2.1.1).mpr t⟩,
      fun t => (undecided m l (in_space.mp t.1).2).mp t.2⟩
  rw [e]
  exact a

def Loss (M w o L A : Z) :=
  ∃ Y ∈ M, (∀ y ∈ M, y ∈ Y ↔ Undecided M w o L y) ∧ First M L Y A

theorem loss_code (w o l a : ι) :
    Expressible (fun M v => Loss M (v w) (v o) (v l) (v a)) := by
  unfold Loss
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff (by firstOrder)
    apply undecided_code
  apply first_code

theorem loss (m : ModelsZF M) (l : L ∈ M) :
    Loss M W₀ (natZ 0) L A ↔ First M L (losses M L) A := by
  constructor
  · rintro ⟨Y,j,u,d⟩
    have q : Y = losses M L := by
      ext y
      exact ⟨fun k => (undecided m l (m.trans _ j k)).mp ((u _ (m.trans _ j k)).mp k),
        fun k => (u _ (m.trans _ (losses_mem m l) k)).mpr
          ((undecided m l (m.trans _ (losses_mem m l) k)).mpr k)⟩
    exact q ▸ d
  exact fun a => ⟨_,losses_mem m l,fun _ j => (undecided m l j).symm,a⟩

def failuresOn (M K : Z) := filterPairs (prod (space M K) (space M (sequences M K)))
  (Loss M W₀ (natZ 0))

theorem failures_od (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) : OD M (failuresOn M K) := by
  have d : Def M (Params {∅}) K := parameter k (.inl o)
  have e : Def M (Params {∅}) (natZ 0) := parameter (natZ_mem m _) (.inl (isOrdinal_toZFSet _))
  exact unparam m (Parameters.pairs m (d.power m) ((words_def m d).power m)
    (((Pred.of_code m (loss_code none (some none) (some (some none))
      (some (some (some ()))))).fix (omega_def m)).fix e))

theorem failures_unique (m : ModelsZF M) : UniqueValues (failuresOn M K) := by
  intro L A B p q
  obtain ⟨i,r⟩ := pair_filterPairs.mp p
  have l := (in_space.mp (pair_mem_prod.mp i).1).2
  exact first_unique m (losses_mem m l) ((loss m l).mp r) ((loss m l).mp (pair_filterPairs.mp q).2)

theorem alphabet_determination (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) :
    Club M ν.toZFSet (fun L => DeterminedFrom M L L ∧ DeterminedFrom M L W₀) := by
  obtain ⟨i,c⟩ := assignment m k o g (failures_od m k (isOrdinal_toZFSet _)) (failures_unique m)
  apply c.mono
  intro L d h
  have u : DeterminedFrom M L L := by
    intro A a t
    by_contra j
    have e : A ∈ losses M L := mem_sep.mpr ⟨in_space.mpr ⟨payoff_sub m a,a.1⟩,t,j⟩
    obtain ⟨B,b⟩ := first_exists m d.mem (losses_mem m d.mem) e t
    obtain ⟨q,r,f⟩ := mem_sep.mp b.1
    have y : B ⊆ sequences M ν.toZFSet := by
      intro z l
      obtain ⟨a,u⟩ := word.mp ((in_space.mp q).1 l)
      exact word.mpr ⟨a,Companion.widen d.sub u⟩
    exact f (wins_iff.mpr ⟨i,h _ (pair_filterPairs.mpr ⟨pair_mem_prod.mpr
      ⟨in_space.mpr ⟨d.sub,d.mem⟩,in_space.mpr ⟨y,r.1⟩⟩,(loss m d.mem).mpr b⟩)⟩)
  exact ⟨u,to_integers m d.mem (fun _ j => (isOrdinal_toZFSet _).mem (d.sub j)) d.omega u⟩

end
end V3Reflection
