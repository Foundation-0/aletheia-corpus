import Foundations.LiftRelation

/-! Separate the two coordinates of an internal sequence of term
codes. We require closure only for sequences in the enclosing model. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Closed (M Q : Z) :=
  ∀ f : ℕ → Z, seqZ f ∈ M → (∀ n, f n ∈ Q) → seqZ f ∈ Q

theorem sequence {n : ℕ} {T : Forcing.Binary (Fin n)} {v : Fin n → Z}
    (m : ModelsZF M) (c : Forcing.Definable T) (h : InModel M v) (f : ℕ → Z)
    (b : ∀ i, f i ∈ M) (e : ∀ i, ∀ z ∈ M, T M v (natZ i) z ↔ f i = z) :
    seqZ f ∈ M := by
  have k : Expressible (fun W (p : Option (Option (Fin n)) → Z) =>
      ∃ y ∈ W, p none = pair (p (some none)) y ∧ T W (p ∘ some ∘ some) (p (some none)) y) := by
    apply Expressible.bound
    apply Expressible.conj (by firstOrder)
    exact c (some ∘ some ∘ some) (some (some none)) none
  have a (i : ℕ) := m.ordered (natZ_mem m i) (b i)
  obtain ⟨F,r,u⟩ := k.repl m m.omega_mem v h (by
    intro x hx
    obtain ⟨i,rfl⟩ := omegaZ_cases hx
    refine ⟨_,⟨a i,_,b i,rfl,(e i _ (b i)).mpr rfl⟩,?_⟩
    rintro z ⟨_,y,hy,g,t⟩
    exact g.trans (congrArg (pair (natZ i)) ((e i y hy).mp t).symm))
  suffices seqZ f = F by rwa [this]
  ext x
  rw [u,seqZ,mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨a i,_,natZ_in_omega i,_,b i,rfl,(e i _ (b i)).mpr rfl⟩
  rintro ⟨_,y,hy,z,hz,g,t⟩
  obtain ⟨i,rfl⟩ := omegaZ_cases hy
  exact ⟨i,(congrArg (pair (natZ i)) ((e i _ hz).mp t)).trans g.symm⟩

theorem coordinates (m : ModelsZF M) {f g : ℕ → Z} (h : seqZ (fun i => pair (f i) (g i)) ∈ M) :
    seqZ f ∈ M ∧ seqZ g ∈ M := by
  let H := seqZ (fun i => pair (f i) (g i))
  have k (i) : pair (natZ i) (pair (f i) (g i)) ∈ H := (seqZ_apply _ _ _).mpr rfl
  have b (i) := snd_in m.trans (m.trans _ h (k i))
  have p (i) := fst_in m.trans (b i)
  have q (i) := snd_in m.trans (b i)
  constructor
  · let T : Forcing.Binary (Fin 1) := fun W v i x =>
      ∃ z ∈ W, pair i z ∈ v 0 ∧ ∃ y ∈ W, z = pair x y
    have c : Forcing.Definable T := by intro α v i x; unfold T; firstOrder
    apply sequence m c (v := ![H]) (by intro n; fin_cases n; exact h) _ p
    intro i x _
    exact ⟨fun ⟨_,_,j,_,_,e⟩ => (pair_inj.mp (((seqZ_apply _ _ _).mp j).trans e)).1,
      fun e => ⟨_,b i,k i,_,q i,congrArg (fun t => pair t (g i)) e⟩⟩
  let T : Forcing.Binary (Fin 1) := fun W v i y =>
    ∃ z ∈ W, pair i z ∈ v 0 ∧ ∃ x ∈ W, z = pair x y
  have c : Forcing.Definable T := by intro α v i x; unfold T; firstOrder
  apply sequence m c (v := ![H]) (by intro n; fin_cases n; exact h) _ q
  intro i y _
  exact ⟨fun ⟨_,_,j,_,_,e⟩ => (pair_inj.mp (((seqZ_apply _ _ _).mp j).trans e)).2,
    fun e => ⟨_,b i,k i,_,p i,congrArg (pair (f i)) e⟩⟩

end
end UniversalDet.Foundations.Lift
