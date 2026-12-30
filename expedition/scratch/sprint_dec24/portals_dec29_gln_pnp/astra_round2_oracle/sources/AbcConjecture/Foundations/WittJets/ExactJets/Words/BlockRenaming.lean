module
public import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence
import AbcConjecture.Foundations.Heights.PairSizes.BlockResidues

@[expose] public section
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}

theorem unif_red_pi {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : Unif fun ω α => red p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (balanced_hom
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [red_eq_cast (hk _)]
  exact this

theorem unif_add_smul (hE : Unif fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    Unif fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (balanced_hom (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem unif_second_coordinate (hE : Unif fun ω α => E α ω) (β : σ) : Unif fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (balanced_hom (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem exists_block_renaming {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : Unif fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : Ren), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, variableMap₂ g (coord (p ^ (j β + 1)) (ι β (Bool.toNat b))) = red p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := Heights.PairSizes.unif_coords (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have planes := unif_red_pi hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 planes.1 (FiniteVariables.sameLaw_of_unif names planes)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_names₃ {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (nms q ι d) (nms q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem isUnimodularVector_of_coord_eq_one {a : AA p m} {l : ℕ} (h : a l = 1) : IsUnimodularVector a := by
  refine isUnimodularVector_iff_reduceVecModP_ne_zero.2 fun e => (isUnit_iff_digit_zero_ne_zero (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem isUnimodularVector_eA_zero_add_smul (y : ZMod (p ^ (m + 1))) : IsUnimodularVector (eA 0 + y • eA 1 : AA p m) :=
  isUnimodularVector_of_coord_eq_one (l := 0) (by simp)
theorem isUnimodularVector_eA_one : IsUnimodularVector (eA 1 : AA p m) := isUnimodularVector_of_coord_eq_one (l := 1) (by simp)

end AbcFoundations.WittJets
