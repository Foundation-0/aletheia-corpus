module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove.Links
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CountingObservablesBits
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Normalization

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Star
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : SplittingSetting} {D Sy X Λ R : Type} [Fintype D] [Fintype Sy] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : StarMoveEdgeKind D Sy → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : StarMoveEdgeKind D Sy → X → (R → F) → ℕ} {V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (Gd D Sy × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : Gd D Sy)
def bits (j : Fin z) : BlockIndexBit := fun b => ω (bit ((g, o), j) b)
def mu : SquareLoadData :=
  (lens (n · · ω) o g, fun row => nb (xS row (bc (lens (n · · ω) o g)) fun j => code (bits bit o ω g j)))
def heavy : ℕ := nb fun j : Fin z => j < bc (lens (n · · ω) o g) ∧ (code (bits bit o ω g j)).isRight

variable {n} {Γ : Ctx (Fin z) z}
lemma isShortObservable_mu (hn : ∀ k o, IsShortObservable Γ c (n k o)) :
    IsShortObservable Γ (card (Gd D Sy) * (14 * c + 1400 + 2) + (14 * c + 1400)) (mu n bit o) := by
  refine IsShortObservable.pi fun g => ?_
  have len : IsShortObservable Γ _ fun ω => lens (n · · ω) o g := (hn (e0 g) o).pair (hn (e1 g) o)
  exact (len.pair (IsShortObservable.pi fun row => len.cntBits (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < bc s ∧ t.2 < crossingWordCount row (code b)) (IsSmallType.fin.prod (IsSmallType.cst _)))).mono (by simp; omega)
end data

def expanded (π : D → Equiv.Perm X) (cl : StarMoveEdgeKind D Sy → Bool → Fin 𝒜.z → Λ) (n : StarMoveEdgeKind D Sy → X → (R → F) → ℕ)
    (bit : (Gd D Sy × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → WeightRing)
    (ω : R → F) (a : X × StarLabel D Sy → Λ → 𝒜.W) : WeightRing :=
  ind (rest π cl (n · · ω) a) * ∏ g, ∏ o, xg (𝓦 := 𝒜.toAlphabet) ψ (bc (lens (n · · ω) o g))
    (c5 cl g (lens (n · · ω) o g)) (fun j => code (bits bit o ω g j))
    (∀ j : Fin 𝒜.z, allowed (j < bc (lens (n · · ω) o g)) (bits bit o ω g j)) fun v => a (squareCorner π g v o)

abbrev labelsAfterStarEpoch {U : Type} (lab : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma expand {lab : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → WeightRing} (ok : 𝒜.IsAdmissibleSplittingSetting)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, Tri 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : Ref 𝒜.P 𝒜.k 𝒜.f lab V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × StarLabel D Sy) * 𝒜.Γ.sz c ≤ 𝒜.nb) (h3 : card ((Gd D Sy × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : IsSplittingState 𝒜 c N (Good 𝒜.σ₁ lab) V fun ω (a : X × StarLabel D Sy → Λ → 𝒜.W) => ind (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (pe π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (pe π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', Ref 𝒜.P (𝒜.k + 1) 𝒜.f (labelsAfterStarEpoch (U := (Gd D Sy × X) × Fin 𝒜.z) lab (𝒜.P.i₀ + 𝒜.k)) V' ∧
      IsSplittingState (𝒜.next 1) c N (Good 𝒜.σ₁ (labelsAfterStarEpoch lab (𝒜.P.i₀ + 𝒜.k))) V'
        (expanded (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := IsSplittingState.step (U := (Gd D Sy × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => rest π cl (n · · κ) a) _
    (fun κ a u => xt (ψ · (words π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < bc (lens (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => xb (ψ · (words π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < bc (lens (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => tri_xt (ok.1 ▸ hψ _)) (fun κ a u => crossingTerm_eq_sum_blockIndexBit) (fun κ a u b => xb_eq_zero_of_both_one) h1 h2 h3
    (h.congr fun κ a => by rw [prod_ind, ind_mul]; exact (ind_congr (links_iff (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [expanded, Fintype.prod_prod_type (α₁ := Gd D Sy × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_block_parts _).symm)

variable {bit : (Gd D Sy × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma crossHostOps_observable (A : CrossingTable 𝒜.W) (o : X) (hμ : IsShortObservable 𝒜.Γ c₁ (mu n bit o)) (g : Gd D Sy) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    IsShortObservable 𝒜.Γ (19 * c₁ + 6000) fun ω => crossHostOps (𝓦 := 𝒜.toAlphabet) A (!opt (mu n bit o ω)) (bc (lens (n · · ω) o g))
      (c5 cl g (lens (n · · ω) o g)) (fun j => code (bits bit o ω g j))
      (∀ j : Fin 𝒜.z, allowed (j < bc (lens (n · · ω) o g)) (bits bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.cntBits (fun j => bit ((g, o), j)) (fun j s b => ¬ allowed (j < bc (s g).1) b) IsSmallType.fin).map
      fun m _ => ind (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have places := IsShortObservable.pi fun i : Fin 8 => hμ.cntBits (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < bc (s g).1 ∧ t.2 < crossingWordCount (!opt s) (code b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (IsSmallType.fin.prod (IsSmallType.cst _))
    refine ((((hμ.pair (IsShortObservable.readBits (bit ((g, o), j)))).pair places).map fun s => crossingBlockOp (𝓦 := 𝒜.toAlphabet) A (!opt s.1.1)
      (bc (s.1.1 g).1) (c5 cl g (s.1.1 g).1) v j (code s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [crossHostOps, Option.elim, rk, ← predicateCount_eq_card_filter]; rfl

lemma cross {A : CrossingTable 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → WeightRing} (hA : ∀ row s side, 𝒜.At _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (crossingCorner row side p.1) p.2) θ))
    (hμ : ∀ o, IsShortObservable 𝒜.Γ c₁ (mu n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : IsSplittingState 𝒜 c N G V (expanded π cl n bit ψ)) :
    IsSplittingState 𝒜 (c + card (Gd D Sy × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (Gd D Sy) * card X)) G V
      fun ω a => ind (crossed π cl (n · · ω) (mu n bit · ω) (fun o => opt (mu n bit o ω)) a) := by
  refine (IsSplittingState.rw1 (Lk := fun ω a => ind (rest π cl (n · · ω) a)) ((IsSmallType.cst Bool).prod IsSmallType.fin) ?_ (squareCorner π) (squareCorner_inj π)
    (fun g o v u => ?_) (fun g o => crossHostOps_observable A o (hμ o) g)
    (fun g o ω => crossing_isGadget (𝓦 := 𝒜.toAlphabet) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (ind_mul ..).symm
  · have := 𝒜.hz.out; simp [IsSmallType]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => crossActive (bc (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := bc_lens_mul_four_le (n := (n · · ω)) o g; have := hn (e0 g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (e0 g) o ω ≤ B := le_trans (by rw [sum_kinds]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, bc (lens (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (e0 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (bc_lens_mul_four_le (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma isShortObservable_bundle {μ : X → (R → F) → Gd D Sy → SquareLoadData} {op : X → (R → F) → Bool} (hn : ∀ k o, IsShortObservable 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, IsShortObservable 𝒜.Γ c₁ (μ o)) (ho : ∀ o, IsShortObservable 𝒜.Γ c₁ (op o)) (q p o) :
    IsShortObservable 𝒜.Γ (card (StarMoveIndex D Sy) * (c₁ + 2) + 3 * c₁ + 4) fun ω => bd π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((IsShortObservable.pi fun k : StarMoveIndex D Sy => hn k o).pair ((ho o).pair (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => bdN cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).pair (ho o)).mono (by omega)).map fun s => bdG cl s.1 s.2 g p

lemma settle {μ : X → (R → F) → Gd D Sy → SquareLoadData} {op : X → (R → F) → Bool} (ho : ∀ o, IsShortObservable 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = lens (n · · ω) o g)
    (h : IsSplittingState 𝒜 c N G V fun ω a => ind (crossed π cl (n · · ω) (μ · ω) (op · ω) a)) :
    IsSplittingState 𝒜 (card (StarLabel D Sy × StarLabel D Sy) + c + 2 * c₁ + 414) N G V fun ω (a : X → CellAfterNodeMove D Sy Λ 𝒜.z → 𝒜.W) =>
      ind (∀ q o p (j : Fin 𝒜.z), j < (bd π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (vs π q (bd π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((bd π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (vs π q (bd π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((bd π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.place (fun ω x => dest π (op x.1 ω) x) (fun y => ((tg π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [dest])
    fun y => (ho ((tg π y.2.2)⁻¹ y.1)).map fun s => dest π s ((tg π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => ind_congr (bundles_iff (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {lab : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma good_left (h : Good σ (labelsAfterStarEpoch lab i) ω) : Good σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma good_flag (h : Good σ (labelsAfterStarEpoch lab i) ω) (b : Bool) : nb (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma sum_heavyBlockCount_sq_le {σ : ℕ} {ω : R → F} (h : ∀ b, nb (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, heavy n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, heavy n bit o ω g ≤ ∑ b, nb fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [heavy, predicateCount_eq_sum_ite, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (flag_of_code h0.2) (by simp [bits, *])
  have all : ∑ o, ∑ g, heavy n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, nb fun u => ω (bit u (.inl b)) = 1 := by
      simp only [predicateCount_prod (α := Gd D Sy × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * heavy n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((predicateCount_mono fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma cost_starMove_bound_of_few_heavy_blocks {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, nb (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((bd π cl (n · · ω) (mu n bit · ω) (fun o => opt (mu n bit o ω)) q p o).w : ℝ)) ^ 2 / mult q ≤
      (1 + δ) * (Ψ / 640 + card (Gd D Sy) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((bd π cl (n · · ω) (mu n bit · ω) (fun o => opt (mu n bit o ω)) q p o).w : ℝ)) ^ 2 /
      mult q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (Gd D Sy)) +
        (1 + δ⁻¹) * ∑ g, (heavy n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := cost_loadSumSq_heavy_le hδ (mu n bit o ω) (heavy n bit o ω) fun g =>
      count_xS_eq_split_loads (c := bc (lens (n · · ω) o g))
        (by have := bc_lens_mul_four_le (n := (n · · ω)) o g; have := hn (e0 g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : StarMoveIndex D Sy, (n k o ω : ℝ) ^ 2 := by positivity
    rw [cost_sum_sq_bundle_width_eq, sum_kinds]
    simp only [mu, lens] at h1 ⊢
    linarith
  have few : ∑ o, ∑ g, (heavy n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast sum_heavyBlockCount_sq_le h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end AbcFoundations.Diagonal.Splitting.Star
