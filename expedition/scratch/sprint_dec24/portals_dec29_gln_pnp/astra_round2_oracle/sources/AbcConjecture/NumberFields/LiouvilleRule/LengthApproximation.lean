import AbcConjecture.NumberFields.LiouvilleRule.Statements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale)

namespace ApproximationProof
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_blk {l : ι} (hl : 0 < dep l) : ∃ β : Blk dep, Blk.l β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem single_ne_zero (β : Blk dep) : (Pi.single β 1 : Blk dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem comp_l_ne_zero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : Blk dep => ω (Blk.l β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := exists_blk (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem toList_ne_nil [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (Blk dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := exists_blk (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (Blk dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem adm_zero {R : Regime} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : Admissible R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → IntegerSeq) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.sz (fun _ => (0 : ℝ)) = 0 := by
    simp only [Regime.sz, Regime.lim, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : Scale) {R : Regime} {τ : ι → ℝ≥0}

theorem all_M [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible R τ 0) :
    (Scale.M dep s (V := ι → IntegerSeq)).All fun a => Admissible R τ a.y ∧ a.Pos := by
  have hne := toList_ne_nil (dep := dep) hd
  unfold Scale.M
  split
  · rename_i h
    exact absurd h hne
  · rename_i β l h
    refine (LatticeWord.all_infs _ _ _).2 ⟨⟨⟨h0, Or.inl (single_ne_zero _)⟩, h0, Or.inr (single_ne_zero _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (single_ne_zero β')⟩, h0, Or.inr (single_ne_zero β')⟩

theorem all_O [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible R τ 0) :
    (Scale.O dep s (V := ι → IntegerSeq)).All fun a => Admissible R τ a.y ∧ a.Pos := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨all_M s hd h0, (LatticeWord.all_sups _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact comp_l_ne_zero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (single_ne_zero β)⟩

theorem all_S [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : Admissible R τ 0) {V : Type} {Y : V → ι → IntegerSeq}
    (hY : ∀ v, Admissible R τ (Y v)) {k : ℕ} {a : Letter ι V} (ha : a.IsBoundedAdmissibleLetter k) :
    (Scale.S dep s (mapPt Y a)).All fun a => Admissible R τ a.y ∧ a.Pos := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨all_M s hd h0, hY z, Or.inl ?_⟩, all_O s hd h0⟩
    exact comp_l_ne_zero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨all_M s hd h0, h0, Or.inr ?_⟩, all_O s hd h0⟩
    exact comp_l_ne_zero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : Scale) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem map_M : (Scale.M dep s (V := V)).map (Atom.map f) = Scale.M dep s := by
  unfold Scale.M
  generalize (Finset.univ : Finset (Blk dep)).toList = L
  cases L with
  | nil => simp only [LatticeWord.map, LatticeWord.bind_atom, Atom.map, hf]
  | cons β l =>
    simp only [LatticeWord.map, LatticeWord.bind_infs, List.map_map, Function.comp_def, LatticeWord.bind_inf, LatticeWord.bind_atom, Atom.map,
      Scale.mβ, Scale.vol, hf]
    rfl

theorem map_O : (Scale.O dep s (V := V)).map (Atom.map f) = Scale.O dep s := by
  have hM := map_M (dep := dep) s f hf
  simp only [LatticeWord.map] at hM
  simp only [Scale.O, LatticeWord.map, LatticeWord.bind_inf, hM]
  simp only [LatticeWord.bind_sups, List.map_map, Function.comp_def, LatticeWord.bind_atom, Atom.map, Scale.vol, Scale.cut, hf]

theorem map_S_letter (b : Letter ι V) : (Scale.S dep s b).map (Atom.map f) = Scale.S dep s (mapPt f b) := by
  have hM := map_M (dep := dep) s f hf
  have hO := map_O (dep := dep) s f hf
  simp only [LatticeWord.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [Scale.S, mapPt, LatticeWord.map, LatticeWord.bind_sup, LatticeWord.bind_inf, hM, hO]
    rfl
  | c ω γ =>
    simp only [Scale.S, mapPt, LatticeWord.map, LatticeWord.bind_sup, LatticeWord.bind_inf, hM, hO]
    simp only [LatticeWord.bind_atom, Atom.map, Scale.cut, hf]

end Map

theorem map_bind (s : Scale) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : LatticeWord (Letter ι U)) :
    (x.bind fun a => Scale.S dep s (mapPt Y a)).map (Atom.map f) =
      x.bind fun a => Scale.S dep s (mapPt (fun v => f (Y v)) a) := by
  rw [LatticeWord.map, LatticeWord.bind_bind]
  refine congrArg (LatticeWord.bind · x) (funext fun a => ?_)
  have e : mapPt (fun v => f (Y v)) a = mapPt f (mapPt Y a) := by cases a <;> rfl
  rw [e, ← map_S_letter s f hf]
  rfl

theorem res_zero (i m : ℕ) : residues i m (0 : ι → IntegerSeq) = 0 := by
  funext l
  simp [residues]

theorem red_S {X : ExactnessPredicate} {R : Regime} {τ : ι → ℝ≥0} (W : TowerLimitStructure dep X R τ) (s : Scale) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : Admissible R τ 0) {V : Type} {Y : V → ι → IntegerSeq} (hY : ∀ v, Admissible R τ (Y v)) {k : ℕ}
    {q : LatticeWord (Letter ι V) × LatticeWord (Letter ι V)} (hq : q.1.All (Letter.IsBoundedAdmissibleLetter k) ∧ q.2.All (Letter.IsBoundedAdmissibleLetter k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.mostP, |ValLat.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      ValLat.rel (evP s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (evP s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have hred := W.red (q.1.bind fun a => Scale.S dep s (mapPt Y a)) (q.2.bind fun a => Scale.S dep s (mapPt Y a))
    (hq.1.bind fun _ ha => all_S s hd h0 hY ha) (hq.2.bind fun _ ha => all_S s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 hred δ hδ] with p hp
  rw [map_bind s _ (res_zero _ _), map_bind s _ (res_zero _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end ApproximationProof

open ApproximationProof in
theorem lengthsOfLengthDimensionComparison_holds (X : ExactnessPredicate) : LengthsOfLengthDimensionComparison X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η hne hdep hτ hY h𝒲 hη
  have hd : ∀ l, 0 < dep l := fun l => (hdep l).1
  have h0 : Admissible R τ 0 := adm_zero hτ
  obtain ⟨s, v₀, σ₀, hv₀, hdic⟩ := hD dep R.n k 𝒲 (η / 2) hne hdep h𝒲 (half_pos hη)
  refine ⟨s, ?_⟩
  have hred := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    red_S W s hd h0 hY (h𝒲 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [hred, W.ex, W.big.eventually_ge_atTop σ₀, W.small 1] with p hp hex norms_le_uniformBound hsmall
  obtain ⟨hℓ, hclose⟩ := hdic p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 norms_le_uniformBound
    (by simpa using hsmall)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (hclose q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
