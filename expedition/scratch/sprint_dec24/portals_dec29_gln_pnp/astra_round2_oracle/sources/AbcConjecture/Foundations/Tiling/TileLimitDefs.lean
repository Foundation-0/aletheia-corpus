module

public import AbcConjecture.Foundations.Tiling.TileParts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling

instance : stages.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in stages, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def stageU : Ultrafilter (ℕ × ℕ) := Ultrafilter.of stages

structure TileFun (F : Flat) (I : Finset Bit) (E : Finset ℝ) where
  Φ : ℕ × ℕ → IntegralFunctional (TileParty E)
  G_eq : ∀ p, 0 < p.1 → (Φ p).G = Flat.V1 (tilePlace E p.2 p.1)
  g_eq : ∀ p S, (Φ p).g S = F.g fun v : S => tilePlace E p.2 p.1 v
  le : ∀ p {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (at' T (tilePlace E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ), s.Valid (Local I E) →
    ∃ K : ℝ, ∀ᶠ p in stages, |tileVal (Φ p) s I p.2 p.1| ≤ K

open Classical in
def TileFun.q {F : Flat} {I : Finset Bit} {E : Finset ℝ} (Φ : TileFun F I E) : SysFun Bit := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (stageU : Filter (ℕ × ℕ)) fun p => tileVal (Φ.Φ p) s I p.2 p.1
  else 0

theorem TileFun.tendsto_q {F : Flat} {I : Finset Bit} {E : Finset ℝ} (Φ : TileFun F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) :
    Tendsto (fun p => tileVal (Φ.Φ p) s I p.2 p.1) stageU (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (stageU : Filter (ℕ × ℕ)), tileVal (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (stageU.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [TileFun.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section laws
variable (I : Finset Bit) (E : Finset ℝ) (f : SysFun Bit)

def LawMono : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.Valid (Local I E) → s'.Valid (Local I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def LawTri : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys Bit ρ' κ'), s.Valid (Local I E) →
  s'.Valid (Local I E) → (s.block u s').Valid (Local I E) → f (s.sum s') ≤ f (s.block u s')

def LawPrime (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : Sys Bit ρ κ) (i : κ), s.Valid (Local I E) → (s.mulCol i ℓ 1).Valid (Local I E) → f (s.mulCol i ℓ 1) = f s

def LawMove : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (g : Equiv.Perm (Omega Bit)), s.Valid (Local I E) →
  s'.Valid (Local I E) → Renaming g I → f ((s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).sum s') = f (s.sum s')

def LawContext : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (I₁ I₂ : Finset Bit) (x' : LeveledPartitionParty Bit),
  s.Valid (Local I E) → s'.Valid (Local I E) → s.IsSystemOn I₁ → Local I E x' → x'.IsOn I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.mapLeveledPartitionParty fun x => x.add x').sum s') = f (s.sum s')

def LawRaise : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (c : ℝ), s.Valid (Local I E) → s'.Valid (Local I E) →
  f ((s.withβ fun i => s.β i + c).sum s') = f (s.sum s') + Fintype.card ρ * c

def LawSub : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ'), s.Valid (Local I E) → s'.Valid (Local I E) →
  f (s.sum s') ≤ f s + f s'

def LawDouble : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ),
  s.Valid (Local I E) → f (s.sum s) = 2 * f s

def LawAdd : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ'), s.Valid (Local I E) → s'.Valid (Local I E) →
  f (s.sum s') = f s + f s'

def LawDiag : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → LeveledPartitionParty Bit) (β : ρ → ℝ),
  (∀ j, Local I E (x j)) → f (Sys.diag x β) = ∑ j, β j

def LawLe (J : SysFun Bit) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ),
  s.Valid (Local I E) → f s ≤ J s

def LawStar (J : SysFun Bit) (P : Finset ℕ) (Δ : ℕ → SysFun Bit) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ), s.Valid (Local I E) →
    ∀ ε > 0, ∃ sh w, IsShare J s sh ∧ IsCouplingForMatrix s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ couplingLogRatioSumCost s.v w + ε

structure Shared (J : SysFun Bit) (ℓ : ℕ) : Prop where
  mono : LawMono I E f
  tri : LawTri I E f
  prime : LawPrime I E f ℓ
  move : LawMove I E f
  context : LawContext I E f
  raise : LawRaise I E f
  le : LawLe I E f J
end laws

end AbcFoundations.Tiling
