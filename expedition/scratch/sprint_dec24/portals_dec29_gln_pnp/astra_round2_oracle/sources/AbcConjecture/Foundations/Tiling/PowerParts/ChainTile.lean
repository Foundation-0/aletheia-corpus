module

public import AbcConjecture.Foundations.Tiling.PowerParts.Entries
public import AbcConjecture.Foundations.Tiling.ThickTiles

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PowerParts

def letterStabilizer {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def letterStabilizerLegAction {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : letterStabilizer T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (letterStabilizer T).subtype

theorem part_move {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : part c T n τ (fun v k => e k v (z v (σ k))) = part c T n τ z := by
  have hcnt (v : V) : cnt (c v) (fun k => e k v (z v (σ k))) = cnt (c v) (z v) := by
    rw [← cnt_comp_perm (c v) (z v) σ]
    exact funext fun _ => cnt_congr fun k => by rw [hc]
  by_cases h : ∀ v, cnt (c v) (z v) = τ v
  · rw [part_of_type _ _ h, part_of_type _ _ fun v => (hcnt v).trans (h v), pw, pw,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [part_of_not_type _ _ h, part_of_not_type _ _ fun h' => h fun v => (hcnt v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {j n : ℕ}
  {s : Sys Bit ρ κ} {τ : TileParty E → κ ⊕ ρ → ℕ}

def letterPerm (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (TLetter ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem letterPerm_letters (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : Words I j) (v : TileParty E) :
    letterPerm g (tileLetters s I E j r i ω v) = tileLetters s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem tile_letterPerm (g : Equiv.Perm (Fin (2 ^ j))) (z : TileParty E → TLetter ρ κ I j) :
    tile s I E j (fun v => letterPerm g (z v)) = tile s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = tileLetters s I E j r i ω ↔ (fun v => letterPerm g (z v)) = tileLetters s I E j r i (g • ω) := by
    simp only [funext_iff, ← letterPerm_letters, Equiv.apply_eq_iff_eq]
  by_cases hz : z = tileLetters s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → TLetter ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => letterPerm (g k))

theorem move_mem (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ letterStabilizer (tilePart s I E j n τ) :=
  part_move σ (fun k _ => letterPerm (g k)) (fun k => tile_letterPerm (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem move_entry (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → Words I j) (v : TileParty E) : move σ g (entry s E r i ω v) =
      entry s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => letterPerm_letters ..

theorem exists_move (b : Bool) {x x' : TileParty E → Fin n → TLetter ρ κ I j} (hx : tilePart s I E j n τ x ≠ 0)
    (hx' : tilePart s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_entry hx
  obtain ⟨r', i', ω', ho', rfl⟩ := exists_entry hx'
  obtain ⟨σ, hσ⟩ := exists_perm_of_cnt ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (move_entry ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [idx] at hk <;> simp only [entry, tileLetters, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem entry_o_inj {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → Words I j}
    (h : entry s E r i ω (.inl false) = entry s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, entry, tileLetters, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => Words.label_bot_injective (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem entry_t_inj {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → Words I j}
    (h : entry s E r i ω (.inl true) = entry s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, entry, tileLetters, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => Words.label_bot_injective (funext (h k).2)⟩

theorem wd_pos (j : ℕ) : 0 < wd j := Real.sqrt_pos.2 (by positivity)

theorem tilePlace_eq (E : Finset ℝ) (j : ℕ) (L : ℝ) : tilePlace E j L = chainPlace (fun e : E => e * wd j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem chainTile_tilePart (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : tilePart s I E j n τ ≠ 0) : ChainTile (tilePart s I E j n τ) (fun e : E => e * wd j) (M * wd j)
      (letterStabilizer (tilePart s I E j n τ)) (letterStabilizerLegAction _) where
  ne := h
  Y_nonneg := mul_nonneg hM0 (wd_pos j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (wd_pos j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (wd_pos j).le⟩
  reads x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_entry hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_entry hx'
    obtain ⟨rfl, rfl⟩ := entry_o_inj ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_entry hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_entry hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [entry, tileLetters, ← hi]
    rw [Words.label_eq_of_le (hmono _ (le_of_mul_le_mul_right hee (wd_pos j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := exists_move b hx hx'
    ⟨⟨_, move_mem σ g⟩, hg⟩

end AbcFoundations.Tiling.PowerParts
