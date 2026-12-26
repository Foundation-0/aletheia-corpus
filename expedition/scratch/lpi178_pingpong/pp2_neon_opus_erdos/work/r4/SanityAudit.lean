import Erdos811CliquesConjecture

/-!
# Round 4 non-vacuity / instantiation probes (auditor-written, not part of the study)
-/

open SimpleGraph Erdos811

namespace R4Sanity

/-! ## (a) Concrete balanced 3-colouring of K_4 with a rainbow K_3 -/

/-- `oddSumLab 3` transported to `Fin 4` with labels in `Fin 3`
(same transport as `Erdos811.oddSum_base_exists`). -/
def eZ3 : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).toEquiv
def eV4 : Fin 4 ≃ Option (ZMod 3) := finSuccEquivLast.trans (Equiv.optionCongr eZ3)
def C4 : TopEdgeLabeling (Fin 4) (Fin 3) :=
  TopEdgeLabeling.pullback (EdgeLabeling.compRight (oddSumLab 3) eZ3.symm) eV4.toEmbedding

theorem C4_balanced : IsBalanced C4 := by
  have hbal0 : IsBalancedDeg (EdgeLabeling.compRight (oddSumLab 3) eZ3.symm) 1 := by
    intro k v
    have heq : (((EdgeLabeling.compRight (oddSumLab 3) eZ3.symm)).labelGraph k).neighborSet v
        = ((oddSumLab 3).labelGraph (eZ3 k)).neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
        EdgeLabeling.compRight_get]
      constructor
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [← hc, Equiv.apply_symm_apply]⟩
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [hc, Equiv.symm_apply_apply]⟩
    rw [heq]
    exact oddSumLab_isBalancedDeg (by decide) (eZ3 k) v
  have h := transport_isBalancedDeg eV4 _ 1 hbal0
  intro i v
  exact h i v

/-- The triangle on vertices `0, 1, 2` of `Fin 4` (i.e. `some 0, some 1, some 2`). -/
def tri : (⊤ : SimpleGraph (Fin 3)).Copy (⊤ : SimpleGraph (Fin 4)) :=
  { toHom := { toFun := Fin.castSucc, map_rel' := fun {_ _} h => (Fin.castSucc_injective _).ne h }
    injective' := Fin.castSucc_injective _ }

theorem C4_has_rainbow_K3 :
    ∃ f : (⊤ : SimpleGraph (Fin 3)).Copy ⊤, IsRainbow f.toHom C4 := by
  refine ⟨tri, ?_⟩
  rw [isRainbow_top_iff]
  decide

/-- Sanity: the colouring really is "sum mod 3" on the triangle and "2x" to the apex `3`. -/
example : (C4.get 0 1 (by decide) : ℕ) = 1 ∧ (C4.get 0 2 (by decide) : ℕ) = 2 ∧
    (C4.get 1 2 (by decide) : ℕ) = 0 ∧ (C4.get 1 3 (by decide) : ℕ) = 2 := by decide

/-- Hence `IsBalanced` and `IsRainbow` are satisfiable simultaneously (non-vacuous). -/
theorem part_a : ∃ C : TopEdgeLabeling (Fin 4) (Fin 3), IsBalanced C ∧
    ∃ f : (⊤ : SimpleGraph (Fin 3)).Copy ⊤, IsRainbow f.toHom C :=
  ⟨C4, C4_balanced, C4_has_rainbow_K3⟩

/-! ## (a') `HasRainbowProperty` is not vacuously false: K_2 HAS it. -/

theorem fin2_edges_eq : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → s(a, b) = s(c, d) := by decide

theorem K2_hasRainbowProperty : HasRainbowProperty (⊤ : SimpleGraph (Fin 2)) := by
  unfold HasRainbowProperty
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn _ C _ => ?_⟩
  let f : (⊤ : SimpleGraph (Fin 2)).Copy (⊤ : SimpleGraph (Fin n)) :=
    { toHom := { toFun := Fin.castLE hn, map_rel' := fun {_ _} h => (Fin.castLE_injective hn).ne h }
      injective' := Fin.castLE_injective hn }
  refine ⟨f, ?_⟩
  rintro ⟨e1, he1⟩ ⟨e2, he2⟩ _
  apply Subtype.ext
  induction e1 using Sym2.inductionOn with
  | _ a b =>
    induction e2 using Sym2.inductionOn with
    | _ c d => exact fin2_edges_eq a b c d he1 he2

/-! ## (b) Instantiations of the headline theorem -/

example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := erdos_811_variants_cliques_conjecture 4 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 5)) := erdos_811_variants_cliques_conjecture 5 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 6)) := erdos_811_variants_cliques_conjecture 6 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 7)) := erdos_811_variants_cliques_conjecture 7 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 8)) := erdos_811_variants_cliques_conjecture 8 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 9)) := erdos_811_variants_cliques_conjecture 9 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 10)) := erdos_811_variants_cliques_conjecture 10 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 11)) := erdos_811_variants_cliques_conjecture 11 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 12)) := erdos_811_variants_cliques_conjecture 12 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 13)) := erdos_811_variants_cliques_conjecture 13 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 14)) := erdos_811_variants_cliques_conjecture 14 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 15)) := erdos_811_variants_cliques_conjecture 15 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 16)) := erdos_811_variants_cliques_conjecture 16 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 17)) := erdos_811_variants_cliques_conjecture 17 (by norm_num)
example : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 100)) := erdos_811_variants_cliques_conjecture 100 (by norm_num)

end R4Sanity

/-! ## (c) Fidelity: the FormalConjectures text, copied verbatim into a fresh namespace
(with `SimpleGraph.IsRainbow` from `FormalConjecturesForMathlib` copied verbatim), closed
by the study's theorems. Any divergence in definitions would make these `exact`s fail. -/

namespace FCRef

open Filter SimpleGraph

def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

theorem erdos_811.variants.clemen_wagner (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C :=
  Erdos811.erdos_811_variants_clemen_wagner k hk

theorem erdos_811.variants.k4 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) :=
  Erdos811.erdos_811_variants_k4

theorem erdos_811.variants.axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C :=
  Erdos811.erdos_811_variants_axenovich_clemen ℓ k hℓ hodd hk

theorem erdos_811.variants.cliques (q : ℕ) (hq : 10 ≤ q) (hq4 : q % 4 = 2 ∨ q % 4 = 3) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) :=
  Erdos811.erdos_811_variants_cliques q hq hq4

theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) :=
  Erdos811.erdos_811_variants_cliques_conjecture q hq

end FCRef

#print axioms R4Sanity.part_a
#print axioms R4Sanity.K2_hasRainbowProperty
#print axioms FCRef.erdos_811.variants.cliques_conjecture
#print axioms FCRef.erdos_811.variants.axenovich_clemen
