import Init
import Box3DSupport5Collapse
open Box3DSupport5Collapse

def ZeroSum5_2D (v : Fin 5 → Int × Int) (a : Fin 5 → Int) : Prop :=
  sum5 (fun i => a i * (v i).1) = 0 ∧ sum5 (fun i => a i * (v i).2) = 0

def Minimal5_2D (v : Fin 5 → Int × Int) (a : Fin 5 → Int) : Prop :=
  ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i ∧ b i ≤ a i) → 0 < sum5 b → ZeroSum5_2D v b → ∀ i, b i = a i

-- (3,4): (-3,-4) (-2,-3) (-2,4) (1,1) (3,-3) coef 5 1 19 1 18, sum 44
theorem t34 : ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i ∧ b i ≤ (fun i : Fin 5 => match i with | ⟨0,_⟩ => (5:Int) | ⟨1,_⟩ => 1 | ⟨2,_⟩ => 19 | ⟨3,_⟩ => 1 | ⟨4,_⟩ => 18) i) →
   0 < sum5 b → b 0 * (-3) + b 1 * (-2) + b 2 * (-2) + b 3 * 1 + b 4 * 3 = 0 →
   b 0 * (-4) + b 1 * (-3) + b 2 * 4 + b 3 * 1 + b 4 * (-3) = 0 →
   b 0 = 5 ∧ b 1 = 1 ∧ b 2 = 19 ∧ b 3 = 1 ∧ b 4 = 18 := by
  intro b hb hpos h1 h2
  have h0 := hb 0; have h1' := hb 1; have h2' := hb 2; have h3 := hb 3; have h4 := hb 4
  dsimp at h0 h1' h2' h3 h4
  dsimp [sum5] at hpos
  omega
