import Erdos1183.CleanReach

/-!
A deterministic atlas for one round. Only the key, symbol and token
decoders must be fixed on the input support. Retention, incidence,
and the eligible guard levels follow from the actual reached failure.
-/
namespace Erdos1183.Near.Schedule.Round
open Finset Law
open scoped Classical
noncomputable section

variable {α τ M F γ : Type*} {κ : ℕ → ℕ → Type*}
  [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)]
  {r : Round α τ κ} {P S : List Slot} {g : Slot} {ν : Law α}
  {μ : Law r.Space} {x : r.Space} {j : τ}

structure Atlas (r : Round α τ κ) (ν : Law α) (M F γ : Type*) where
  key : ∀ j u l, Fin (r.row j).length → κ u l
  fixed : ∀ j a, 0 < ν.mass a → (r.row j).key a = key j
  letters : ∀ j, Symbols (r.row j).length M F
  palette : Palette τ M F
  token : ∀ j, Fin (r.row j).length → γ
  unique : ∀ j, Function.Injective (token j)
  collision : ∀ j k x y, token j x = token k y →
    (letters j).main x ∈ palette.signs k (r.row j).height

namespace Atlas
variable (a : Atlas r ν M F γ)

def eligible (g : Slot) (k : κ g.1 g.2) (j : τ) :=
  r.raw.keep {z | 0 < ν.mass z} g j ∧ k ∈ univ.image (a.key j g.1 g.2) ∧
  (r.row j).height ≤ g.1 ∧ ((r.row j).height < g.1 →
    group (r.row j).height ≤ g.2 ∧ g.2 ≤ group (r.row j).height+1)

def design (hf : r.fit) (hg : g ∈ r.slots) (k : κ g.1 g.2) : Design τ κ M F γ where
  size j := (r.row j).length
  active := a.eligible g k
  form j hj :=
    { J := (r.row j).birth
      i := (r.row j).height
      t := g.1
      h := g.2
      A := r.rates
      scale := (hf j).scale
      lower := hj.2.2.1
      upper := by
        have hh := (hf j).near
        have hu : g.1 < r.start + r.count := (mem_program.mp hg).2.1
        omega
      slot := (mem_program.mp hg).2.2
      reached := hj.2.2.2
      key := a.key j }
  letters := a.letters
  palette := a.palette
  token := a.token
  unique := a.unique
  collision j _ k _ := a.collision j k

variable {a} {k : κ g.1 g.2} {v : Column κ g}

theorem eligible_of_failure (a : Atlas r ν M F γ) (hr : r.reached ν P μ)
    (he : r.slots = P ++ g::S) (hx : 0 < μ.mass x) (hf : r.fit) (ha : r.admitted ν)
    (hv : v ∈ (((r.code ν).test g j x).atKey k).bad) : a.eligible g k j := by
  obtain ⟨hk,hm,hi,hl,_⟩ := hr.failure he hx hf ha hv
  rw [a.fixed _ _ (hr.tests (prefix_order he) hx).1] at hm
  exact ⟨hk,hm,hi,hl⟩

variable {ι : Type*} {b : Board (r.row j).length ι κ} {y : ι → Bool}

theorem accepts {hf : r.fit} {hg : g ∈ r.slots} {hj : (a.design hf hg k).active j}
    (hr : r.reached ν P μ) (he : r.slots = P ++ g::S) (hx : 0 < μ.mass x)
    (ha : r.admitted ν) (hv : v ∈ (((r.code ν).test g j x).atKey k).bad)
    (hs : b.toForm = (a.design hf hg k).form j hj)
    (hb : b.Matches ((r.row j).seen r.start (record g x v)) ((r.row j).target x.1) y) :
    b.Accepts y := by
  refine ⟨_,_,hb,?_⟩
  rw [hs]
  exact (hr.failure he hx hf ha hv).2.2.2.2

end Atlas
end
end Erdos1183.Near.Schedule.Round
