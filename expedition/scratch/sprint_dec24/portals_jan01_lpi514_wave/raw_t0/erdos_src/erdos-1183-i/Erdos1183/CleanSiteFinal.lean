import Erdos1183.CleanSiteSquares

/-! Four conditional word inputs. They use exactly one state,
with the same ambient range, law, and output word in every field. -/

namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open scoped Classical
noncomputable section

variable {P : World} {S Y : Finset ℕ} {t C H J N B L x n i k d : ℕ}
    {v : Kit H} {w : ℕ → Bool} {b : Bool}

open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Erdos1183.Terminal.Run.Recipe.Tuning
variable {τ : ℕ}

structure SiteOffers {Ω : Type} [Fintype Ω] (v : Kit H) (m τ B N L : ℕ)
    (μ : Law Ω) (word : Ω → ℕ → Bool) : Prop where
  squares : Pieces.LocalSets μ word N L
  rectangles : Rect.quoted v N L word μ
  panels : Setup.Panels v m τ B N L μ word
  seed : Seeded v m τ N L μ word

theorem offers (z : P.State S C (t+1)) (hf : Solvent P.B) (hz : P.shift = 0)
    (hs : range (N+1) ⊆ S) (ht : endSites N < P.day (t+1))
    (hr : ∀ n ≥ L, SiteRoom P.B B n) (hv : P.book = v.book) :
    SiteOffers v P.top P.B B N L z.law (fun a => (z.read a).output P (P.day t)) := by
  have h := seeded z hf hz hs ht hr hv
  exact ⟨localSets z hf hz hs ht hr, quoted z hf hz hs ht hr hv,
    h.panels (fun n hn => (hr n hn).panel), h⟩

end
end Erdos1183.World.Scan
