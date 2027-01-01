import ExteriorHigh.Guarded
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

variable {d : Game M K X (upper M K T E t) F} {xs : Play (Letter X)}
  {r : Play (Letter (Positions M K))} {vs ws : Play (Letter K)}

theorem guard_run (h : Valid d xs r vs ws) (g : ∀ n, Guard omegaZ K a (vs n).val) :
    Run M K T E (guarded M K X (upper M K T E t) a) t
      (fun i => (xs i).val) (fun i => (r i).val) (fun i => (vs i).val) (fun i => (ws i).val) := by
  refine ⟨h.run.start,h.progress,h.answer,?_⟩
  intro i k j n l I u A b s y c p
  refine (guarded_iff d.model.1 d.large).mpr ⟨h.run.legal i k j n l I u A b s y c p,guard_of ?_⟩
  obtain ⟨j,k,J,B,hj,hb,eq,_⟩ := shape d.cut (h.admitted n)
  change (vs n).val ∈ I at s
  rw [eq] at s
  exact y.trans _ (fst_in y.trans (snd_in y.trans s))
    (g n _ (natZ_in_omega j) _ (natZ_in_omega k) _ hj _ hb _ (d.cut.ordered hj hb)
      rfl ((tag_iff d.cut).mpr eq))

theorem no_path (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (d : Stretch.System M (rankIn M δ) T E F)
    {letters positions states plays replies : ℕ → Z}
    (p : Stretch.Path M (rankIn M δ) T E letters positions)
    (h : Run M (rankIn M δ) T E L (positions 0) letters states plays replies)
    {r : Play (Letter B)} {v : Play (Letter (rankIn M δ))}
    (fair : Machine.Fair M L r v)
    (sr : states = fun i => (r i).val) (sv : plays = fun i => (v i).val) : False := by
  subst states plays
  suffices ∀ (β : Ord) (i k : ℕ), At (rankIn M δ) T F positions
      (fun i => (v i).val) replies i k β → False from this _ _ _ (initial d (p.1 0) h)
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro i k q
    obtain ⟨γ,lt,R,mem,cof,legal,go⟩ := advance d unb sc p h q
    obtain ⟨n,gt,D,hd,hit⟩ := fair.cofinal m.1 d.large (fun _ z => z)
      (sc.2.1.limit m.1 sc.1.le) k mem cof legal
    exact ih γ lt (i+1) n (go n gt D hd hit)

end
end UniversalDet.ExteriorHigh.Flow
