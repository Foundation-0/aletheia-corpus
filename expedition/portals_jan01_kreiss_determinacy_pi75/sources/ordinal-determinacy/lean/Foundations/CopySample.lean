import Foundations.CopySmall

/-! A single sample of the entire system. Its parameter set need
only list the models, supports and graphs, not their elements. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing
variable {W' L' P' : ℕ → Z} {f : ℕ → Z → Z} {m' : ℕ}

structure Sample (M B H T : Z) (ρ : Z → Z) : Prop where
  member : H ∈ M
  model : ModelsZFC H
  trans : T.IsTransitive
  small : Lists M omegaZ H
  graph : graphOn H ρ ∈ M
  elem : Elementary (fun _ => False) H T ρ
  contains : ∀ z ∈ B, ∃ a ∈ H, ρ a = z

theorem sample (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (b : B ∈ M) (l : Lists M omegaZ B) : ∃ H T ρ, Sample M B H T ρ := by
  obtain ⟨δ,d,s⟩ := u _ (m.1.rankOrdinal b)
  have z := Magidor.zfc m s
  have k := count_of_lists m.1 b (fun _ a => z.1.trans _ (rankIn_iff.mpr ⟨b,d⟩) a) l
  obtain ⟨_,a,t,r,_,g,e,c⟩ := Hull.countable m (m.1.rank_mem s.2.1.1) z.1.trans k
  exact ⟨_,_,_,a,down e t z,z.1.trans,r,g,e,c⟩

namespace Sample
variable (v' : Sample M B H T ρ)
include v'

theorem listed (q : Q ∈ H) : Lists M omegaZ Q :=
  v'.small.adjust (fun _ h => h) (fun _ i => v'.model.1.trans _ q i)

theorem old (m : ModelsZF M) (q : Q ∈ H) : Q ∈ M := m.trans _ v'.member q

theorem replica (m : ModelsZF M) (q : Q ∈ H) (z : ModelsZFC (ρ Q))
    (a : ρ Q ∈ M) (c : Lift.Closed M (ρ Q)) : Replica M Q (ρ Q) ρ :=
  ⟨a,z,c,m.restrictGraph v'.graph (v'.old m q) (fun _ i => v'.model.1.trans _ q i),
    restriction v'.elem v'.model.1.trans v'.trans q⟩

theorem model_of (q : Q ∈ H) (z : ModelsZFC (ρ Q)) : ModelsZFC Q :=
  down_inner v'.elem v'.model.1.trans v'.trans q z

theorem padding (r : R ∈ H) (a : A ∈ H) (j : J ∈ H) (z : ModelsZFC (ρ R))
    (p : Padding (ρ R) (ρ A) (ρ J)) : Padding R A J := by
  have ar := (v'.elem.mem a r).mpr p.1
  have e := restriction v'.elem v'.model.1.trans v'.trans r
  exact ⟨ar,(closed e (v'.model_of r z).1 z.1.trans ar).mpr p.2.1,
    (v'.elem.mem j a).mpr p.2.2⟩

theorem active (m : ModelsZF M) (q : Q ∈ H) (r : R ∈ H) (a : A ∈ H) (j' : J ∈ H)
    (i : I ∈ H) (x : D ∈ B) (g : graphOn (ρ Q) j ∈ B)
    (w : Shift (ρ Q) (ρ R) D (ρ I) (ρ J) j) (p : Padding D (ρ A) (ρ J)) :
    Active M Q R A I J := by
  obtain ⟨_,l,rfl⟩ := v'.contains _ x
  obtain ⟨_,u,b⟩ := v'.contains _ g
  obtain ⟨_,rfl,s⟩ := reflect_shift v'.elem v'.model.1 v'.trans q r l i j' u b w
  exact ⟨_,v'.old m l,_,v'.old m u,s,v'.padding l a j' w.target p⟩

end Sample
end
end UniversalDet.Foundations.Copy
