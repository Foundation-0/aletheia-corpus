import Erdos1183.TreeVotes

/-! Every label of a descendant can be checked against the same
coarse observation, with uniform load on the parent interval. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n : ℕ} {r : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {v : Kit H} {ω : Ω} {b : Bool}

theorem index {f : Flavor} (h : Scale P.kit P.B F.R n)
    (hf : ValidFlavor P C f i n) : i ≤ idx n+3 := by
  cases f with
  | mixed => rw [show i=idx n-C from hf];omega
  | anchor => exact hf.2
  | seed => rw [show i=seedEpoch P.B (idx n) from hf];have := h.early;omega

theorem bits (v : Kit H) (n : ℕ) : n ≤ v.book.D (idx n+1) := by
  refine le_trans ?_ (v.place (Nat.zero_lt_succ (idx n))).1
  exact (lg_hi _).le.trans (Nat.pow_le_pow_right (by decide)
    (show lg n+1 ≤ 2^(idx n+1) from lg_hi _))

theorem loads (P : World) {x : ℕ} (ht : idx n < P.top) :
    Many.Loads (P.refined (idx n+3)) (interval x n) (load P.kit (idx n)) :=
  Layout.sign_load ht (Profile.fits_interval (bits P.kit n)) _ _ P.shift

theorem project (A : Setup F) (P : World) (S : Finset ℕ) (C N L n : ℕ)
    (w : Ω → ℕ → Bool) :
    (votes A P S C N L w).Projects n (P.refined (idx n+3)) := by
  intro x y hx _ h
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hz
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hz'
  have hh := (token_eq.mp (hu'.trans hv'.symm)).2
  have hi : x.2.2.1 ≤ idx n+3 := (tagged (t := x.2) hx).2
  have he : P.refined (idx n+3) u = P.refined (idx n+3) v :=
    Layout.key_eq.mpr ((Layout.key_eq.mp hh).mono (back_mono hi) hi le_rfl)
  exact disjoint_left.mp h (mem_image_of_mem _ hu) (mem_image.mpr ⟨v,hv,he.symm⟩)

theorem projects (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (w : Ω → ℕ → Bool) (ht : idx (N+1) < P.top)
    (hs : ∀ n ≥ L, Scale P.kit P.B F.R n) :
    (votes A P S C N L w).Projection F N L := by
  intro n hn hN
  have h := hs _ hn
  have hu : units (lg n) F.R ≤ units (lg n) F.c :=
    units_mono F.positive.2.2.1 (by have := F.chain;omega) _
  exact ⟨_,inferInstance,P.refined (idx n+3),load P.kit (idx n),project A P S C N L n w,
    h.room.trans (two_mono hu),h.types_card,fun x _ =>
      loads _ ((lg_mono (lg_mono hN)).trans_lt ht)⟩

variable [Fintype Ω] {μ : Law Ω}

theorem passed (hs : ∀ n ≥ L, Scale P.kit P.B F.R n) :
    A.Passed P S C N L μ w (votes A P S C N L w) := by
  intro ω _ r hr hp hc hv ht b _
  constructor
  · by_contra he
    have hh : (idx r.n,0,none,b) ∈ types r.n := by simp [types]
    exact hv (r,idx r.n,0,none,b)
      (mem_tests.mpr ⟨rfl,hh,hr,hp,rfl,rfl⟩) ⟨hr,hp,⟨rfl,rfl⟩,hc,ht,he⟩
  intro f i hi he
  have hu := index (hs _ hr.enough) hi
  have hh : (idx r.n,i,some f,b) ∈ types r.n := by simp [types];omega
  exact hv (r,idx r.n,i,some f,b)
    (mem_tests.mpr ⟨rfl,hh,hr,hp,rfl,hi⟩) ⟨hr,hp,⟨rfl,hi⟩,hc,ht,he⟩

end
end Erdos1183.Tree.Compare.Clock.Labels

