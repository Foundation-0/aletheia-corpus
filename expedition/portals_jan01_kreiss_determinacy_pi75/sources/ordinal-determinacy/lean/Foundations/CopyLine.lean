import Foundations.CopyNext

/-! The ambient sequence of models is indexed by time. A shift can
reach back to an earlier source. At that source its small domain must
lie inside the support shared with the next model in time order. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing
variable {W' L' P' : ℕ → Z} {f : ℕ → Z → Z} {m' : ℕ}

def Padding (R A J : Z) := A ∈ R ∧ Lift.Closed R A ∧ J ∈ A

def Active (M Q R A I J : Z) := ∃ D ∈ M, ∃ j, graphOn Q j ∈ M ∧
  Shift Q R D I J j ∧ Padding D A J

structure Line (M : Z) (W L : ℕ → Z) : Prop where
  inside : ∀ n, W n ∈ M
  model : ∀ n, ModelsZFC (W n)
  small : ∀ n, Lists M omegaZ (W n)
  support : ∀ n, L n ∈ W n
  rich : ∀ n, Lift.Rich (W n) (L n)
  rises : ∀ i n, i < n → L i ∈ L n
  step : ∀ n, Padding (W n) (W (n+1)) (L n) ∨
    ∃ i ≤ n, ∃ I, (i < n → I ∈ L i) ∧ Active M (W i) (W n) (W (n+1)) I (L n)

def Agrees (J : Z) (σ τ : Z → Z) := σ J = τ J ∧ ∀ x ∈ J, σ x = τ x

structure History (M : Z) (W L P : ℕ → Z) (f : ℕ → Z → Z) (n : ℕ) : Prop where
  maps : ∀ i ≤ n, Replica M (W i) (P i) (f i)
  lower : ∀ i k, i < k → k ≤ n → P k ∈ P i
  agree : ∀ i k, i < k → k ≤ n → Agrees (L i) (f i) (f k)

theorem lift_padding (m : ModelsZF M) (q : ModelsZF Q) (u : Replica M Q P τ)
    (a : ModelsZFC A) (p : Padding Q A J) :
    ∃ X ∈ P, ∃ ρ, Replica M A X ρ ∧ Agrees J τ ρ := by
  obtain ⟨b,c,_⟩ := p
  have e := u.elem
  have v := e.maps b
  have t := u.model.1.trans
  have y := m.trans _ u.target v
  have g : A ∈ M := by
    have k : pair A (τ A) ∈ graphOn Q τ := pair_graphOn.mpr ⟨b,rfl⟩
    exact fst_in m.trans (m.trans _ u.graph k)
  refine ⟨_,v,τ,⟨y,up_inner e q.trans t b a,?_,m.restrictGraph u.graph g
    (fun _ l => q.trans _ b l),restriction e q.trans t b⟩,rfl,fun _ _ => rfl⟩
  intro f h i
  exact (closed e q t b).mp c _ (u.closed _ h (fun n => t _ v (i n))) i

theorem rich_power (p : Lift.Rich P J) (s : S ⊆ P) (v : J ∈ S) (t : S.IsTransitive)
    (i : I ∈ J) : ambient P I = ambient S I := by
  ext z
  constructor
  · intro k
    obtain ⟨h,a⟩ := mem_inter.mp k
    exact mem_inter.mpr ⟨h,t _ v (p.subsets _ i _ a (mem_powerset.mp h))⟩
  intro k
  obtain ⟨h,a⟩ := mem_inter.mp k
  exact mem_inter.mpr ⟨h,s a⟩

theorem Line.compatible (d : Line M W' L') (b : History M W' L' P' f n)
    (i : m' ≤ n) (a : I ∈ W' m') (k : m' < n → I ∈ L' m') :
    ambient (P' m') (f n I) = ambient (P' n) (f n I) ∧
      ∀ A ∈ ambient (W' m') I, f m' A = f n A := by
  rcases i.eq_or_lt with rfl|lt
  · exact ⟨rfl,fun _ _ => rfl⟩
  have e := b.maps _ lt.le
  have h := b.maps _ le_rfl
  have w := b.agree _ _ lt le_rfl
  have u := d.rich m'
  have p := d.support m'
  have l := (Copy.rich e.elem (d.model _).1 e.model.1.trans p).mp u
  have z := (d.model n).1.trans _ (d.support n) (d.rises _ _ lt)
  have v : f m' (L' m') ∈ P' n := w.1.symm ▸ h.elem.maps z
  have o := (e.elem.mem a p).mp (k lt)
  rw [w.2 _ (k lt)] at o
  refine ⟨rich_power l (fun _ g => e.model.1.trans _ (b.lower _ _ lt le_rfl) g) v
    h.model.1.trans o,?_⟩
  intro A r
  obtain ⟨q,x⟩ := mem_inter.mp r
  exact w.2 _ (u.subsets _ (k lt) _ x (mem_powerset.mp q))

end
end UniversalDet.Foundations.Copy
