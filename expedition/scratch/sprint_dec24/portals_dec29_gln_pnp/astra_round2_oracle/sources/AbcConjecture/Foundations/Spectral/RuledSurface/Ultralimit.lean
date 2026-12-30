module

public import AbcConjecture.Foundations.Spectral.RuledSurface.Quadrilateral

@[expose] public section

open Set Filter Topology

namespace AbcFoundations

namespace Ruled

theorem exists_ultralimit_geodesic {P : ℕ → Type} (G : ∀ n, GeoPFun (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeoPFun Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.geo p q r) = (G n).geo (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).d_triangle _ (o n) _).trans (add_le_add ((G n).d_comm _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := PFun.exists_ultralimit₂ 𝒰 (fun n => (G n).comap fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [PFun.comap_d]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [PFun.comap_d] using PFun.tendsto_d hF p q
  have geoBdd : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).geo (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).d_triangle _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).geo_spec _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).d_nonneg _ _) hr.2).trans (hb' n)
  let geo : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).geo (p.1 n) (q.1 n) r, geoBdd p q r hr⟩ else p
  have hgeo : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (geo p q r).1 n = (G n).geo (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [geo, dite_eq_left hr]
  refine ⟨Q, ⟨F, geo, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, hgeo, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [hgeo n p q r hr, ((G n).geo_spec _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [hgeo n p q r hr, ((G n).geo_spec _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → E2} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def frac (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem frac_mem (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : frac R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem frac_sub (hR : 0 < R) (s t : ℝ) : (frac R s - frac R t) * (2 * R) = s - t := by
  unfold frac; field_simp; ring

theorem frac_self (hR : 0 < R) : frac R R = 1 := by
  unfold frac; field_simp; ring

theorem frac_neg : frac R (-R) = 0 := by simp [frac]

theorem dist_sq_eq (hR : 0 < R) (a b : E2) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((frac R (a 0) - frac R (b 0)) ^ 2 + (frac R (a 1) - frac R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← frac_sub hR (a 0),
    ← frac_sub hR (a 1)]
  ring

noncomputable def phi (G : GeoPFun P) (k : Bool → Bool → P) (R : ℝ) (a : E2) : P :=
  surf G (k false false) (k true false) (k true true) (k false true) (frac R (a 0)) (frac R (a 1))

def Short (pos : Λ → E2) (c : Bool → Bool → Λ) (G : GeoPFun P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_inj {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem Short.corner {G : GeoPFun P} {ι : Λ → P} (h : Short pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := corner_inj hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem dist_corner_sq (i j : Bool) (a : E2) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - frac R (a 0)) ^ 2 + ((if j then 1 else 0) - frac R (a 1)) ^ 2) := by
  rw [dist_sq_eq hR, hc]
  cases i <;> cases j <;> simp [frac_self hR, frac_neg]

theorem Short.side {G : GeoPFun P} {ι : Λ → P} (h : Short pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.corner hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := corner_inj hR hc he
    cases i <;> cases j <;> rfl
  · rw [dist_corner_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [frac_self hR, frac_neg] at hij ⊢

theorem Short.phi_lipschitz {G : GeoPFun P} {ι : Λ → P} (h : Short pos c G ι) {a a' : E2} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (phi G (fun i j => ι (c i j)) R a) (phi G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (surf_lipschitz (L := 2 * R) (h.side hR hc (by simp)) (h.side hR hc (by simp)) (h.side hR hc (by simp))
    (h.side hR hc (by simp)) (frac_mem hR (ha 0)) (frac_mem hR (ha 1)) (frac_mem hR (ha' 0))
    (frac_mem hR (ha' 1))).trans_eq ?_
  rw [← frac_sub hR (a 0), ← frac_sub hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem Short.phi_eq {G : GeoPFun P} {ι : Λ → P} (h : Short pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : E2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (phi G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : IsSquare G.toPFun (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    isSquare_of_le _ (h.side hR hc (by simp)) (h.side hR hc (by simp)) (h.side hR hc (by simp))
      (h.side hR hc (by simp)) (by rw [G.d_comm (ι (c false false))]; linarith)
  have near : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - frac R (pos p 0)) ^ 2 + ((if j then 1 else 0) - frac R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.d_comm _ _ ▸ sq.bd, sq.bd, G.d_comm _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [frac_self hR, frac_neg] <;> linarith
    · rw [← dist_corner_sq hR hc]
      exact pow_le_pow_left₀ (G.d_nonneg _ _) (h.corner hR hc i j he) 2
  refine (sq_eq_sq₀ (G.d_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_eq hR]
  exact sq.surf_sq_eq ⟨by simpa using near false false, by simpa using near true false, by simpa using near true true,
    by simpa using near false true⟩ (frac_mem hR (hp 0)) (frac_mem hR (hp 1)) (frac_mem hR (ha 0)) (frac_mem hR (ha 1))

theorem Short.bound {G : GeoPFun P} {ι : Λ → P} (h : Short pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.d_triangle (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.side hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.side hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.corner hR hc false false he]

theorem tendsto_phi {P : ℕ → Type} (G : ∀ n, GeoPFun (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, Short pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : E2} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (phi (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, hgeo, hlim⟩ := exists_ultralimit_geodesic G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : Short pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.phi_eq hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [phi, surf, hgeo n _ _ _ (frac_mem hR (ha 0)), hgeo n _ _ _ (frac_mem hR (ha 1)), hι]

end

end Ruled

end AbcFoundations
