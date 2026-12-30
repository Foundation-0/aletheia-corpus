import PCurvature.Units.OperatorAction.CharacteristicPolynomial

namespace PCurvatureTheory.Diag.Action
open Matrix Polynomial Finset
variable {S E κ J : Type*} [CommRing S] [Algebra ℚ S] [Ring E] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

structure Normal (o : S →+ E) (ξ : Matrix J κ S) (u : Matrix κ J S) (Z : Set S) where
  D : κ → J → Derivation ℚ S S
  u_mul (a j f) : o (u a j) * o f = o (u a j * f + D a j f)
  D_ξ (a j i b) : D a j (ξ i b) = if b = a then if i = j then 1 else 0 else 0
  D_u (a j b i) : D a j (u b i) = 0
  D_Z (a j) {z} : z ∈ Z → D a j z = 0
  one : o 1 = 1
  mul_u (a j f) : o (u a j * f) = o f * o (u a j)
  ξ_mul (j a f) : o (ξ j a * f) = o (ξ j a) * o f
  Z_mul {z} : z ∈ Z → ∀ f, o (z * f) = o z * o f

variable {o : S →+ E} {ξ : Matrix J κ S} {u : Matrix κ J S} {Z : Set S} {A : Matrix κ κ S} {ρ ρ' : Matrix J J S}

theorem Normal.shift (h : Normal o ξ u Z) (hA : ∀ a b, A a b ∈ Z) (hρ : ∀ a b, ρ a b ∈ Z) {v : κ → S} {y : J → S}
    (hv : ∀ a j b, h.D a j (v b) = 0) (hy : ∀ a j b, h.D a j (y b) = 0) {e : ℕ → S}
    (he : ∀ a j n, h.D a j (e n) = v a * y j * e (n + 1)) (i : ℕ) :
    o ((A + u * ρ * ξ).charpoly.coeff i) * o (e 0) =
      o ((A + u * ρ * ξ).charpoly.coeff i * e 0 - (vecMulVec v y * ρ * ξ * adj (A + u * ρ * ξ) i).trace * e 1) := by
  let P (q : S[X]) := ∀ e : S[X] →ₗ[S] S, (∀ a j n, h.D a j (e (X ^ n)) = v a * y j * e (X ^ (n + 1))) → o (q.coeff 0) * o (e 1) = o (e q)
  let G : Subring S[X] :=
    { carrier := {r | ∀ q, P q → P (r * q)}
      mul_mem' := fun a b q hq => by rw [mul_assoc]; exact a _ (b _ hq)
      one_mem' := by simp
      add_mem' := fun a b q hq e he => by simp only [add_mul, coeff_add, map_add, a q hq e he, b q hq e he]
      zero_mem' := fun q _ e _ => by simp
      neg_mem' := fun a q hq e he => by simp only [neg_mul, coeff_neg, map_neg, a q hq e he] }
  have hC {x : S} (hx : ∀ f, o (x * f) = o x * o f) : C x ∈ G := fun q hq e he => by
    rw [coeff_C_mul, hx, mul_assoc, hq e he, ← hx, C_mul', map_smul, smul_eq_mul]
  have hu (a j) : C (u a j) + X * C (v a) * C (y j) ∈ G := fun q hq e he => by
    let e' := e ∘ₗ LinearMap.mulLeft S (C (u a j) + X * C (v a) * C (y j))
    have E (n : ℕ) : e' (X ^ n) = u a j * e (X ^ n) + v a * y j * e (X ^ (n + 1)) := by
      rw [← smul_eq_mul (u a j), ← smul_eq_mul (_ * _), ← map_smul, ← map_smul, ← map_add]
      exact congrArg e (by simp only [LinearMap.mulLeft_apply, ← C_mul', map_mul]; ring)
    have E0 := E 0
    rw [← he, pow_zero] at E0
    refine .trans ?_ (hq e' fun b i n => ?_)
    · simp [h.mul_u a j (q.coeff 0), mul_assoc, h.u_mul, E0]
    · simp only [E, map_add, Derivation.leibniz, he, hv, hy, h.D_u, smul_eq_mul]; ring
  set L := A + u * ρ * ξ
  let M : Matrix κ κ S[X] := A.map C + (u.map C + vecMulVec (fun a => X * C (v a)) fun j => C (y j)) * ρ.map C * ξ.map C
  have hM (a b) : M a b ∈ G := add_mem (hC (h.Z_mul (hA a b))) <| sum_mem fun j _ =>
    mul_mem (sum_mem fun i _ => mul_mem (hu a i) (hC (h.Z_mul (hρ i j)))) (hC (h.ξ_mul j b))
  have mem : M.charpoly.coeff i ∈ G := by
    rw [show M = (of fun a b => (⟨_, hM a b⟩ : G)).map G.subtype from rfl, charpoly_map, coeff_map]; exact Subtype.prop _
  have eq : M.charpoly.coeff i = monomial 0 (L.charpoly.coeff i) - monomial 1 (vecMulVec v y * ρ * ξ * adj L i).trace := by
    have : (vecMulVec (fun a => X * C (v a)) fun j => C (y j)) = (X : S[X]) • (vecMulVec v y).map C := by
      ext1; simp only [vecMulVec_apply, Matrix.smul_apply, Matrix.map_apply, map_mul, smul_eq_mul, mul_assoc]
    rw [show M = L.map C + (vecMulVec (fun a => X * C (v a)) fun j => C (y j)) * ρ.map C * ξ.map C by
      simp only [M, L, Matrix.map_add _ (map_add C), Matrix.map_mul, Matrix.add_mul, add_assoc]]
    conv_lhs => rw [vecMulVec_mul, vecMulVec_mul, charpoly_add_vecMulVec, ← vecMulVec_mul, ← vecMulVec_mul]
    rw [this]
    simp only [charpoly_map, coeff_map, adj_map, Matrix.smul_mul, ← Matrix.map_mul, trace_smul, ← AddMonoidHom.map_trace,
      smul_eq_mul, X_mul_C, C_mul_X_eq_monomial, monomial_zero_left]
  let l : S[X] →ₗ[S] S := lsum fun n => LinearMap.mulRight S (e n)
  have hl (n c) : l (monomial n c) = c * e n := by simp [l]
  have := mem 1 (fun e _ => by simp [h.one]) l (by simpa [X_pow_eq_monomial, hl] using he)
  rw [mul_one, eq, l.map_sub, hl, hl, ← monomial_zero_one, hl] at this
  simpa using this

theorem Normal.mul (h : Normal o ξ u Z) (hA : ∀ a b, A a b ∈ Z) (hρ : ∀ a b, ρ a b ∈ Z) (hρ' : ∀ a b, ρ' a b ∈ Z)
    {z} (hz : z ∈ rankOne (A + u * ρ' * ξ)) (i : ℕ) :
    o ((A + u * ρ * ξ).charpoly.coeff i) * o z.1 =
      o ((A + u * ρ * ξ).charpoly.coeff i * z.1 - (z.2 * (u * (ρ' * ρ) * ξ) * adj (A + u * ρ * ξ) i).trace) := by
  induction hz using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ a b =>
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, a, b, add_mul, trace_add, map_sub]; abel
  | smul_mem c z hz =>
    obtain ⟨n, v, w, rfl⟩ := hz
    set β := (vecMulVec v w).map (algebraMap ℚ S)
    have hβ : β = vecMulVec (algebraMap ℚ S ∘ v) (algebraMap ℚ S ∘ w) := by ext; simp [β, vecMulVec_apply]
    set l := (β * (A + u * ρ' * ξ)).trace with hl
    set y := (algebraMap ℚ S ∘ w) ᵥ* u ᵥ* ρ' with hy
    have hβ' : β * u * ρ' = vecMulVec (algebraMap ℚ S ∘ v) y := by rw [hβ, vecMulVec_mul, vecMulVec_mul]
    have Dy (a j b) : h.D a j (y b) = 0 := by
      simp only [hy, vecMul, dotProduct]; simp [h.D_u, h.D_Z _ _ (hρ' _ _)]
    have Dl (a j) : h.D a j l = algebraMap ℚ S (v a) * y j := by
      rw [hl, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ', trace_add]
      simp [trace, mul_apply, hβ, vecMulVec_apply, h.D_Z _ _ (hA _ _), Dy, h.D_ξ]
    have := h.shift hA hρ (v := algebraMap ℚ S ∘ v) (by simp) Dy (e := fun m => c • (n.descFactorial m * l ^ (n - m))) (fun a j m => by
      simp only [Derivation.map_smul, Derivation.leibniz, Derivation.leibniz_pow, Dl, Derivation.map_natCast, Nat.descFactorial_succ]
      simp only [Algebra.smul_def, Nat.sub_sub, Nat.cast_mul, Function.comp, Algebra.algebraMap_self, RingHom.id_apply, eq_natCast]; ring) i
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, Nat.descFactorial_one, ← hβ'] at this
    rw [Prod.smul_mk, this]; congr 2
    simp only [Matrix.smul_mul, trace_smul, Matrix.mul_assoc, smul_eq_mul, mul_smul_comm]
    rw [mul_comm]

theorem transpose_mem_rankOne {L : Matrix κ κ S} {z} (hz : z ∈ rankOne L) : (z.1, z.2ᵀ) ∈ rankOne Lᵀ := by
  induction hz using Submodule.span_induction with
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul c x _ a => exact Submodule.smul_mem _ c a
  | mem z hz =>
    obtain ⟨n, v, w, rfl⟩ := hz
    refine Submodule.subset_span ⟨n, w, v, ?_⟩
    simp only [← transpose_vecMulVec v w, transpose_map, trace_transpose_mul, transpose_smul]

theorem Normal.commute (h : Normal o ξ u Z) (h' : Normal (MulOpposite.opAddEquiv.toAddMonoidHom.comp o) uᵀ ξᵀ Z)
    (hA : ∀ a b, A a b ∈ Z) (hρ : ∀ a b, ρ a b ∈ Z) (hρ' : ∀ a b, ρ' a b ∈ Z) {t : S} (ht : IsLeftRegular t)
    (e : ρ' - ρ = t • (ρ' * ρ)) (e' : ρ' - ρ = t • (ρ * ρ')) {z} (hz : z ∈ rankOne (A + u * ρ' * ξ))
    (hc : Commute z.2 (A + u * ρ' * ξ)) (i : ℕ) : Commute (o ((A + u * ρ * ξ).charpoly.coeff i)) (o z.1) := by
  have T (ρ : Matrix J J S) : Aᵀ + ξᵀ * ρᵀ * uᵀ = (A + u * ρ * ξ)ᵀ := by simp [Matrix.mul_assoc]
  have := h'.mul (A := Aᵀ) (ρ := ρᵀ) (ρ' := ρ'ᵀ) (fun a b => hA b a) (fun a b => hρ b a) (fun a b => hρ' b a)
    (T ρ' ▸ transpose_mem_rankOne hz) i
  rw [T, charpoly_transpose, adj_transpose] at this
  refine (h.mul hA hρ hρ' hz i).trans (.trans ?_ (congrArg MulOpposite.unop this).symm)
  refine congrArg (fun x => o ((A + u * ρ * ξ).charpoly.coeff i * z.1 - x)) (ht ?_)
  have Q {r} (e : ρ' - ρ = t • r) : t • (u * r * ξ) = (A + u * ρ' * ξ) - (A + u * ρ * ξ) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e, Matrix.mul_sub, Matrix.sub_mul]; abel
  simp only [← transpose_mul, trace_transpose, ← Matrix.mul_assoc u (ρ * ρ')]
  rw [← smul_eq_mul t, ← smul_eq_mul t, ← trace_smul, ← trace_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, Q e, ← Matrix.mul_smul,
    ← Matrix.smul_mul, Q e']
  generalize A + u * ρ' * ξ = L' at hc; generalize A + u * ρ * ξ = L
  simp only [mul_sub, sub_mul, trace_sub]
  rw [hc.eq, trace_mul_comm (adj L i), mul_assoc z.2, ← adj_comm, trace_mul_comm z.2, mul_assoc (adj L i)]

end PCurvatureTheory.Diag.Action
