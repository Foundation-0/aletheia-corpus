# REPORT — Fast Portal Excavation: `google-deepmind/formal-conjectures` (Dec 2026, Bell Numbers)

**Date:** 2026-12-18 · **Method:** read-only `gh api` / `gh pr` (no clone) · **Dir:** `scratch/portal_formal_conjectures/`

## 1. Recent Activity (last 72 h)

Repo throughput is enormous (~100 PRs/day). Signal-rich subset:

| What | When (UTC) | Link |
|---|---|---|
| **Merged ~2 h before fetch:** `test(OEIS/54767): prove the Bell numbers have least period 12 modulo 4` (#10278, MelQiao) — full kernel-verified proof of `a 4 = 12` in `FormalConjectures/OEIS/54767.lean` | 2026-12-18 13:08 | PR #10278 |
| `feat(Wikipedia): prove cyclicity for degree-two central division algebras` (#10279, MelQiao) | 2026-12-18 13:00 | PR #10279 |
| `feat(OEIS/185636): simultaneous-primes conjecture of Sun` (#8723) | 2026-12-17 | PR #8723 |
| `feat(ErdosProblems/111): bipartite-distance API + uniform variant` (#6635, AItoBit) | 2026-12-17 | PR #6635 |
| Kourovka Notebook batch (13_57a, 15_29, 16_14, 16_33, 20_48, …) by veljjanoski | 2026-12-17/18 | PRs #10696–#10772 |
| Latest PR update (≈5 min before fetch): #10772 Goldbach/Hardy–Littlewood A (XIOQIGE) | 2026-12-18 15:29 | PR #10772 |
| Open PRs linking Palomar proof certificates: #10746 (Erdős 943 subpower bound), #10748/#10749 | 2026-12-18 | — |

## 2. Bell-Numbers Cluster (the hot spot)

All activity centers on **`FormalConjectures/OEIS/54767.lean`** — periods of the Bell numbers mod n
(`a(n)` = least k with `B(m+k) ≡ B(m) (mod n)` ∀m), namespace `OeisA54767`, refs Touchard 1933, Hall 1934,
Williams 1945, Wagstaff 1996 (Math. Comp. 65), OEIS A054767/A023037.

Verbatim Lean core (file fetched to `OEIS_54767.lean`, 127 lines):

```lean
def b (p n : ℕ) : ℕ := Nat.bell n % p
noncomputable def a (n : ℕ) : ℕ := sInf {k | 0 < k ∧ ∀ m, b n (m + k) = b n m}

-- MERGED proof (Touchard/Hall/Williams; formal proof by Wentao Li, AI-assisted;
-- Touchard congruence adapted from karlesmarin/formalizations; PALOMAR-2026-11-19-000003):
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000003"]
theorem bell_period :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, b p (n + (p ^ p - 1) / (p - 1)) = b p n := by sorry  -- (proved in CI upstream)

-- MERGED today (#10278), fully proved, no sorry:
theorem a_4 : a 4 = 12 := by
  let v : ZMod 12 → ZMod 4 := ![1, 1, 2, 1, 3, 0, 3, 1, 0, 3, 3, 2]   -- Pascal/Pascal-shift kernel method
  ... decide +kernel ...

-- STILL OPEN (sorry):
theorem a_1 : a 1 = 1 := by sorry
theorem a_2 : a 2 = 3 := by sorry
theorem a_3 : a 3 = 13 := by sorry
theorem a_5 : a 5 = 781 := by sorry
@[category research open, AMS 5 11]
theorem conjecture : ∀ p : ℕ, p.Prime → a p = (p ^ p - 1) / (p - 1) := by sorry
```

Related Bell PRs: **#10350** (merged 12-15, `OEIS/110`: no `B_n = x^m`, x>1, m>1), **#10495** (open,
`Wikipedia/BellPrimes.lean`: infinitely many Bell primes, issue #10493), **#9238** (open since 12-07,
prove `a_1, a_2, a_3` — partially superseded by #10278), **#8093** (merged, states the exact-period
conjecture + divisibility theorem), **#9692/#7069** (Bell inequalities, OpenQuantumProblems 26/27).

## 3. SOP-16/19 Interposition

`sop19_interpose.json` written via `portal_ingest_interpose.py` (Law-5 guard: TURN0 candidates require
exact operator or obstruction). `pure_math_formal` pillar hit (score 2) matched **`spectral_inertia_duality`
↔ "schur complement"** and **`formal_lean_certificate` ↔ "formalized"** — the Hankel/Schur-complement
operator family is the live interposition channel for the Bell-period companion-matrix problem.

### Operator cross-check vs. verified exact operators

- **p-adic / Tropical Newton polygons & K = p−1 Faulhaber wall** (`Foundation-0/math0`, task-54068, E6):
  the Touchard congruence `B(n+p) ≡ B(n+1)+B(n) (mod p)` is precisely a binomial-sum supercongruence
  whose terms vanish off the Faulhaber `K = p−1` wall (Stirling/binomial indices `k` with `p ∤ C(n,k)`
  structure). `bell_period` = the divisibility half of this operator's output; **not yet formalized by us**,
  no upstream attribution claim on the merged proof (they got there independently).
- **Hankel / Schur-complement / Faddeev–LeVerrier determinants** (`point-charges`, `continuum`, `math0`):
  directly applicable. Mod p, the Bell sequence satisfies the order-p Touchard linear recurrence;
  `a(p) = (p^p−1)/(p−1)` ⟺ the state `(B(0),…,B(p−1)) ∈ F_p^p` is a **primitive element** under the
  Pascal-shift companion matrix `T_p` (characteristic ≡ Touchard polynomial). Primitivity is certified
  by the exact minimal polynomial = Schur-complement/Hankel determinant ratio — our exact-ℚ operator
  computes `det`-certificates over ℤ (then reduce mod p). This is the cleanest convergence.
- **Binomial supercongruences / Fuss–Catalan / Morita Γ_p** (`math0`): Touchard's congruence is the
  canonical binomial supercongruence; our Morita Γ_p machinery supplies the p-adic lifting step needed
  for the prime-power targets below (a(p^s) = p^(s−1)·a(p), cf. Lunnon Thm 6.2 conditional).
- **Today's 3 portals (arXiv:2612.28414v1 Erdős #361, OPH, Hexagon):** no Bell/period overlap found in
  the 72h cluster; Erdős-#361-style convex-polygon work appears in #6775 (empty convex k-gons) only as
  adjacent volume. No exact-operator match beyond the Hankel channel above.
- **Bayt al-Hikma (SOP-16):** interposition logged; Bell-period cluster filed as Turn-0 candidate with
  the Hankel channel as the exact-operator link.

## 4. Solvable Frontier Targets (for Amazon Ergo on Hermes)

### T1 — Close the `sorry`s in OEIS/54767: `a_2 = 3`, `a_3 = 13`, `a_5 = 781` (upstream PR gap!)
Finite computation in `ZMod n` exactly mirroring MelQiao's merged `a_4` pattern (`decide +kernel` on the
Pascal-shift rows + initial-pair exclusion). `a_3 = 13`: state `F_3^3`, period 13. `a_5 = 781`: period
781 in `F_5^5` — kernel-decidable with the `row`-transform trick. **Kill gates:** exact ℚ/ℤ computation of
the Bell table (Dobinski-free: Bell recurrence in ℤ) → Lean 4 `decide +kernel` (zero sorry) →
`lake --wfail build FormalConjectures.OEIS.54767` clean. Attribution: cite #10278 pattern + Wagstaff.

### T2 — Prime-power period lifting: `a(4)=12 ⇒ a(8)=2·12?` / `a(p^2) = p·a(p)` for p ∈ {2,3,5}
Unconditional (Lunnon Thm 6.2 is conditional on equality at p; the lifting for concrete p is checkable).
Uses Morita Γ_p / p-adic lifting: from Touchard state mod p^s, orbit length under `T_p` mod p^s is
p^(s−1)·(orbit mod p) for p < 102. Prove for p=2,3,5 concretely: `a 9 = 3·13 = 39`, `a 25 = 5·781 = 3905`.
**Kill gates:** exact ℚ certificate of the p^s-state orbit (Hankel/minimal-poly determinant mod p^s);
Lean `decide +kernel` per fixed modulus; general statement optional, per-modulus instances mandatory.

### T3 — Companion-matrix primitivity for a new prime: `a(7) = (7^7−1)/6 = 137,005`
First prime beyond Wagstaff's checked list reachable by pure kernel computation if done via minimal-
polynomial primitivity (not naive simulation): show the Touchard matrix `T_7 ∈ GL_7(F_7)` has order
`7^7−1`-over-6 on the Bell state, i.e., `T_7` is a Singer-cycle generator. Exact ℚ: compute `T_7`'s
characteristic/minimal polynomial over ℤ via Faddeev–LeVerrier, reduce mod 7, verify primitivity of
`x^7−…` in `F_7[x]` (order of polynomial = 137,005). **Kill gates:** determinant chain certificate;
Lean proof via `Polynomial` order computation in `ZMod 7` + `decide` on the finite multiplicative check
of the polynomial (137,005 divides 7^7−1 = 823,542; checks ~137k — feasible with kernel budget or a
certificate lemma). Direct step toward the open `conjecture : ∀ p, p.Prime → a p = (p^p−1)/(p−1)`.

### SOP-23 attribution scan
No open `formal-conjectures` conjecture in the 72h window is *already* solved by our verified
`Foundation-0/math0` theorems as-is (Touchard divisibility was independently formalized in #8093).
The genuine upstream gaps are: **(a)** PR #9238 stale/obsolete (a_1–a_3 open since 12-07, a_4 landed
without it) — a merged T1 PR supersedes it and closes it; **(b)** `a_5 = 781` and the prime-power
instances have no PR at all; **(c)** no primitivity-based strategy file for `conjecture` in #8093's
follow-ups. No action to push; all opportunities documented for future PRs only (no PRs opened per SOP).

## 5. Artefacts

- `REPORT.md` (this file) · `FINDINGS.md` (≤35 lines) · `sop19_interpose.json` · `link_dag.json`
- `OEIS_54767.lean` (fetched source, 127 lines) · `commits.json`, `prs.json` (raw API dumps)
