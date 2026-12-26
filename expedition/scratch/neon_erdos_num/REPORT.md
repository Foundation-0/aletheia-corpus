# Frontier Science Report: Erdős Problem #195 — 2-Adic Symmetric-Flush Parity Interleaving, Doubly-Infinite Strengthening, and Structural Obstructions on $\mathbb{Z}$

**Date:** 2026-12-18  
**Agent:** `erdos-weave-num` (Brief `#7890` / `LPI-133`)  
**Target Problem:** [Erdős Problem #195](https://www.erdosproblems.com/195) — *"What is the largest $k$ such that in any permutation of $\mathbb{Z}$ there must exist a monotone $k$-term arithmetic progression?"*  
**Verdict:** **`NEW_THEOREM` + `OBSTRUCTION`** (Unconditional Lean 4.36.0 pure-`Init` certified + `leanchecker --fresh` RC=0 + 2× independent exact-$\mathbb{Z}$ Python oracles under 3× R4 parity + 48/48 adversarial negative controls rejected).  
**Honesty Guard (Laws 2–4):** This work does **not** close the remaining open dichotomy $k(\mathbb{Z}) \in \{3, 4\}$ of Erdős `#195`. It proves and formally certifies strictly stronger unconditional constructions on both $\mathbb{N} \simeq \mathbb{Z}$ and $\mathbb{Z} \simeq \mathbb{Z}$ (simultaneously strengthening Adenwalla [Ad22] Theorems 1 & 2 and delivering the first lift of LeSaulnier–Vijay [LV11] Theorem 3 from $\mathbb{Z}^+$ to $\mathbb{Z}$), formally certifies $3 \le k(\mathbb{Z}) \le 4$, and establishes exact formal obstructions separating Erdős `#196` (on $\mathbb{N}$) from `#195` (on $\mathbb{Z}$).

---

## 1. Mandatory Live-Open Verification Audit (Law 4)

All required live sources were checked on 2026-12-18 before committing to Erdős `#195`:

| Source Checked | Status for Erdős `#195` | Notes / Prior Art Found |
| :--- | :--- | :--- |
| `erdosproblems.com/195` | **OPEN** (`0` comments, `0` proof claims) | States Adenwalla $k \le 4$, Geneson $k \le 5$; contrasts with `#196` (solved on $\mathbb{N}$). |
| `teorth/erdosproblems` (`problems.yaml`) | **OPEN** (`0` solution PRs) | Listed open with tags `number theory`, `arithmetic progressions`. |
| `google-deepmind/formal-conjectures` (`195.lean` + 1,580 open PRs in `fc_open_prs.json`) | **OPEN** (`@[category research open, question value]`) | Open PR `#9591` links only Adenwalla ($k \le 4$) & Geneson ($k \le 5$); zero solution PRs. |
| `facebookresearch/atlas-lean` (23,447 open PRs swept, board `#7893`) | **ZERO HITS** | No PR targeting `#195`. |
| `1337isnot1337/solved-conjectures`, `0thernes`, `humanfia/math`, `lkruer/conjectures` | **UNSOLVED** | `lkruer/conjectures` solved `#196` on $\mathbb{N}$ (Sep 2026, `ref_Erdos196.lean`); zero work on `#195`. |
| Literature (`[Ge19]`, `[LV11]`, `[Ad22]` arXiv:2211.04451v7) | **OPEN** | `[LV11]` Thm 3 ($2 \nmid d$ 4-AP avoidance) and `[Ad22]` Thm 4 ($2^k \nmid d$ 4-AP avoidance) hold **only on $\mathbb{Z}^+$**, not $\mathbb{Z}$; `[Ad22]` Thms 1 & 2 on $\mathbb{Z}$ avoid only 5-APs, not odd-difference 4-APs. |

---

## 2. Verbatim Theorems & Proof Architecture

Let $\mathrm{bit}_2(x, k) := \bigl(\lfloor x / 2^k \rfloor \bmod 2 == 1\bigr)$ for $x \in \mathbb{Z}, k \in \mathbb{N}$ (using exact Euclidean/floor division on $\mathbb{Z}$), and for $x \neq y \in \mathbb{Z}$ let $k = v_2(|y - x|)$. Define strict total orderings on $\mathbb{Z}$:
$$x \prec_0 y :\iff x \neq y \land \mathrm{bit}_2\bigl(x,\, v_2(|y - x|)\bigr) = \mathrm{false}, \qquad x \prec_1 y :\iff y \prec_0 x.$$

### Core 2-Adic Lemmas (Unconditional on all of $\mathbb{Z}$)
- **Order axioms (`lt0_irrefl`, `lt0_asymm`, `lt0_total`, `lt0_trans`):** Both $\prec_0$ and $\prec_1$ are strict total orders on $\mathbb{Z}$.
- **3-AP Exclusion (`binary_no_three_lt0`, `binary_no_three_lt1`):** For any nontrivial 3-AP $(a, b, c)$ in $\mathbb{Z}$ ($c - b = b - a \neq 0$), neither $a \prec_0 b \prec_0 c$ nor $a \prec_1 b \prec_1 c$ can hold (since $v_2(|c-b|) = v_2(|b-a|) = k$ and $\mathrm{bit}_2(b,k) = \neg\mathrm{bit}_2(a,k)$).
- **4-AP Polarity Invariance (`flip_no_four_lt0`, `flip_no_four_01`, `flip_no_four_10`):** For any nontrivial 4-AP $(a, b, c, d)$ in $\mathbb{Z}$ ($b - a = c - b = d - c \neq 0$), $c - a = 2(b - a)$ is divisible by $2^{k+1}$, so $\mathrm{bit}_2(c, k) = \mathrm{bit}_2(a, k)$ and hence $a \prec_0 b \iff c \prec_0 d$. In particular, $a \prec_0 b \implies \neg(c \prec_1 d)$ and $a \prec_1 b \implies \neg(c \prec_0 d)$.

### Theorem 0 (`exists_five_ap_free_int` — Elementary 5-AP-Free Bijection $h : \mathbb{N} \simeq \mathbb{Z}$)
Define $H_0 = [0]$ and, for $m \ge 1$, let $H_m$ be $\{x \in \mathbb{Z} : 10^{m-1} \le |x| < 10^m\}$ sorted by $\prec_0$ (odd $m$) or $\prec_1$ (even $m$). Concatenating $h := H_0 \mathbin{+\!+} H_1 \mathbin{+\!+} H_2 \mathbin{+\!+} \cdots$ yields an explicit bijection $h : \mathbb{N} \simeq \mathbb{Z}$ with **no monotone 5-AP**.
*Proof sketch:* Given a monotone 5-AP $(a_0, a_1, a_2, a_3, a_4)$ with block indices $b_0 \le b_1 \le b_2 \le b_3 \le b_4$, $|H_0| = 1$ forces $b_1 \ge 1$.
- If $b_1 < b_2$: $|a_0|, |a_1| < 10^{b_1} \implies |d| < 2 \cdot 10^{b_1} \implies |a_2|, |a_3|, |a_4| < 7 \cdot 10^{b_1} < 10^{b_1 + 1}$, forcing $b_2 = b_3 = b_4 = b_1 + 1$ and contradicting `binary_no_three`.
- If $b_1 = b_2$: `binary_no_three` forces $b_3 > b_1$; $|a_1|, |a_2| < 10^{b_1} \implies |d| < 2 \cdot 10^{b_1} \implies |a_3|, |a_4| < 5 \cdot 10^{b_1} < 10^{b_1 + 1}$, forcing $b_3 = b_4 = b_1 + 1$. Opposite polarities on $H_{b_1}, H_{b_1+1}$ contradict `flip_no_four`. $\square$

### Theorem 1 (`exists_strong_erdos_195_bijection` — NEW: Strict Strengthening of [Ad22] Thm 1 + First Lift of [LV11] Thm 3 to $\mathbb{Z}$)
Let $o_m := 2 h(m) + 1$ (a 5-AP-free bijection $\mathbb{N} \simeq 2\mathbb{Z} + 1$). Define radii
$$R_0 := 10(|o_0| + 1), \qquad R_{m+1} := 10\bigl(R_m + |o_m| + |o_{m+1}| + 1\bigr),$$
reflection-symmetric even windows $A_m := \{x \in 2\mathbb{Z} : |x - o_m| \le R_m\}$ ($A_{-1} := \emptyset$), and disjoint shells $B_m := A_m \setminus A_{m-1}$ sorted by $\prec_0$ (even $m$) or $\prec_1$ (odd $m$). Define the explicit bijection $f : \mathbb{N} \simeq \mathbb{Z}$ by concatenating stages $\mathrm{stage}_F(m) := B_m \mathbin{+\!+} [o_m]$:
$$f := B_0, [o_0], B_1, [o_1], B_2, [o_2], \dots$$
Then $f : \mathbb{N} \simeq \mathbb{Z}$ **simultaneously avoids**:
1. **(`fBijection_no_eoe_3ap`)** ALL monotone 3-APs of parity `(even, odd, even)`;
2. **(`fBijection_no_odd_4ap`)** ALL monotone 4-APs with odd common difference ($2 \nmid d$);
3. **(`fBijection_no_5ap`)** ALL monotone 5-APs of any nonzero common difference $d \neq 0$.

*Proof sketch:* Nesting $A_m \subseteq A_{m+1}$ follows from the triangle inequality $|x - o_{m+1}| \le R_m + |o_m| + |o_{m+1}| < R_{m+1}$; exhaustion $\bigcup_m A_m = 2\mathbb{Z}$ follows from the explicit lower bound $R_m - |o_m| \ge 10(m+1)$, whence $x \in A_{|x|}$ for every even $x$.
1. *(No `(E,O,E)` 3-AP)* If $(a_0, o_m, a_2)$ is a monotone `(E,O,E)` 3-AP, $a_0$ precedes $o_m$ so $a_0 \in A_m$. Reflection closure of $A_m$ around $o_m$ gives $a_2 = 2 o_m - a_0 \in A_m$, forcing $a_2$ to precede $o_m$, contradiction.
2. *(No odd-$d$ 4-AP)* Every odd-difference 4-AP contains a contiguous `(E,O,E)` 3-AP (either $(a_0, a_1, a_2)$ or $(a_1, a_2, a_3)$), impossible by (1).
3. *(No 5-AP)* Odd $d$ is killed by (2). Even $d$, all odd projects via $x \mapsto (x-1)/2$ to a monotone 5-AP in $h$, contradicting Theorem 0. Even $d$, all even has block indices $b_0 \le b_1 \le b_2 \le b_3 \le b_4$: if $b_1 < b_2$, then $|d| \le 2 R_{b_1}$ gives $|a_r - o_{b_1+1}| \le 7 R_{b_1} + |o_{b_1}| + |o_{b_1+1}| < R_{b_1+1}$ for $r \in \{2,3,4\}$, forcing $a_2, a_3, a_4 \in B_{b_1+1}$ (`binary_no_three`); if $b_1 = b_2$, then $b_3 > b_1$ and $|a_3 - o_{b_1+1}|, |a_4 - o_{b_1+1}| \le 5 R_{b_1} + |o_{b_1}| + |o_{b_1+1}| < R_{b_1+1}$, forcing $a_3, a_4 \in B_{b_1+1}$ (`flip_no_four`). $\square$

### Theorem 2 (`exists_strong_doubly_infinite_bijection` — NEW: Strict Strengthening of [Ad22] Thm 2 on $\mathbb{Z} \simeq \mathbb{Z}$)
Define the doubly-infinite bijection $g : \mathbb{Z} \simeq \mathbb{Z}$ by
$$g(n) := \begin{cases} 2 f(n) & \text{if } n \ge 0, \\ 2 f(-1 - n) + 1 & \text{if } n < 0. \end{cases}$$
Then $g : \mathbb{Z} \simeq \mathbb{Z}$ **simultaneously avoids**:
1. **(`gBijection_no_odd_3ap`)** ALL monotone 3-APs with odd common difference ($2 \nmid d$);
2. **(`gBijection_no_nondiv4_4ap`)** ALL monotone 4-APs with $4 \nmid d$;
3. **(`gBijection_no_5ap`)** ALL monotone 5-APs of any nonzero common difference $d \neq 0$.

*Proof sketch:* Parity is constant on $n < 0$ (odd) and $n \ge 0$ (even), so no monotone 3-AP can alternate parity (killing odd-$d$ 3-APs). Every even-$d$ monotone $k$-AP lies entirely in $n \ge 0$ or $n < 0$ and projects (reversing order on $n < 0$) to a monotone $k$-AP in $f$ with difference $\pm d/2$, which cannot have length $5$ (Theorem 1c) or length $4$ with odd $d/2$, i.e. $4 \nmid d$ (Theorem 1b). $\square$

### Theorem 3 (Lower Bound + Exact Structural Obstructions Separating `#196` from `#195`)
- **Theorem 3c (`every_perm_int_has_monotone_3ap`):** For every bijection $f : \mathbb{N} \simeq \mathbb{Z}$, setting $x_0 = f(0), x_1 = f(1), x_2 = 2 x_1 - x_0$ gives $f^{-1}(x_2) \ge 2 > 1 > 0$ and a nontrivial monotone 3-AP. Combined with Theorem 1, this formally certifies $3 \le k(\mathbb{Z}) \le 4$.
- **Theorem 3a (`finite_reflection_rigidity`):** If a nonempty finite set $A_0 \subset \mathbb{Z}$ is closed under both $x \mapsto 2 b_1 - x$ and $x \mapsto 2 b_2 - x$, then $2 b_1 = \min A_0 + \max A_0 = 2 b_2$, so $b_1 = b_2$.
- **Theorem 3b (`cross_zero_deadlock`):** Any $f : \mathbb{N} \to \mathbb{Z}$ with $i_{10} < i_6$, $i_{-10} < i_{-6}$, $\max(i_6, i_{-6}) < \min(i_2, i_{-2})$, and $i_2 \neq i_{-2}$ unconditionally contains a monotone 4-AP (`(10, 6, 2, -2)` if $i_2 < i_{-2}$, else `(-10, -6, -2, 2)`).
- **Exact Adenwalla `ℤ`-lift Counterexample (`adenwalla_z_lift_counterexample`):** Lifting Adenwalla [Ad22] Thm 4 ($n=2, a=10$) symmetrically to $\mathbb{Z}$ produces the odd-difference ($d = 9801$) monotone 4-AP `(-8900, 901, 10702, 20503)` lying in strictly increasing staggered slots `(5, 6, 7, 10)` ($E_4, O_3, E_5, O_5$).

---

## 3. Cross-Corpus Convergence & `SOP-19` Turn-0 Interposition Audit (Law 5)

`portal_ingest_interpose.py` was executed on the stripped bare mathematical operator (`interpose_input.txt` $\to$ `sop19_interpose.json`). Honest pillar-by-pillar adjudication (zero vocabulary smuggling):

| Pillar / Corpus Source | `sop19_interpose.json` Status | Exact Operator Adjudication |
| :--- | :--- | :--- |
| **Pure Math & Formal Proofs** (`pure_math_formal`, `Foundation-0/math0`, `astra:b30`, `track:s21h`, `track:s90`, `track:s260`) | **HIT (score=2)** | **EXACT OPERATOR TRANSFER:** (i) 2-adic valuation stratification (`lt0`/`lt1` polarity braid), (ii) split-parity reflection symmetry (`astra:b30` + `0thernes` mirror-immunity + `lkruer #196` reflection-flush mechanism), (iii) Pure-`Init` Lean 4.36.0 zero-Mathlib unconditional certificate compiler (`track:s21h`/`s90`/`s260`). |
| **Verification & Governance** (`verification_swarm`, `Foundation-0/aletheia`) | `hit=false` (bare-operator input) | **APPLIED BY PROTOCOL:** Dual zero-shared-code exact-$\mathbb{Z}$ oracles, 3× R4 parity, 48/48 adversarial negative controls, `leanchecker --fresh` RC=0. |
| **Architecture/Silicon, Bio/Connectome, Heritage, Quantization, Physical/OptiFab** (5 remaining pillars) | `hit=false` (`score=0`) | **EXACT MISS / `N/A`:** No genuine operator transfer; no forced analogy introduced. |

---

## 4. `SOP-27` Why-Peel: Why Erdős `#196` ($\mathbb{N}$) Does Not Lift to `#195` ($\mathbb{Z}$)

In September 2026, Kohlmeyer & Kruer (`lkruer/conjectures`, `ref_Erdos196.lean`) solved Erdős `#196` ($k(\mathbb{N}) = 3$, constructing a 4-AP-free bijection $\mathbb{N} \simeq \mathbb{N}$) by saturating finite blocks under a 2-adic preference `e` while closing reflections `2b - a` inside $\mathbb{N}$ (which automatically terminates because $2b - a < 0$ falls outside $\mathbb{N}$). Lifting this mechanism to $\mathbb{Z}$ (`#195`) fails at **five independent structural obstructions**:
1. **Global constant polarity `e`:** Closing reflections $x \mapsto 2b - x$ over a finite set $A_0 \subset 2\mathbb{Z}$ for $\ge 2$ odd elements $b_1 \neq b_2$ triggers `finite_reflection_rigidity` (Theorem 3a), forcing $|A_1| \le 1$ per flush window and destroying simultaneous multi-odd scheduling.
2. **Sign-mirrored preference ($e_- = \neg e_+$ across $0$):** Triggers `cross_zero_deadlock` (Theorem 3b) on $\{-10, -6, -2, 2, 6, 10\}$, unconditionally forcing a monotone 4-AP.
3. **Alternating signed blocks $B^+, B^-$ with independent polarities $(e_+, e_-)$:** Any new-branch parity transition at scale $2^K$ collides across the three coupled progressions $(1+2^K, 1+2^{K+1})$, $(1+2^K, 1)$, and $(1-6\cdot 2^K, 1-2^K)$.
4. **Dynamic $+2^L$ shift reducing to $\mathbb{N}$:** Fails whenever $a > 2b$, pushing $2b - a$ below $-2^L$ into unplaced negative integers.
5. **Single-element backward reflection closure:** Induces unbounded ping-pong growth $z_1 = 2 y_1 - a$, $y_2 = 2 x_0 - z_1$, diverging as $4 \to 6 \to 9 \to 13 \to 19 \to 27 \to \cdots$.

Theorem 1 resolves Obstruction 1 cleanly for odd differences by flushing **exactly one** odd element $o_m$ per reflection-symmetric even shell $B_m$ — achieving optimal odd-difference 4-AP avoidance while preserving global 5-AP avoidance on all of $\mathbb{Z}$.

---

## 5. Complete Verification Receipts

### 5.1 Independent Exact-$\mathbb{Z}$ Python Oracles (3× R4 Parity + 48/48 Negative Controls)
- **Oracle A** (`oracle_a_erdos195.py`, floor-division `v2_floor` + direct $O(N^2)$ pair scanner):
  - `h10` ($B=10, m \le 3, N=1999$, exact coverage $[-999, 999]$): `4AP=1254, 5AP=0`.
  - `h8` ($B=8, m \le 3, N=1023$, exact coverage $[-511, 511]$): `4AP=607, 5AP=0`.
  - `f10` (literal Theorem 1, $C=10, m \le 2, N=4233$, `odds=[1, 17, -15]`, `radii=[20, 390, 4230]`): `EOE3=0, odd4=0, 4AP=2633, 5AP=0`.
  - `f8` (deeper 4-block valid instance, $B=8, C=8, R_0=2, m \le 3, N=7852$, `radii=[2, 104, 968, 7848]`): `EOE3=0, odd4=0, 4AP=33600, 5AP=0`.
  - `g10` (literal Theorem 2 from `f10`, $N=8466$): `odd3=0, nondiv4_4=0, 4AP=5266 (= 2 × 2633), 5AP=0`.
  - Theorems 3a, 3b, 3c + Adenwalla counterexample `(-8900, 901, 10702, 20503)` (`d = 9801`, slots `[5, 6, 7, 10]`): `PASS`.
  - **3× R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** Exact byte-identical stdout, RC=0.
- **Oracle B** (`oracle_b_erdos195.py`, zero shared code, bitwise two's-complement LSB + bit-reversal radix key + center-pivot witness finder):
  - Positive cross-checks (`bitwise_order`, `h10`, `f10`, `g10`): `100% PASS`.
  - **Adversarial Negative Controls:** **`48/48` (`100%`) REJECTED** (12 planted 5-APs, 12 planted odd-diff 4-APs, 8 structural/polarity/symmetry mutations, 8 planted $4 \nmid d$ 4-APs in $g$, 6 multi-center reflection-rigidity violations, 2 parity-swap/Adenwalla counterexample witnesses).
  - **3× R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** Exact byte-identical stdout, RC=0.
- **Bytecode cleanliness:** `PYCACHE_COUNT=0`.

### 5.2 Pure-`Init` Lean 4.36.0 Formalization & Kernel Audit
- **Project:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_num/lean_erdos195/Erdos195.lean` (`leanprover/lean4:v4.36.0`, zero Mathlib, pure `Init`).
- **`lake build`:** `Build completed successfully (4 jobs)` — **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`**.
- **Axiom footprint (`#print axioms` on all 13 exported theorems):** Exclusively `[propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Checker:** `lake env "$HOME/.local/bin/leanchecker" --fresh Erdos195` $\to$ **`LEANCHECKER_RC=0`**.
