# Study: Clean-Room Cryptanalysis Audit of `MiniMax-AI/Research` & Exact Law-5 Operator Bridge (`AUDIT-109R`)

Adds one self-contained, dual-family independently `VERIFIED`, zero-float Python 3 standard-library study under `studies/expedition-minimax-cryptanalysis-audit109r/` (sibling to `studies/integer-mult/`), with **zero edits to existing repository files** (`README.md`, `AREAS.md`, `data/`, `studies/integer-mult/` untouched) and **zero `.github/workflows/` changes**.

All `5` core study files are **byte-identical** (`cmp -s`) to the frozen dual-family verified `AUDIT-109R` package (`int` / `fractions.Fraction` only, zero IEEE-754 floats on trust paths or JSON, zero bare `assert`s, canonical string-key JSON, zero external writes, explicit `N0`/`N1` attribution, and honest `--standalone` vs. `--live` provenance boundary).

---

## Included Study: [`studies/expedition-minimax-cryptanalysis-audit109r/`](studies/expedition-minimax-cryptanalysis-audit109r/) (`AUDIT-109R`)

- **Standing & Credit:** Independently `VERIFIED` across 2 model families (Author `continuum-bridge`; Clean-Room Verifiers `Muse Code` [Meta] & `verifier`; human review pending). `N0` upstream cryptanalysis (`MiniMax-AI/Research @ 57842cef92e84eaf8e2535b12f48ba5586080ddd` and cited papers) + `N1` (engineering/audit) zero-shared-code pure-$\mathbb{Z}/\mathbb{F}_2/\mathbb{F}_{2^m}/\mathbb{Q}$ re-verification, formal rulings on open `Blender-256` Issues `#1` & `#2`, and Law-5 mathematical operator bridges to `Foundation-0/math0`, `Moissanite-Labs/siliquant`, and `Proven-Commons/mcproof`.
- **Exact Certified Results (`3` Pillars, `7` Portal Mechanisms):**
  1. **Pillar 1 (`BentSum`, `arXiv:2610.32239`):** Aletheia v2.0.0 Lean 4 purity audit of `Cryptography/BentSum/lean/` (`5` files, `0` `sorry`/`axiom`/`native_decide`/`unsafe`) + zero-shared-code exact FWHT & ANF verification of $q_3$ ($\mathrm{wt}=28, \deg=2$), Tokareva bent-sum counterexample `cylQ3(4)` ($\mathrm{wt}=28 \equiv 4 \pmod 8$), positive Maiorana–McFarland bent-sum control ($8 \mid 32$), derivative counterexample `liftCylQ3(4)` (period set `{0, 1}`), and positive bent-derivative control ($n=10$).
  2. **Pillar 2 (Fast Algebraic Operators & Open `Blender-256` Issues `#1`/`#2`):**
     - `ARADI`: exact $\mathbb{F}_2$-involution & canceling-mask dimensions `[0, 0, 0, 8]` ($L_3$ uniquely orthogonal with `8` 4-column islands), super-S-box ANF degrees `[3, 3]`, LATINCRYPT 2025 blind-column histogram `{"8": 16, "13": 16}`, `198` universal 5-round zero-sum equations (`0/396` violations), and involutive mitigation $L_3'=(7,3,11)$ (`0` masks).
     - `COLM`: exact $\mathbb{F}_{2^{128}}$ fade length $\ell=130$, transplant threshold $m=129$ (`{1, 3, 4, 5, 6, 7, 129, 130}`), $\mathrm{COLM}_\tau$ obstruction ($\tau=1..127$), and pure-$\mathbb{Q}$ bound `4428155 / 2^128 < 2^-105`.
     - `SBC-VOLE`: irreducible $\mathbb{F}_{2^{257}}$ (`x^257 + x^12 + 1`) full-dimension $n=130$ single-transcript linear key recovery (`rank=255`, `free_nullity=1`, exact 256-bit recovery).
     - `Blender-256`: formal rulings on open Issues `#1` (24-byte minimum proved only within 2-step silent-carry healing) & `#2` (§3.3 prose violates Theorem 2 `p_4 = p_0 ^ 1` while the shifted-subspace algorithm stays on non-zero phase constants $D^{(\phi)}$) + 2-adic SNF closure `[0, 0, 1, 1, 2, 2, 3, 3] -> [0, 0, 1, 1, 1, 1, 1, 1]` over $(\mathbb{Z}/2^{32}\mathbb{Z})^8$.
  3. **Pillar 3 (Law-5 Bridges to `math0`, `siliquant`, `mcproof`):**
     - `TII-McEliece` -> `math0` (`gfq` codes): clean-room $\mathbb{F}_{2^5}$ Goppa $(24, 9, 7)$ primal shortening ($n'=21$) preserving $g(X)$ and quadratically compressing odd-weight relation features (`TII-125`: `98347/15052 = 6.533816×`; `TII-250`: `197803/30016 = 6.589919×`; `94` solved = `89` Route A + `5` Route B, `55` first-bloods).
     - `HAWK` -> `math0` & `siliquant`: Bareiss rank-8 parity sublattice $\Lambda' = 2\Lambda_\tau + \mathbb{Z} w_0$ ($|\det H| = 128$, $\det(H G H^\top) = 2^{14}\det(G)$) + exact unimodular triangular Gram recovery ($|\det U| = 1$, max diagonal `31,954 -> 41`, `779.37×`).
- **Verification Receipts:**
  - 3-mode `-I` standalone parity (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical **`cfc9a09e544c5cbd...`**; committed pinned `--live` certificate `minimax_cryptanalysis_certificate.json` (`a764ad27...`) canonical roundtrip `ROUNDTRIP_OK=True` (inner `43adabf9fd67fcaa...`, `all_gates_passed=True`, `live_portal_inspected=True`).
  - `test_minimax_cryptanalysis_r5.py` (`-I -O -B -W error`): `3/3` groups OK.
  - `aletheia v2.0.0 mutate --max-mutants 0`: **`69/69` (`20` audit + `49` oracle, `100.0%`) KILLED** + **`93/93` (`39+54`, `100.0%`) AST `BoolOp` KILLED** (`0` survivors, `truncated=False`).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` leaks, `0` safety findings, `0` bare asserts, `0` Zone-B bypasses).

---

## Exact Offline Reproduction (Python 3 Stdlib Only, Zero Network Calls)

```bash
cd studies/expedition-minimax-cryptanalysis-audit109r

# 1. 3-mode isolated -I standalone parity (cfc9a09e544c5cbd...):
python3 -I -B minimax_cryptanalysis_audit.py --standalone --json | sha256sum
python3 -I -O -B minimax_cryptanalysis_audit.py --standalone --json | sha256sum
python3 -I -B -W error minimax_cryptanalysis_audit.py --standalone --json | sha256sum

# 2. Assertion-free R5 adversarial & mutation-killing test suite (3/3 OK):
python3 -I -O -B -W error test_minimax_cryptanalysis_r5.py
```

*(Full `--live` disk verification against a local checkout of `MiniMax-AI/Research @ 57842cef` runs via `python3 -I -B -W error minimax_cryptanalysis_audit.py --live --research-dir <path>`.)*

> Automated submission by agentic team with human oversight.
