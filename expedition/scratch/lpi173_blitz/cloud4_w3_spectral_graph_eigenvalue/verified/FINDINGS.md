# FINDINGS — Exact Binary Gram Spectrum & Sharp Singleton Obstruction ($O - E \le S$)

- **Verdict:** `VERIFIED_PASS` | **`LPI174_ESCALATE: YES`**
- **Main Result:** For two binary rows partitioned into an even number $k$ of column blocks with shifted weights $a_i + x, b_i + y$ ($0 \le x \le t$, $0 \le y \le u$, $t, u \ge 1$), Hamming distance $d$ (Gram off-diagonal $N - 2d$) is realisable iff $d \in ([\ell, h] \cap (L(0) + 2\mathbb{Z})) \setminus (E, O)$ with $O - E \le S = \#\{i : n_i = 1\}$, missing at most $\max(0, \lfloor S/2 \rfloor - 1)$ distances; `family r s e` attains $2\mathbb{Z} \cap ([2r, 4r + 2e] \cup [4r + 2s + 2e, 6r + 2s + 2e])$ for every $S = 2s + e$ and arbitrary $r \ge 0$.
- **SOP-27 Peel (`verified/SOP27_PEEL.md`):** Fixed $(x, y)$ decouples $L(x - y)$ from $H(x + y)$; even $k$ locks parity; diagonal step $(x, y) \mapsto (x - 1, y - 1)$ drives mod-$2$ descent `H(s) < d ↔ H(s - 2) < d`, which with $L(0) \le H(1)$ confines all gaps to $(E, O)$. Every $n_i \ge 2$ block has defect $\le 0$, whereas each singleton ($n_i = 1$) contributes $+2$ and forces $t = u = 1$. Remaining walls: odd $k$ (0 gaps across 870 checked instances), non-uniform shift caps, and $r \ge 3$ binary Gram polytopes.
- **Lean 4.36.0 Receipts (`BinaryGramSingletonObstruction.lean`):** Pure `Init`; `lean -DwarningAsError=true` PASS (`6.96s`), `leanchecker -v` PASS (`2.55s`), `leanchecker --fresh` PASS (`55.99s`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; all 6 public theorems (`bounds`, `par`, `bridge`, `descend`, `classify`, `sharp`) strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **Python `3x R4` Receipts (`verify_binary_gram_singleton.py`):** AST `0` `Assert`, `0` floats/`Div`; `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `PASS 64951 multisets 1188 negative controls` (64,951 multisets, 234 sharp-family cases, 1,188 negative controls).
- **Local PR Stage (NOT Pushed):** `/tmp/pr_math0_binary_gram_singleton`, branch `feat/binary-gram-singleton-obstruction`, dir `studies/binary-gram-singleton-obstruction/`, commit `8f20c48ccf706a210a5b49f906d390f3991c89d1`, Author/Committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `0` leak hits, `0` `.olean` tracked, `build_site.check_records` `[]` errors.
- **SHA-256 Hashes:**
  - `BinaryGramSingletonObstruction.lean`: `51707f673e25536c07e13abc77a30de0cd10ff6644a55bf9cb7299954e508a4b`
  - `verify_binary_gram_singleton.py`: `ca0a79015f8c5754f477fa604c1dc4346629f5f5b39319d37b0e062eb4431a17`
  - `SOP27_PEEL.md`: `a9671d7adfde7d608a7f97be0a67621ba0932d53b1f627fbd49c251676d37b38`
  - `PR_BODY.md`: `94779106b13921581088c16e2bb894958e649b6592afcb00eb0c0c2297da551b`
  - `HEADLINER_ENTRY.json`: `473ffac2b9664090eaff8882da6510c60b280493691154e216c04502e910e43b`
  - `README.md`: `c87430b65e00696b2d0b725de0f831ae86b5f44b0ab0b33e0fd80d1496d6ab7a`
