# HELIUM Cross-Family Audit — Round 9 (`LPI-491`)

Independent Lean `4.37.1` + `leanchecker --fresh` (via `host_resource_guard.py --pool lean`, isolated `/tmp/lean_r9_*` dirs) + R4 3-mode Python verification across Swarms H, L, E, O, J, G, I, K, and M.

---

## 1. Pure-`Init` Lean `4.37.1` + `leanchecker --fresh` Table (6 Files)

| Swarm | Module | SHA-12 | Lines | Thms | `sorry`/`admit`/`axiom`/`native_decide` | `lean` rc | `leanchecker --fresh` rc | Verdict |
|---|---|---|---:|---:|---|---:|---:|---|
| **L** | `WittCarryObstruction.lean` | `cd246ffdf6b8` | 698 | **111** | `0 / 0 / 0 / 0` | **`0`** (`0/0` B) | **`0`** (`0/0` B) | **`READY_TO_SHIP`** |
| **E** | `SignedComplexTorsionUniversality.lean` | `99bed1c2732a` | 577 | **50** | `0 / 0 / 0 / 0` | **`0`** (`1380/0` B) | **`0`** (`0/0` B) | **`READY_TO_SHIP`** |
| **H** | `SignedTreeInertia.lean` | `703136b9bad7` | 1,198 | 100 | `0 / 0 / 0 / 0` | **`1`** | — | **`NEEDS_FIX`** |
| **L** | `MechACoercivityTreeStack.lean` | `309d3cb43403` | 569 | 60 | `0 / 0 / 0 / 0` | **`1`** | — | **`NEEDS_FIX`** |
| **E** | `ForcedGCLMSQGHopf.lean` | `30603b461d79` | 868 | 79 | `0 / 0 / 0 / 0` | **`1`** | — | **`NEEDS_FIX`** |
| **O** | `OzakiSymmetricTrichotomy.lean` | `5fa88a9c3dbd` | 222 | 36 | `0 / 0 / 0 / 0` | **`1`** | — | **`NEEDS_FIX` (1-line!)** |

### Exact Compiler Errors on the 4 `NEEDS_FIX` Files
1. **`SignedTreeInertia.lean` (`703136b9bad7`, Swarm H):**
   - `L885:8`: `` `simp` made no progress ``
   - `L890:8`: type mismatch on `hyperbolic_split b c (x.headD 0) (x.tail.headD 0) hb`
   - `L909:6,65`: `h : p < 0` mismatch + unsolved `case one.inr`
   - `L927:6`, `L928:6`: unsolved `case grow.inl`, `case grow.inr`
   - `L970:16`: unsolved `case cons.cons`
   - `L1009:10`: unsolved `case nil.nil`
2. **`MechACoercivityTreeStack.lean` (`309d3cb43403`, Swarm L):**
   - `L80:4`: unsolved `⊢ (sumTo n fun j => if n = j then f j else 0) + f n = f n` (unused `hz` warning at `L85:12`).
   - `L482, 485, 493, 496, 504, 507, 510, 513`: `error: No goals to be solved` (redundant tactics!).
3. **`ForcedGCLMSQGHopf.lean` (`30603b461d79`, Swarm E):**
   - `L309:6`: `rewrite` failed — pattern `3 ^ 2` not found in `2 * ↑3 / (↑3 ^ 2 + 1) = 3 / 5`.
   - `L339:12`: `rewrite` failed — pattern `1 / 3` not found in `mkRat 3 1 * (1 / mkRat 3 1) = 1`.
   - `L347:6`: `rewrite` failed — pattern `1 / 3` not found.
4. **`OzakiSymmetricTrichotomy.lean` (`5fa88a9c3dbd`, Swarm O) — 1-LINE FIX:**
   - `L189:40`: `rewrite` failed — pattern `-(?a * ?b)` not found in `⊢ -↑(d * t) = ↑d * -↑t`.

---

## 2. Standalone R4 3-Mode Python Verification (10 Scripts)

| Swarm | Script | Size (B) | SHA-12 | Bare `assert` | `I-B` / `I-O-B` / `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---|---|---|
| **H** | `verify_signed_tree_inertia.py` | 14,345 | `16f52f0c7bb4` | 0 | `0 / 0 / 0` (err=0) | `e1ec407b048e57de` | **PASS** (`checks=175`) |
| **L** | `verify_witt_carry.py` | 7,401 | `8c4b1854cc77` | 0 | `0 / 0 / 0` (err=0) | `f5b4ae5eb85bac32` | **PASS** |
| **E** | `verify_signed_torsion.py` | 22,994 | `e65f6e89cdbd` | 0 | `0 / 0 / 0` (err=0) | `64feeb3e3528a247` | **PASS** |
| **E** | `verify_gclm_sqg_hopf.py` | 30,818 | `f47a58cffb6d` | 0 | `0 / 0 / 0` (err=0) | `fea8e64d6c565f59` | **PASS** |
| **J** | `mhd_glide_dynamo_probe.py` | 34,910 | `6d6a9a3117c1` | 0 | `0 / 0 / 0` (err=0) | `8a8b2c56655dea43` | **PASS (FIXED!)** |
| **G** | `verify_foundry_theorems.py` | 26,383 | `b60891604217` | 0 | `0 / 0 / 0` (err=0) | `554b90c376d7d9d5` | **PASS** |
| **I** | `guillotine_tangential.py` | 74,680 | `192c16213cde` | 0 | `TIMEOUT` (45s/mode) | — | **TIMEOUT (not run >45s)** |
| **I** | `finite_nor_comp_actors.py` | 41,771 | `3b6afae079b8` | 0 | `0 / 0 / 0` (err=0) | `8885812a9417be3e` | **PASS** (`failures=0`) |
| **K** | `verify_snf_foundry.py` | 9,830 | `0d8db4ca6bc3` | 0 | `0 / 0 / 0` (err=0) | `ba0431aac7b843a8` | **PASS** (`R4_VERIFIER_OK`) |
| **M** | `emad_diffusion_bridge_kernel.py` | 46,353 | `04d8dfa8bae9` | 0 | `0 / 0 / 0` (err=0) | `6a6f7b11ba3ec290` | **PASS** (`41/11/9/9`) |
