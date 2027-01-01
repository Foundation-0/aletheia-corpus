# HELIUM Cross-Family Audit — Round 5 (`LPI-491`)

R4 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST bare-`assert` / fake scans, and adversarial torture tests across Swarms D, F, B, and J.

---

## 1. R4 3-Mode Summary Table (9 Scripts)

| Swarm | Script | Size (B) | File SHA-12 | Bare `assert` | `I-B` | `I-O-B` | `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---:|---:|---:|---|---|
| **D** | `stage13_aligned_rns.py` | 33,593 | `92dc47c42e8c` | 0 | `0` | `0` | `0` | `aaecdb7f9bf099e6` | **PASS (100% deterministic!)** |
| **D** | `verify_rns_cert_prototype.py` | 31,394 | `5292e3479cb0` | 0 | `0` | `0` | `0` | `2198ead9823fa356` | **PASS** |
| **F** | `quat_rns_gemm_engine.py` | 33,573 | `c0e0dd94c040` | 0 | `0` | `0` | `0` | `0abb9b958ccaf485` | **PASS (5/5 torture PASS!)** |
| **F** | `verify_quat_rns_tc.py` | 20,867 | `96ad5977d4a3` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL (`-I` import + `numpy`)** |
| **F** | `verify_port_compression_u1.py` | 20,052 | `55f91732d1ff` | 0 | `0` | `0` | `0` | `d579be814aceb092` | **PASS** |
| **B** | `verify_foundry_theorems.py` | 32,701 | `3960cf5ec497` | 0 | `0` | `0` | `0` | `8a3b105643f848c3` | **PASS** |
| **B** | `guillotine_independent.py` | 33,109 | `2f7a3e3c0b7f` | 0 | `0` | `0` | `0` | `6a7e35a4a477ed2a` | **PASS** |
| **J** | `exterior_census_mech_a.py` | 23,499 | `15cd21d1cc9b` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL (`on_circle != 0` at L391)** |
| **J** | `mech_a_multizone_prototype.py` | 11,956 | `27328f9fd42c` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL (`-I` import at L14)** |

*Scan:* 0 `TODO`, 0 `FIXME`, 0 `mock`, 0 `dummy`, 0 `except Exception` across all 9 scripts.

---

## 2. Highlights & Live Bugs

### Swarm D (`grok-cuda-rns-julia`) — **100% GREEN**
- `stage13_aligned_rns.py`: Round-4 timing-in-stdout issue **FIXED**. All 3 R4 modes exit `0` with byte-identical stdout (`aaecdb7f9bf099e6`).
- `verify_rns_cert_prototype.py`: PASS all 3 modes (`2198ead9823fa356`).

### Swarm B (`grok-phase0-faraday`) — **100% GREEN**
- `verify_foundry_theorems.py`: PASS all 3 modes (`8a3b105643f848c3`).
- `guillotine_independent.py`: PASS all 3 modes (`6a7e35a4a477ed2a`).

### Swarm F (`grok-buckmaster-unlocks`) — **Core Engine FIXED, Test Harness Still Failing `-I`**
- **`quat_rns_gemm_engine.py` (`c0e0dd94c040`) torture results — 5/5 `MATCH=True`!**
  - `2^31 * 1` → `MATCH=True` (**Round-3/4 `c_int32` bug FIXED!**)
  - `-(2^31+1) * 1` → `MATCH=True`
  - `2^100 * -3` (full 4-tuple) → `MATCH=True`
  - `-(2^150+7) * 2^10` (full 4-tuple) → `MATCH=True`
  - `cancel 2^120 + small` → `MATCH=True`
- **`verify_quat_rns_tc.py` (`96ad5977d4a3`) STILL FAIL:**
  - Under `python3 -I`, line 18 `import quat_rns_gemm_engine as eng` crashes with `ModuleNotFoundError`.
  - Without `-I`, line 504 → `check_bench()` (L450) → `benchmark_ozaki_vs_quaternion()` crashes with `ModuleNotFoundError: No module named 'numpy'`.
  - Fix: add `sys.path.insert(0, str(Path(__file__).resolve().parent))` before L18, and guard/skip the `numpy` bench (or replace with pure-int check) when `numpy` is unavailable.

### Swarm J (`grok-u1-mhd-mechanism-a`) — **2 R4 Failures (1 Boundary Counterexample + 1 `-I` Import)**
- **`exterior_census_mech_a.py` (`15cd21d1cc9b`)**: fails all 3 R4 modes at **line 391**: `CHECK_FAIL: a separating leaf has a corner on |y| = 165` (`close == bound or far == bound` hit `on_circle > 0` inside `geometry_census()`, lines 379–381). Inspect & classify exact-circle corner leaves (or update the assumption `on_circle == 0` if a Pythagorean/exact rational corner truly hits `|y| = 165`).
- **`mech_a_multizone_prototype.py` (`27328f9fd42c`)**: fails all 3 R4 modes at **line 14**: `ModuleNotFoundError: No module named 'exterior_census_mech_a'` under `python3 -I`. *(Without `-I`, it passes with `status=MECH_A_MULTIZONE_PROTOTYPE_PASS`, `mode_slots_reduction=7492992`, `port_entries_reduction=92354872896`, `path_block_peak_reduction=15993744`, `B_sum_real_hi_complex=287233324560`!)* Fix: `sys.path.insert(0, str(Path(__file__).resolve().parent))` before line 14.
