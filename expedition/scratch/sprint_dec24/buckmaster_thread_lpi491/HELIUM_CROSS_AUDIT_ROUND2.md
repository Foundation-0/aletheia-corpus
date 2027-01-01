# HELIUM Cross-Family Audit — Round 2 (`LPI-491`)

Independent verification of:
1. `@buckmaster-neon`'s `NEON_BUCKMASTER_MONUMENTAL_PEEL.md` + `verify_neon_bedrock_lpi491.py`
2. Grok Swarm D's `CUDA_AUDIT_VS_ZIMMERMANN_MAP.md` (`37.7 KB`)

Every item below checked directly against local primary files and independent scripts.

---

## 1. Audit of `@buckmaster-neon` (`NEON_BUCKMASTER_MONUMENTAL_PEEL.md`)

**Verdict: SUBSTANCE VERIFIED (`PASS` with minor line-number/constant drift fixes).**

### R4 3-Mode Script Re-Check (`verify_neon_bedrock_lpi491.py`)
- Modes: `python3`, `python3 -O`, `python3 -OO`
- Exit code: `0` on all 3
- Stdout SHA-256: `d53a8e6fc763880913dd91745720fb2990b3064ba17f70b969f82a9301ff7abc` (identical across all 3 modes; matches Neon's receipt verbatim)
- Verdict printed: `ALL_NEON_BEDROCK_CHECKS_PASS`

### Primary-Source Line-by-Line Audit of Smoking Guns

| Claim in `NEON_BUCKMASTER_MONUMENTAL_PEEL.md` | Status | Exact Verified Primary Location / Fix |
|---|---|---|
| `weights/functions.py:72` hard-locks `J == 1` | **CONFIRMED (off by 1 line)** | Line **72** is `J = len(levels)`; line **73** is `require(J == 1, "there is not exactly one tail level")`. |
| `weights/tail.py:106` zeroes forcing modes outside `levels[0]` | **CONFIRMED (off by 4 lines)** | Line **106** is `require(0 < c <= wf["c"] * (1 + 1e-15), ...)`; exact forcing-mode check is line **110**: `require(abs(l) <= levels[0] and abs(l - n) <= levels[0], "no mode of a forcing field lies in a piece")`. |
| `weights/tail.py:286` has multi-zone `top_block = levels[zone - 1]` | **CONFIRMED (off by 2 lines)** | Exact line is **284**: `(np.asarray(table["top_block"]) == np.array(levels)[np.asarray(table["zone"]) - 1]).all()`. |
| `Prop. B.1 eq. (B.20)` keeps full `⟨b_i, Mv⟩_H` | **CONFIRMED** | Paper p. 54–55 eq. `(B.20)`: `⟨F, Mv⟩_H - (3/50)‖v‖_w² - c_μ‖v‖_μ² - ∑ β_i⟨b_i, Mv⟩_H ≥ ∫∫ (∑ I_ι + J) dy dθ`. |
| `residue_product.py` splits `ℤ[i]/(p) ≅ 𝔽_p²` (`22` split, `18` inert) | **CONFIRMED** | `arith/residue_product.py:51–53`: `REAL_MODULI` (40), `SPLIT_MODULI` (22 odd coprime w/ `x²+1≡0`), `INERT_MODULI` (18); `DIGIT_BITS=38`, `REDUNDANT_BITS=9`, `MAX_DIGITS=7`. |
| `int8→int32 K_max = 131,071` | **MINOR CODE-VS-THEORY DRIFT** | Theoretical `(2^31-1)//128^2 = 131,071`, but actual code sets `K_BLOCK_MAX = 131056` (`residue_product.py:27`) and `Assumptions.md` §8 L13 uses `1023 * 128 = 130,944`. |
| `FractionalChallenge.lean:53–68` steady-rotating profile for `α ∈ (1, 5/4)` | **CONFIRMED (slight shift)** | `RotatingFractionalProfileExists` is lines **63–72**; theorems `fractional_breakdown_on_{space,torus}` at lines **74–80** (`1 < α`, `α < 5/4`). |
| `24` remaining cuBLAS call sites | **CONFIRMED** | `CUDA.md:209–213`: `bounds_second_model` = 6, `cell_models` = 10 (**1 proposal only, 9 bound lines**), `holds` = 9 $\implies$ **24 bound lines** (25 total listed). |
| `75,799 / 80,670` port files (`93.96%`), `1,334` holds, max real front `152,642` | **CONFIRMED** | `Audit/data/read.md:382` (`data/read.py:1029`: 75,799 ports), `read.md:358` (1,334 holds), `clauses.md:473` (real front ≤ 152,642), `side_conditions.md:206` (complex front ≤ 152,642). |

---

## 2. Audit of Grok Swarm D (`CUDA_AUDIT_VS_ZIMMERMANN_MAP.md`)

**Verdict: VERY STRONG (`PASS` with 1 critical technical caveat in §6.1).**

### Independently Verified Numbers (Zero Slips Caught!)
1. **XML-bbox separation of `glibc244.pdf` Table 1 (p. 4, bin32) & Table 3 (p. 10, bin64):**
   - Table 3 headers: `ArmPL` (`x=467`), `CUDA` (`x=504`), `ROCm` (`x=539`).
   - Exact CUDA binary64 values confirmed verbatim: `exp=0.928`, `exp2=0.948`, `erfc=4.51`, `log=0.564`, `log1p=1.50`, `cosh=1.40`, `sin=1.52`, `cos=1.52`, `tan=2.09`, `asin=1.99`, `acos=1.53`, `pow=1.84`, `hypot=1.89`, `atan2=1.77`, `tgamma=10.1`, `cbrt=0.501` (`ROCm` neighbor = `cosh 0.563`, `hypot 1.21`).
   - Table 1 headers: `CUDA` (`x=519`), `ROCm` (`x=556`). Exact CUDA binary32 values confirmed: `exp=1.94`, `exp2=2.39`, `erfc=4.49`, `pow=2.60`, `tan=3.10`, `sinh=2.94`, `log1p=0.887`, `hypot=1.03`.
2. **Table 11 worst-case `cos` vs `theoremSC` domain cutoff:**
   - Table 11 CUDA binary64 `cos` input = `0x1.25133ca3904dfp+20` = **`1,200,435.79 > 2²⁰ = 1,048,576`**.
   - `Audit/Common/FunctionCheck/Kernel.lean:336, 347, 357, 623` literally reject `|x| > 1048576` (`theoremSC`). Confirmed real domain hole!
3. **`CUDA.md` tightest lines & counts (`CUDA.md:145–165`):**
   - `complex quotient`: `27,770,139,909` values, max `2.00u`, strictest allowed **`2.1u`** (`5%` headroom — real tightest line!).
   - `complex product`: `11,943,817,658,700` values, max `2.00u` overall vs `3u` (unseparated `1.01u` real-factor limit).
   - `log2` rule change: `1 + 2⁻²⁰` absolute (not ulp); `holds/covers.py:211` waiver: `739,812` each `cos/sin` (`96` each truly finite).
   - `12,179,959,356,690` cuBLAS scalars, `1,636,127` products, `108` units, `1,080` CPU-hrs Arb; `holds/enclosures.py:741` diagonal sign GPU-repeat only for `S ≲ J·2⁻¹⁰⁷⁵`.

### CRITICAL TECHNICAL CAVEAT CAUGHT IN SWARM D §6.1
- **§6.1 ("A sum of `J ≤ 2²⁴` such products has at most 130 significant bits, plus a shared scale... A product of moduli `P ≥ 2¹³¹` does [hold the exact dot]"):**
  - **False for unaligned arbitrary binary64 inputs!** Individual binary64 exponents span `[-1074, 971]` (`2,046` bits), so products `x_k y_k` span `[-2148, 1942]` (`4,090` bits).
  - A `131`-bit CRT (`P ≥ 2¹³¹`) yields `error = 0` **ONLY** if all `x_k, y_k` are **already aligned to a common exponent** (zero dynamic range beyond the `53`-bit significand). Otherwise, bits shifted out during common-scale alignment are **dropped** and must be interval-bounded — or a full **Kulisch superaccumulator (~4,200+ bits)** is required!
  - Note: `residue_product.py` explicitly takes a fixed-point bit-budget `B` (`80..220`, `P ≥ 2^(B+9) + 2^(B-11)`, digits in base `2³⁸`, `MAX_DIGITS=7`), and Swarm D's conclusion that single-channel `rns62` / `rns84` cannot hold a 130-bit dot remains 100% **TRUE**. Just fix the wording in §6.1 so `@rns-compressor` does not omit common-scale alignment / remainder bounding!
