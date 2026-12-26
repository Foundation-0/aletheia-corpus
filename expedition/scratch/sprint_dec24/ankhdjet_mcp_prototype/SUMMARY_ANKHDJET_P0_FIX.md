# Receipt: `LPI-325` P0 Fix (`ankhdjet_mcp_prototype.py`)
- **Verdict:** `PASS`. Replaced raw `ui[1]*vj[1]` with U(1)-invariant Hermitian `dot = Re(conj(u)v)` on common SO(2) RoPE-rotated `(u, v)`; `(2^nbits-1)-dot = i^j`.
- **XOR under rotation:** `(3/5,4/5)` and `t=4095, 1_000_000` give `100.00%` on 4x4/8x8, `Delta=-2.0000`, max drift `8.882e-16 <= 1e-14`; linear baselines stay `Delta=0` (`56.25%` / `42.19%`).
- **F09 (9/9 faults):** old raw product under `(3/5,4/5)` collapses to `12.50%` / `9.38%`, `Delta=-0.0800`; fixed Hermitian gate passes `100.00%`.
- **ASAP7 kill-gate:** SRAM `35.433 mm^2` (`0.016124` tie / `0.012926` budget um2/bit); bare `32.616`, cell+periphery `45.995` (Kaizen `45.997`, FAIL `+10.56`), compacted `22.509 mm^2` PASS.
- **Law-5 separation:** passive-bulk inverse crossover `r*_pas=0.3955 N` != block-masked forward `y=(M*A)x+U C^-1 V^T x`; masking invalidates `A^-1`, forward pass needs none.
- **3-mode R4 (`CUDA_VISIBLE_DEVICES=""`):** `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, 0 stderr, 0 bare asserts, `9/9` faults, byte-identical stdout SHA-256 `8e0f57fd8bf6eaafea600f501cbddd01e5864375f94675d8be3163ca6a373967`.
