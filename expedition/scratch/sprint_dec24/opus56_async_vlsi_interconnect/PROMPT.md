You are tackling a high-impact semiconductor & electrical-engineering research problem in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_async_vlsi_interconnect`:

**Core Research Question:**
Can self-timed, clock-free asynchronous wire codes (pulse/burst, delay-insensitive $m$-of-$n$, LEDR, phase-encoded, and bounded-burst queue/run-length codes) strictly dominate standard synchronous bus/serial line codes (NRZ, NRZI, Manchester, 4B5B, 8B10B, 64B66B, Bus-Invert, Crosstalk-Avoidance Codes) on the exact physical Pareto frontier of:
  1. **Exact capacitive switching energy per delivered bit** $E_b = \frac{1}{2} V_{DD}^2 \Delta v^\top C \Delta v / b$, where $C$ is the exact tridiagonal (and ground-shielded) inter-wire capacitance matrix $C_{ii} = C_g + 2 C_c$ (interior), $C_{i,i\pm 1} = -C_c$ (coupling ratio $\lambda = C_c / C_g \in \{0, 1, 2, 4, 5\}$ at advanced CMOS nodes!),
  2. **Worst-case Miller crosstalk delay factor** $\max_i (1 + \lambda \cdot \Delta_{\text{opp}}(i))$ (where opposite-direction adjacent transitions incur $1 + 4\lambda$ worst-case delay vs $1 + 2\lambda$ or $1 + \lambda$ under crosstalk-avoiding transition alphabets!),
  3. **Wire/pin-time efficiency** (bits per wire per cycle / channel capacity in bits per transition),
  4. **Self-timed completion detectability (delay-insensitivity / quasi-delay-insensitivity) & single-event transient (SET) fault detection** (including exact rational syndrome/unidirectional-error detection rates),
  5. **Clock-tree power elimination** (exact crossover wire length & switching activity factor $\alpha$ where removing global clock distribution beats synchronous overhead).

**Scientific Discipline (Strict):**
- Never assume asynchronous or exotic pulse codes win! Test honestly against the strongest classical baselines (exact Bus-Invert, Fibonacci/3C/2C Crosstalk-Avoidance Codes, 1-of-4 QDI, LEDR, Berger/Borden unidirectional codes, 8B10B, NRZI) and report exact **impossibility / dominance obstructions** wherever classical codes win!
- **Stage A -> Stage B exact operators:** derive closed-form exact rational / algebraic formulas (characteristic polynomials, Perron-Frobenius spectral radii $\rho(A)$, exact tridiagonal quadratic forms $v^\top C v$ in `fractions.Fraction` / integers / `SymPy` — ZERO floats in exact theorems!).
- Build an **exact event-driven gate-level Muller C-element & completion-detector digital simulator** in pure Python (arbitrary wire skew adversarial testing: verify delay-insensitivity under worst-case wire delay permutations, and verify negative controls where non-DI codes deadlock or glitch under skew!).
- Produce concrete, synthesizable **Verilog/SystemVerilog RTL reference modules** (`async_codec_ref.sv`) for the Pareto-optimal asynchronous interconnect codec (encoder + decoder + completion detector) and verify its truth table & skew immunity in Python against the exact specification!

**Required Deliverables in this directory (write incrementally so nothing is stranded):**
1. `verify_async_vlsi_interconnect.py` (ZERO bare `assert`s; explicit `if not ...: raise RuntimeError(...)`; `fractions.Fraction` + integer + `SymPy` for all exact checks; clear `[EXACT]`, `[SYMPY]`, `[NEGCTL]` tags; passes **3x R4 byte-identical** stdout across `-I -B`, `-I -O -B`, `-I -B -W error` saved to `r4_{normal,optimized,warnings}.out`).
2. `async_codec_ref.sv`: clean, synthesizable SystemVerilog reference implementation of the best Pareto-optimal crosstalk-aware self-timed interconnect encoder, decoder, and Muller C-element completion tree, cross-checked bit-for-bit against `verify_async_vlsi_interconnect.py`.
3. `ASYNC_VLSI_INTERCONNECT_THEOREMS.md`: rigorous mathematical proofs, exact rational Pareto tables across $\lambda = C_c/C_g \in \{0, 1, 2, 4, 5\}$, exact dominance vs impossibility boundaries, RTL architecture & synthesis guidance, and an honest SOP-27 Recursive "Why?" Peel to circuit-physics & Shannon/Sperner-theory bedrock.
4. `FINDINGS.md` (strictly <= 30 lines): concise summary of every proved theorem, exact Pareto numbers, honest obstructions/negative controls, R4 stdout SHA-256, and file list.
5. `SHA256SUMS`: covering all deliverable files + `r4_*.out`, verified `OK` with `sha256sum -c SHA256SUMS`.

Keep `PYTHONDONTWRITEBYTECODE=1`, ZERO stray `__pycache__`. Finish cleanly well inside the 20-minute budget.
