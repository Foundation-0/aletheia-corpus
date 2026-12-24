# Surgical Frontier-7 (`PRODUCTION_SYSTEM`): Fix `Moissanite-Labs/hone#11` (`Hone-X v3`) `torch._inductor` Compile Crash & Unlock Compiled H200 Training

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place fix on Moissanite-Labs/hone#11 (feat/hone-x-v3) eliminating the PyTorch 2.11/2.15 torch._inductor SymPy Max lowering crash in honex/routing.py, auditing honex/ for graph breaks, and adding full Inductor compile regression tests while preserving bit-exact compatibility with ahrazzle/Hone-X-v3-50M-Byte.
WHY_FRONTIER_ULTRA: Root-causing and cleanly rewriting PyTorch Inductor SymPy lowering failures across custom byte-level routing, STE quantization, and dynamic/static graph capture without altering trained model bit semantics requires deep PyTorch compiler and architecture expertise.
ANTI_ROTE_CONFIRMATION: Zero textbook certificates, zero rote Lean re-codification, zero duplicate PRs; directly resolves a real live H200 compile crash reproduced on PyTorch 2.11 and 2.15.

## LPI-39 Value & Scope Declaration
- **Category:** `PRODUCTION_SYSTEM`
- **Target Repo & Branch (IN-PLACE CONDENSED PR):** `[REDACTED_SECRET:unix_home_path]/Projects/hone-v3` on existing open PR branch `feat/hone-x-v3` ([Moissanite-Labs/hone#11](https://github.com/Moissanite-Labs/hone/pull/11)). Do NOT open a second PR; push clean commits directly to `feat/hone-x-v3`.
- **Tangible Production Impact:** `Hone-X v3` just scaled to live public Hugging Face flagship `ahrazzle/Hone-X-v3-50M-Byte` (beating storage-matched `12.5 MiB` RoPE-50M INT2 by `-0.1592 BPB` with `-18.6%` less H200 training energy in eager mode). Live H200 testing exposed a concrete `torch._inductor` compilation crash preventing `--compile` fused training on PyTorch `2.11+` and `2.15+`.

## Exact Live H200 Bug & Engineering Goals
1. **Reproduce & Fix the Exact `torch._inductor` Crash in `honex/routing.py:addresses`:**
   - On both PyTorch `2.11.0+cu130` (`hopper-1.3.1`) and PyTorch `2.15.0+cu132`, `test_cuda_worker[hone]` failed under `torch.compile` with:
     `ValueError: The argument '-((0))' is not comparable` inside `torch._inductor` `SymPy Max` lowering of `honex/routing.py:addresses` (`recent.clamp_min(-1)`).
   - Reproduce locally using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (check local PyTorch version and reproduce both CPU Inductor and CUDA Inductor paths if GPU is free, keeping VRAM `< 1 GiB` and RAM `< 2 GiB`).
   - Root-cause the exact symbolic-expression / integer-dtype / `clamp_min(-1)` interaction in `honex/routing.py` AND audit the ENTIRE `honex/` package (`routing.py`, `model.py`, `quant.py`, `ste.py`, `train.py`, etc.) for any other `torch._inductor` crashes, `SymPy` lowering issues, or unnecessary graph breaks under `torch.compile` (both static and dynamic shapes, forward + backward, `bf16` + `fp32`).
   - Implement a mathematically **bit-exact** Inductor-clean fix (ZERO change to routing semantics, ZERO change to the packed `Hone-X v3` binary checkpoint format compatible with `ahrazzle/Hone-X-v3-50M-Byte`!).
2. **Add Hard `torch.compile` Regression Tests + Verify Compiled Speedup:**
   - Add deterministic regression tests in `tests/` verifying:
     (a) `honex.routing.addresses` compiled vs eager bit-exact parity (`0` diff across edge cases: empty/start-of-sequence, boundary indices, short and long `T`),
     (b) full `HoneX` forward + backward step under `torch.compile` (`backend="inductor"`) matching eager logits/gradients within strict tolerance on CPU (and CUDA when available),
     (c) `torch._dynamo.explain` graph-break check documenting zero/minimal graph breaks in the compiled hot path.
   - Check if any hot `honex/` Python/PyTorch op or C11 inference path can also be cleanly simplified for better Inductor fusion (without breaking any existing tests or packed binary compatibility), and measure eager vs compiled step time locally.
3. **Hygiene & In-Place PR Push:**
   - Keep `WEIGHTS=0`, zero `__pycache__` committed, zero `/home/<user>` host paths, zero secrets, natural `apros` prose.
   - Run the complete `hone-v3` test suite (Python + C11 tests + new Inductor compile tests) and confirm 100% PASS.
   - Commit cleanly and push directly to `origin feat/hone-x-v3` (`Moissanite-Labs/hone#11`).

## Deliverable
- Clean commits pushed to `Moissanite-Labs/hone#11` (`feat/hone-x-v3`) with all tests passing.
- Concise receipt written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_HONEX_INDUCTOR_FIX_DEC12.md` (`<=30` lines): exact commit SHA, root cause of `'-((0))' is not comparable`, exact fix + parity verification, `torch._dynamo.explain` graph-break count, and eager vs `torch.compile` local speedup.
