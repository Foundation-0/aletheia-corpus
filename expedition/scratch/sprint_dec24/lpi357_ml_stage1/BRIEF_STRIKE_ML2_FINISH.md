# Brief: Finish `LPI-357` Strike ML-2 — Industrial & Manufacturing Quantization Operators (`LPI-361` / `LPI-361b` / `LPI-361c`)

The prior worker timed out at 900s while refining `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml2_industrial_mfg/run_strike_ml2.py` (40 KB).
Your job: audit, simplify/fix, and execute `run_strike_ml2.py` cleanly against the original preregistered brief `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/BRIEF_STRIKE_ML2_INDUSTRIAL_MFG.md`.

**Strict Constraints (`H4` / `K-06` / Law 3):**
- **ZERO GPU access** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; local RTX 3080 halted pending reset).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` on CPU (`<512 MiB` peak RSS; mmap real cached safetensors slices from `Inkling-2-Mini`, `Dory2.0-4B`, `gemma-4-E4B-it`/`E2B-it`).
- **Zero bare `assert`s**. Fast runtime (`<45s` per mode so 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error` finishes cleanly with byte-identical JSON/stdout SHA-256!).
- Test ALL 4 preregistered gates honestly (`KG-ML2A` Controlled Implosion router-hinge $P_\perp \Delta W P_\parallel = 0$, `KG-ML2B` Schröder prime-width QRD vs zero-padded Hadamard & Identity on non-$2^k$ widths, `KG-ML2C` $67^\circ$/golden-angle layer rotation + SIMP/Helmholtz continuation, `KG-ML2D` multi-pass roughing/finishing + Stoney bilateral balancing $M_{\text{net}}=0$) with matched controls, 5 seeds, and scrambled nulls. Report `PROMOTE_TO_STAGE2` / `PARTIAL` / `FALSIFIED` honestly with zero smoothing.
- Write `results_ml2.json` and compact `<=30L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml2_industrial_mfg/FINDINGS.md`. Do NOT edit `cartography/` or git-push anything.
