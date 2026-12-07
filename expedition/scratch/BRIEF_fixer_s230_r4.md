# Brief: `fixer-s230-r4` — Surgical 2-Line AST Scanner Hardening for `Track S230` (`S230-R4-M1`, `S230-R4-M2`, `R4-L1..L8`, ZERO GPU!)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
Work strictly **CPU-only** (ZERO GPU, preserve locked `PREREG.json` `8705ba42` & raw GPU `outcomes.json` `0ee71ac4` verbatim!).

## Inputs
- Audit report: `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R4.md` (`0H / 2M / 8L`)
- Track dir: `$HOME/Projects/expedition/track-s230-hinged-anna-gpu/`

## Mandatory Fixes
1. **`S230-R4-M1`:** Reject `ast.AugAssign` with `ast.Div` or `ast.Pow` inside `EXACT_Q_FUNC_NAMES` (`py:1280-1298`) + add R5 selftest proving both are caught!
2. **`S230-R4-M2`:** Add `spawn*`/`exec*` (`os.spawn*`, `os.exec*`, `posix_spawnp`, `execv*`, etc.) and `__class__`/`__base__`/`__bases__`/`__mro__`/`__dict__`/`__subclasses__`/`__globals__`/`__builtins__`/`__getattribute__`/`__reduce__`/`__new__` to `bad_global_attrs` (`py:1158-1170`) + add R5 selftests!
3. **`S230-R4-L1..L8`:** Clean up non-blocking polish items (`-5.96%` sign phrasing, `g_r:=-h_r`, `tr(Cov)=1`, `s==0` t-test, `steps%50`, `4*ln2<14/5`, hardcoded floors, NVML fields).
4. Verify: `--cpu-selftest` PASS, CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`) PASS, `6x -I` R4 `--check` bit-identical PASS, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with closure summary & SHA-256s) + `swarm_wait` in the SAME final turn.
