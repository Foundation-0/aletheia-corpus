# PR Draft: `open-agent-infra/RSInfer`

**Target:** `https://github.com/open-agent-infra/RSInfer` (`Apache-2.0`, `isPrivate: false`, `isArchived: false`, 1 open PR `#6` which does not touch `engine/core/manifest/`)  
**Patch:** `RSInfer.patch`

**Title:**
`fix(manifest): catch unpacked mutable globals and aliased platform.graph() calls`

**Body:**

Two AST gaps in `engine/core/manifest/checks.py` let non-plan modules bypass `manifest.mutable_global` and `manifest.graph_outside_plan`:

1. **Unpacked, chained, starred, and walrus module globals (`_assignment` / `_mutable`):**
   `_assignment` only handled single-target `ast.Name` assignments (`len(node.targets) == 1`), so tuple/list unpacking (`A, B = [], 1`), chained targets (`A = B = set()`), starred targets (`HEAD, *TAIL = (1, 2)`), and walrus/starred RHS wrappers (`STATE = (x := [])`) passed unchecked. Replacing `_assignment` with recursive target pairing (`_assignments`, `_unpack_target`) checks each bound name against its corresponding value when sequence lengths match, so immutable bindings alongside mutable ones are not misclassified, and keeps immutable constants (`tuple`, `frozenset`, `MappingProxyType`) allowed.

2. **Aliased `platform.graph()` calls (`_calls_graph`):**
   `_calls_graph` only matched direct `(x.)platform.graph()` calls, missing aliases such as `g = ctx.platform.graph; g()`, `p = ctx.platform; p.graph()`, chained rebindings, walrus calls `(g := ctx.platform.graph)()`, and `getattr(ctx.platform, "graph")()`. Adding scope-aware fixed-point alias tracking (`_scope_calls_graph`) catches all of those forms while avoiding cross-function false positives on unrelated local functions.

Note: recursing `_mutable()` into `ast.Tuple` and `ast.IfExp` was intentionally left out here because `engine/kernels/deepinfer/unit.py` (`SOLUTIONS`) and `engine/kernels/triton/fla/{chunk_delta_h,chunk_o,cumsum,utils}.py` currently contain `{}` / list literals inside module-level tuples and conditional expressions, which would fail `test_frontend_and_request_table_units_obey_the_engine_rules`.

### Verification

- Added 9 positive and 1 negative regression cases to `tests/units/core/test_manifest.py` (including immutable tuple/`frozenset`/`MappingProxyType` constants and unrelated local lambdas).
- Ran `pytest tests/units/core/ tests/units/frontend/test_manifest.py tests/scenarios/test_no_temporary_checks.py -q` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: `65 passed` in all three modes (including `test_frontend_and_request_table_units_obey_the_engine_rules` across the live `engine/` tree).
