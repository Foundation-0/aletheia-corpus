# cops Lean 4 Support — Design + Clean-Room Prototype

**Status:** DRAFT for PI sign-off. Not submitted upstream. License clarification issue must be opened and resolved first.

---

## 1. License-Clarification Issue (draft for PI review)

**Repo:** `1337isnot1337/cops`
**Type:** Issue
**Title:** `Question: what license do you intend for cops?`

**Body:**

> Hi Cinna,
>
> cops is genuinely useful — the one-token command convention and the compact output format save real tokens in agent workflows. We have been evaluating it locally for our own multi-agent pipeline.
>
> We would love to contribute back: Lean 4 / `lake build` support is the concrete gap we keep hitting. Commands 27/28/29 are Python-AST-only, and the compact test reporter is pytest-only. A Lean declaration outline + bounded slice reader + quiet `lake build` error reporter would be a natural extension, and we have a clean-room prototype ready to share.
>
> Before we invest more time, could you clarify which license you intend for cops? The repo currently has no LICENSE file, which makes it hard for us to justify contributing or weaving it into our tooling. Apache-2.0 or MIT would work well for us.
>
> Either way, thanks for building this — the token-efficiency focus is exactly right.

---

## 2. Technical Design: Lean 4 Declaration/Symbol Outline + Bounded Slice Reading

### 2a. Command ID Allocation

cops uses stable decimal command IDs (see `cops_codes.py` GROUPS). Free ranges identified:

| ID | Command | Mirrors | Description |
|----|---------|---------|-------------|
| 100 | `lean-outline` | 28 (`outline`) | List declarations + line ranges in `.lean` files |
| 101 | `lean-read` | 27 (`symbol`) | Read declaration bodies by name |
| 102 | `lean-slice` | 114 (`windows`) | Bounded line-range reading across files |
| 103 | `lake-build` | 53 (`verify`) / compact pytest | Quiet `lake build` with compact error reporter |

JSON forms: add 500 (600, 601, 602, 603), matching the existing `JSON_OFFSET = 500` convention.

### 2b. Declaration Scanner

Lean 4 declarations recognized:
- `theorem`, `lemma`, `def`, `structure`, `inductive`, `class`, `abbrev`, `instance`
- Modifiers: `private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`
- Nested declarations tracked via indentation

The scanner is regex-based (no tree-sitter dependency), keeping the prototype zero-dependency like cops' portable Python ZIP.

### 2c. Output Format (matching cops conventions)

**`100 file.lean`** (outline):
```
path/to/file.lean
  theorem    erdos_936.variants.two_pow_add_one    35-37
  theorem    erdos_936.variants.two_pow_sub_one    40-42
  def        EventuallyNotPowerful                 28-30
```

**`101 name file.lean`** (read body):
```
path/to/file.lean:35-37
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := by
  sorry
```

**`102 file.lean:10-20 other.lean:5`** (bounded slice):
```
path/to/file.lean:10-20
<lines 10-20>
other.lean:5
<line 5>
```

**`103`** (lake build):
```
Build failed: 3 errors in 2 files (1 warning)

src/Bad.lean (2 errors)
  42:10: type mismatch
  57:3: unknown identifier
  ... 0 more

src/Other.lean (1 error)
  12:8: unsolved goals
```

### 2d. Clean-Room Prototype

See `lean_outline_prototype.py` in this directory. Written from the public SHORTCUTS.md command conventions and documented behaviour of commands 27/28/29. No cops source code copied.

### 2e. `lake build` Quiet/Compact Error Reporter

The compact pytest reporter (`cops_pytest_agent.py`) groups failures by type, shows one example + count. The `lake build` counterpart:

1. Run `lake build` (or `lake build TARGET`)
2. Parse Lean 4's `file:line:col: severity: message` error format
3. Group errors by file, show count + first 3 examples per file
4. Exit with lake's return code
5. `--quiet` / `-q` flag suppresses success output
6. JSON form (603) returns structured error list

---

## 3. Integration with Aletheia (post-license)

If license is resolved favorably:
- `100`/`101`/`102` replace slow `rg` sweeps for Lean symbol navigation in math0/abc-lean workflows
- `103` provides compact `lake build` feedback for the Lean verification pipeline
- Token accounting (`56`) can measure savings vs raw `lake build` output
