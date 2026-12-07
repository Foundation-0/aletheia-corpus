# Staged Upstream Contribution Candidates — `astral-sh/ruff` (`ty_python_semantic`)

- **Originating Public Repositories:**
  - Source monorepo (PR target per `astral-sh/ty/CONTRIBUTING.md`): [`astral-sh/ruff`](https://github.com/astral-sh/ruff) (`isPrivate: false`, `MIT`, HEAD [`da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2`](https://github.com/astral-sh/ruff/commit/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2), `2026-12-02`)
  - Issue tracker / release wrapper: [`astral-sh/ty`](https://github.com/astral-sh/ty) (`isPrivate: false`, `MIT`, HEAD [`775a21d4fb2a453cb41d3659a1c499590a7d62c8`](https://github.com/astral-sh/ty/commit/775a21d4fb2a453cb41d3659a1c499590a7d62c8), pinning `ruff` at [`481071f9f57999c484d5920b5d6ca8f97b132f20`](https://github.com/astral-sh/ruff/commit/481071f9f57999c484d5920b5d6ca8f97b132f20))
- **Status:** **STAGED ON DISK ONLY — NOT POSTED UPSTREAM.**
- **Verification Scope (`Law 4`):** `N0` / `static_source_verified` (`uncompiled_source` — line-verified directly against `astral-sh/ruff@da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2` and deduplicated against open issues in `astral-sh/ty` and open PRs in `astral-sh/ruff`; **requires local `cargo test -p ty_python_semantic` unit-test reproduction before opening any upstream issue or PR**).
- **Deduplication Check (`2026-12-02`):** Searched `astral-sh/ty` issues and `astral-sh/ruff` PRs for `recursive_type_normalized_impl`, `Divergent Intersection`, and `TypeForm recursive`. Open cycle issues (`astral-sh/ty#3837`, `#4614`, `#4615`, `#4899`) and open PRs (`astral-sh/ruff#28473`, `#29648`, `#26625`) do **not** address either defect below.

---

## Candidate 1 — `IntersectionType::recursive_type_normalized_impl` Bypasses `IntersectionBuilder` and Violates `Divergent` Dominance & Negative-Set Invariants

- **Target File & Lines:** [`crates/ty_python_semantic/src/types/set_theoretic.rs#L1314-L1347`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/set_theoretic.rs#L1314-L1347) (blob SHA `d19c1b0f1090b5f26092591bd56121ff33d45f4d`)
- **Caller:** [`crates/ty_python_semantic/src/types.rs#L4131-L4133`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L4131-L4133)
- **Invariant Definitions:** [`crates/ty_python_semantic/src/types/set_theoretic/builder.rs#L2344-L2361`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/set_theoretic/builder.rs#L2344-L2361) and [`builder.rs#L2641-L2651`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/set_theoretic/builder.rs#L2641-L2651)

### Defect Mechanism

When `nested == false`, `IntersectionType::recursive_type_normalized_impl` currently normalizes positive and negative elements independently with `.unwrap_or(div)` and constructs a raw `IntersectionType::new(db, positive, negative)` without going through `IntersectionBuilder`:

```rust
let positive = if nested {
    self.positive(db)
        .iter()
        .map(|ty| ty.recursive_type_normalized_impl(db, env, div, nested))
        .collect::<Option<FxOrderSet<Type<'db>>>>()?
} else {
    self.positive(db)
        .iter()
        .map(|ty| {
            ty.recursive_type_normalized_impl(db, env, div, nested)
                .unwrap_or(div)
        })
        .collect()
};

let negative = if nested {
    self.negative(db)
        .try_map(|ty| ty.recursive_type_normalized_impl(db, env, div, nested))?
} else {
    self.negative(db).map(|ty| {
        ty.recursive_type_normalized_impl(db, env, div, nested)
            .unwrap_or(div)
    })
};

Some(IntersectionType::new(db, positive, negative))
```

Whenever any element returns `None` from `recursive_type_normalized_impl(db, env, div, false)` (for example, `Type::TypeForm` via Candidate 2, `KnownInstanceType::Literal`, or any `Callable` / `SubclassOf` / `ClassLiteral` whose inner recursive normalization returns `None`), this produces two structurally invalid `IntersectionType` shapes:

1. **Coexisting `Divergent` in `positive`:** If an intersection has $\ge 2$ positive elements (e.g., `Proto & X`) and `X` normalizes to `None`, `positive` becomes `{Proto, Divergent}` (`positive.len() == 2`). This violates `T & Divergent -> Divergent` (`builder.rs:2344-2361`), and if the resulting intersection is later narrowed with a negative element in `InnerIntersectionBuilder::add_negative_impl`, line `2643` triggers:
   `debug_assert_eq!(self.positive.len(), 1, "`Divergent` should be alone")`.
2. **Direct `Divergent` in `negative`:** If any negative element normalizes to `None`, `.unwrap_or(div)` places `Type::Divergent` directly into `IntersectionType.negative`. This violates `builder.rs:2647-2651` (`~Divergent` must collapse the intersection to positive `negated_divergent`, never inhabit `negative`).

### Proposed Fix Sketch (Requires `cargo test` Verification)

Change `IntersectionType::recursive_type_normalized_impl` to return `Option<Type<'db>>` (matching `Type::EnumComplement` directly below it at `types.rs:4134-4136`), and when `nested == false`, if any positive element collapses to `None`/divergent return `Some(div)`, and if any negative element collapses to `None`/divergent return `Some(div.negated_divergent().unwrap_or(div))` (or reconstruct through `IntersectionBuilder` so all intersection invariants are enforced uniformly).

### Draft Upstream Issue / PR Title

`[ty] Avoid constructing raw IntersectionType containing Divergent during recursive cycle normalization`

---

## Candidate 2 — `Type::TypeForm` Ignores `nested` in `Type::normalize_recursive`, Collapsing Top-Level `TypeForm[...Divergent...]` to Bare `Divergent`

- **Target File & Lines:** [`crates/ty_python_semantic/src/types.rs#L4195-L4198`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L4195-L4198) (blob SHA `c69775f327556ab24f1dff17d55ad5727e16041f`)
- **Contract & Neighbors:**
  - Documented contract: [`types.rs#L4067-L4076`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L4067-L4076) ("When `nested` is false, create a type containing `Divergent` types instead of propagating `None` (we should use `unwrap_or(Divergent)`).")
  - Immediate neighbors: `Type::TypeIs` & `Type::TypeGuard` via `recursive_type_normalize_type_guard_like` ([`types.rs#L2445-L2463`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L2445-L2463), [`types.rs#L4189-L4194`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L4189-L4194)), `Type::SlotDescriptor` ([`types.rs#L4151-L4161`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types.rs#L4151-L4161)), and `KnownInstanceType::Annotated` ([`known_instance.rs#L424-L434`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/known_instance.rs#L424-L434)).

### Defect Mechanism

Lines `4189-4198` of `crates/ty_python_semantic/src/types.rs`:

```rust
Type::TypeIs(type_is) => {
    recursive_type_normalize_type_guard_like(db, env, type_is, div, nested)
}
Type::TypeGuard(type_guard) => {
    recursive_type_normalize_type_guard_like(db, env, type_guard, div, nested)
}
Type::TypeForm(typeform) => typeform
    .type_argument(db)
    .recursive_type_normalized_impl(db, env, div, true)
    .map(|ty| TypeFormType::from_type_expression(db, ty)),
```

Unlike `TypeIs`, `TypeGuard`, `SlotDescriptor`, and `KnownInstanceType::Annotated`, `Type::TypeForm` never inspects `nested`:

- When `nested == false` (top-level call from `recursive_type_normalized_impl_with_cycle` at `types.rs:3998` or union arm call from `UnionType::normalize_recursive` at `set_theoretic.rs:769`), any `TypeForm[Divergent]` or `TypeForm[list[Divergent]]` calls `recursive_type_normalized_impl(db, env, div, true)`, which returns `None`.
- `.map(...)` propagates `None` instead of substituting `.unwrap_or(div)` inside `TypeFormType::from_type_expression(db, ty)`.
- The caller's `.unwrap_or(div)` then discards the outer `TypeForm` wrapper entirely, collapsing `TypeForm[list[Divergent]]` to bare `Divergent` (and `TypeForm[int] | TypeForm[list[Divergent]]` to `TypeForm[int] | Divergent`) instead of preserving `TypeForm[Divergent]`, and also serving as a direct trigger for Candidate 1 when a `TypeForm` appears inside an intersection.

*(Note: `KnownInstanceType::Literal(ty)` at [`known_instance.rs#L421-L423`](https://github.com/astral-sh/ruff/blob/da1df8aea2ad442e1d07e4ca3ed4b6b81cbfe7b2/crates/ty_python_semantic/src/types/known_instance.rs#L421-L423) has the same unconditional `nested = true` shape; verify during reproduction whether `KnownInstanceType::Literal(Divergent)` is semantically permitted before modifying `Literal`, whereas `TypeForm[Divergent]` is unambiguously valid since `TypeFormType` holds an arbitrary `Type<'db>`.)*

### Proposed Fix Sketch (Requires `cargo test` Verification)

```rust
Type::TypeForm(typeform) => {
    let ty = if nested {
        typeform
            .type_argument(db)
            .recursive_type_normalized_impl(db, env, div, true)?
    } else {
        typeform
            .type_argument(db)
            .recursive_type_normalized_impl(db, env, div, true)
            .unwrap_or(div)
    };
    Some(TypeFormType::from_type_expression(db, ty))
}
```

### Draft Upstream Issue / PR Title

`[ty] Preserve outer TypeForm wrapper when nested == false in Type::normalize_recursive`
