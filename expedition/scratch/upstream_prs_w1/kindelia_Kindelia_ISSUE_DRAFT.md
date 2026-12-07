# Issue Draft: `kindelia/Kindelia` (Gate-0 License Clarification)

**Target:** `https://github.com/kindelia/Kindelia/issues/new` (`isPrivate: false`, `isArchived: false`, `licenseInfo: null`; verified 0 existing open/closed issues or PRs referencing `LICENSE`)

**Title:**
`Clarify repository license at root (MIT vs Apache-2.0)`

**Body:**

`kindelia/Kindelia` currently has no `LICENSE` file at the root of `main`, so GitHub reports the repository license as unset (`null`) even though `Cargo.toml` on the `legacy` branch declared `license = "MIT"`. Because downstream contributors and automated tools treat an unlicensed root repository as all-rights-reserved by default, adding an explicit `LICENSE` file removes ambiguity around using and contributing to the C and Bend codebases.

Other repositories in the same ecosystem already carry explicit OSI licenses: `HigherOrderCO/HVM2`, `HigherOrderCO/Bend1`, and `bendlang/bend` use `Apache-2.0`, while `HigherOrderCO/HVM1`, `HigherOrderCO/HVM3`, and `HigherOrderCO/Kind` use `MIT`.

Could you confirm whether `main` is intended to remain `MIT` (matching `Cargo.toml` on the `legacy` branch) or adopt `Apache-2.0`? Happy to open a one-file PR adding the matching root `LICENSE` once confirmed.
