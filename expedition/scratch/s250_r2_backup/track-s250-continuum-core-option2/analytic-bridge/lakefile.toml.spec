# Option-II Tier-1 Classical Lakefile Specification Template
# Activate in Step 5 by renaming to `lakefile.toml` and generating a pinned
# `lake-manifest.json` where EVERY external git dependency carries an exact
# 40-hex commit SHA (never a floating branch).
#
# Firewall rule: `../core` MUST NEVER reference or import `AnalyticBridge`.

name = "AnalyticBridge"
version = "0.1.0"
defaultTargets = ["AnalyticBridge"]

[[require]]
name = "ContinuumCore"
path = "../core"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.36.0"

[[lean_lib]]
name = "AnalyticBridge"
globs = ["AnalyticBridge", "AnalyticBridge.*"]
