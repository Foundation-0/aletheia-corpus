/-
S236 Foundation-0 Tri-Cornerstone root module (`Init`-only).
Submodules (`S236.GaugeShadow`, `S236.SchurOmitted`, `S236.TuranTrace`,
`S236.CircCSS`, `S236.HalfTie`) are built as targets via `lakefile.toml` globs
without cross-importing `S236.Challenge`.
-/

namespace S236

def trackId : String := "s236-f0-tricorn"

end S236
