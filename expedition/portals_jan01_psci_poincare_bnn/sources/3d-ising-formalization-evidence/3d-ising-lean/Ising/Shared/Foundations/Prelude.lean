module

public import Mathlib

/-!
# Mathlib, re-exported from a module file

Every file of this library imports Mathlib through this file. Lake warns about each non-module
file that imports a Mathlib module directly and replays that warning along the import graph;
routing the import through one `module` file keeps the build log (and Lake's stack) bounded.
-/
