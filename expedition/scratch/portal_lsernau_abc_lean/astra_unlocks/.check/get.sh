set -e
export LEAN_NUM_THREADS=3 MATHLIB_CACHE_DIR=$PWD/../mathcache
if ! test -d .lake/packages/mathlib/Mathlib; then git clone --depth=1 --branch v4.34.1 https://github.com/leanprover-community/mathlib4 .lake/packages/mathlib; fi
lake exe cache get Mathlib.NumberTheory.Primorial Mathlib.RingTheory.Radical.NatInt Mathlib.Topology.Algebra.Order.Floor Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic Mathlib.Data.Nat.PrimeFin
