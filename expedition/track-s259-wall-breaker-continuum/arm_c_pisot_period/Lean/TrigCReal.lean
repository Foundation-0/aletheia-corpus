/-
SPDX-License-Identifier: Apache-2.0
TrigCReal.lean

Root re-export module for the pure-Init Lean 4.36.0 `TrigCReal` library
(Track S259 / EXP-Q127 Arm C).

Read-only Track S250 ContinuumCore reference anchors (never mutated):
  - ContinuumCore/RatQ.lean              sha256:3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143
  - ContinuumCore/ConstructiveReal.lean  sha256:5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0
  - ContinuumCore/SinEnclosure.lean      sha256:a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e
  - VerifyAxioms.lean                    sha256:2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195

Axioms used across the entire library: propext and Quot.sound only
(zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool / Lean.trustCompiler, zero Mathlib).
-/

import TrigCReal.RatQ
import TrigCReal.ConstructiveReal
import TrigCReal.TrigSeries
import TrigCReal.ChebyshevNiven
