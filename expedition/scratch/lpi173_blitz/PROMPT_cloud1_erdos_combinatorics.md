# Cloud Frontier Strike 1: Completely New Open Erdős Combinatorial / Number-Theoretic Solves & Disproofs

Goal: **COMPLETELY SETTLE >= 1–2 genuinely OPEN Erdős problems** (either an unconditional proof OR a verified explicit finite counterexample disproof!) in combinatorial number theory, covering systems, unit fractions, Sidon/$B_h$ sets, primitive sets, divisor/totient/sigma identities, or finite Ramsey/Turán/hypergraph extremal thresholds.

## Anti-Duplication (DO NOT TOUCH)
Skip Erdős `#28`, `#142`, `#151`, `#311`, `#364`, `#367`, `#393`, `#935`, `#936`, `#977`, `#1082`, `#1088`, `#1095`, `#1100` (already handled) and skip trivial solved textbook problems.

## Strategy (Use Python3 Heavily for Discovery + Exact Witness Search!)
1. Brainstorm 5–8 genuinely OPEN Erdős problems (from Erdős Problems database / Bloom's list) where:
   - An explicit finite counterexample (covering system, CRT congruence construction, exact finite graph/coloring/set, exact arithmetic progression / divisor witness) can be discovered via exact Python search and **completely disproves** the open conjecture, OR
   - A clean algebraic / combinatorial / LP-duality / exact modular-obstruction proof **completely resolves** an open Erdős problem or an open exact-threshold case!
2. Test your candidates aggressively in `python3` FIRST (zero wasted time on dead ends!). Once you hit a **REAL, UNCONDITIONAL BREAKTHROUGH** (confirmed against every edge case and negative control!), verify it to 100% perfection with `fractions.Fraction`/`int` across 3× R4 modes, write the full airtight proof, and write the self-contained Pure-Init Lean 4.36.0 formalization!

## Strict Cloud Deliverable & Verification Contract (READ CAREFULLY)
You are running in a Codex Cloud Linux container (`python3` available; `lean` NOT installed in container — our local host will compile and `leanchecker -v` your Lean 4 code immediately upon return!).
Therefore, your final response MUST be **100% self-contained, zero-handwaving, publication-grade**, and contain ALL FOUR fenced blocks clearly labeled:
1. **`### COMPLETE MATHEMATICAL PROOF & NOVELTY AUDIT`** — Exact theorem statement(s), complete rigorous proof (zero gaps, zero handwaving), honest prior-art / novelty check (distinguish genuinely new solves/records/theorems from known results; include explicit negative controls showing every hypothesis is sharp!).
2. **`### EXACT PYTHON ORACLE (3x R4 VERIFIED)`** — Run your exact-$\mathbb{Q}$ (`fractions.Fraction` / `int` / `math.isqrt` ONLY — ZERO `float`s, ZERO bare `assert`s!) verification script INSIDE your container across all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) including `>= 5` negative controls that MUST be rejected! Paste the exact runnable script in a ```python block AND the exact verified stdout!
3. **`### PURE-INIT LEAN 4.36.0 FORMALIZATION (ZERO MATHLIB, ZERO SORRY)`** — Write a complete, self-contained **Pure-Init Lean 4.36.0** module (using ONLY core `Init` — NO `import Mathlib`, NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, only standard `Nat`/`Int`/`List`/`Fin`/decidable or constructive proofs!) inside a ```lean block so our local Lean `v4.36.0` kernel compiles and `leanchecker -v` verifies it in seconds! Double-check every Lean 4.36 syntax detail (`omega`, `decide`, `simp`, exact type annotations, zero missing imports!).
4. **`### HEADLINER JSON ENTRY`** — A JSON object matching `{ "category": "settled" | "theorems", "title": "...", "tex": "...", "text": "...", "evidence": "..." }` written in crisp British-English scientific prose (direct, dense causal connections, honest about scope, ZERO hype, ZERO internal IDs or model names).

Aim HIGH: deliver **>= 1–2 genuinely NEW, COMPLETELY SETTLED problems or ORIGINAL THEOREMS** — NOT toy warmups, NOT textbook lemmas! Verify EVERY calculation in `python3` before outputting!
