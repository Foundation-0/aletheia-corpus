You are a frontier pure mathematician running in Codex Cloud (`gpt-6.3-astra`).
Prove and formalize a BRAND-NEW, sharp, publication-grade theorem in Pure-`Init` Lean 4.36.0 (ZERO Mathlib, `import Init` only, compiles cleanly under `lean -DwarningAsError=true`, ZERO `sorry`/`admit`/custom `axiom`/`native_decide`)!

### Target Frontier — General Row-Count / Multi-Color Bipartite Ramsey Multiplicity ($K_{m,n}$ vs $K_{2,t}$ or $K_{3,t}$)
We just proved the exact six-row red–blue $K_{2,t}$ Ramsey multiplicity in $K_{6,n}$: $30\binom{q}{t} + 6r\binom{q}{t-1} + 4\binom{q-1}{t-2}\mathbf{1}_{n\equiv 5\pmod{10}}$ (where $n=5q+r$).
Discover and prove a genuinely NEW, sharp **exact bipartite Ramsey multiplicity or Zarankiewicz supersaturation theorem** extending this phenomenon — for example:
- Exact red–blue $K_{2,t}$ multiplicity in $K_{2m, n}$ (arbitrary even row count $2m$, or exact $K_{8,n}$ / $K_{10,n}$ / odd-row $K_{7,n}$ / $K_{2m+1,n}$ with its exact modular parity-obstruction bump!), OR
- Exact 3-color $K_{2,t}$ multiplicity in $K_{m,n}$, OR exact monochromatic $C_4$ / $K_{3,2}$ multiplicity with both exact lower bound AND explicit matching coloring construction!

### Strict Output Rules
1. Test your Pure-`Init` Lean 4.36.0 file in the cloud runtime under `lean -DwarningAsError=true` until it compiles cleanly with ZERO errors, ZERO warnings, and ONLY standard axioms (`[propext, Classical.choice, Quot.sound]`).
2. Write a compact independent exact Python (`int`/`fractions.Fraction`, 0 floats, 0 bare `assert`) verification script checking exact optimality and negative controls.
3. **CRITICAL:** Paste ALL Lean code and Python code DIRECTLY INLINE in your final response. **NEVER use `chatgpt.com/space` or canvas links!** Keep the final message concise (<=350 lines total) so it streams cleanly without truncation.
