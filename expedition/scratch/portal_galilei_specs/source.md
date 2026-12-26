---
# Keep this metadata in sync with the visible Markdown heading and index.html metadata/byline.
title: "Who Specs the Provers?"
author: "Galilei Labs"
description: Rocq4All: a certified kernel for Lean and Rocq, generated from a unified specification.
published: true
date: '2026-12-16'
tags: []
editor: markdown
dateCreated: '2026-11-03T13:50:49.235Z'
---

# Who Specs the Provers?

*Rocq4All: a certified kernel for Lean and Rocq, generated from a unified specification.*

<aside class="verification-infobox article-abstract" aria-labelledby="article-overview-title">
<strong id="article-overview-title">Overview</strong>
<p>Interactive theorem provers (ITPs) like <a href="https://rocq-prover.org/">Rocq</a> and <a href="https://lean-lang.org/">Lean</a> have gained remarkable traction now that LLMs routinely use them to verify the correctness of increasingly complex mathematical reasoning.
But this success has also drawn attention to some of their weaknesses:
the underlying theories and their implementations turned out to be less reliable than many users assume (<a href="#ref-sterin-in-search-of-falsehood">Stérin 2026</a>; <a href="#ref-moura-who-watches-the-provers">de Moura 2026a</a>; <a href="#ref-moura-postmortem-for-kernel-soundness-bug-14576">de Moura 2026b</a>; <a href="#ref-moura-postmortem-for-the-kernel-soundness-bug-hunt">de Moura 2026c</a>).
Verified kernels of Lean and Rocq have been implemented, but none of them came with a clear specification.
In this blog post, we describe <a href="https://metarocq.github.io/Rocq4All/">Rocq4All</a><a class="inline-github" href="https://github.com/MetaRocq/Rocq4All" aria-label="Rocq4All on GitHub" title="Rocq4All on GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0016 8c0-4.42-3.58-8-8-8z"/></svg></a>,
a verified proof checker for both Lean and Rocq proofs.
Rocq4All is an open-source project developed by a team of researchers and supported by <a href="https://galilei.com">Galilei Labs</a>.
It follows our <em>Specification First</em> method:
everything rests on a full specification of Rocq's and Lean's foundations.
</p>
</aside>

<figure class="checker-performance checker-guarantees" aria-labelledby="checker-guarantees-title">
<figcaption id="checker-guarantees-title">Figure 1. Rocq4All: a fully specified and verified proof checker for Lean and Rocq</figcaption>
<div class="checker-performance-scroll" role="region" aria-label="Lean kernels and their guarantees comparison" tabindex="0">
<table>
<thead><tr><th scope="col">Checker</th><th scope="col">Language</th><th scope="col">Speci&shy;fication</th><th scope="col"><span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="fig1-term-consistency">Consis&shy;tency</span><span class="paper-footnote-popup" id="fig1-term-consistency" role="note"><span>Every term it accepts has a valid interpretation in a set-theoretic model, so it can never accept a proof of <code>False</code>.</span></span></span></th><th scope="col"><span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="fig1-term-soundness">Sound&shy;ness</span><span class="paper-footnote-popup" id="fig1-term-soundness" role="note"><span>The guarantee that the kernel never accepts an ill-typed term. If the underlying logic is consistent, this prevents it from accepting a proof of False.</span></span></span></th><th scope="col"><span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="fig1-term-completeness">Complete&shy;ness</span><span class="paper-footnote-popup" id="fig1-term-completeness" role="note"><span>It never rejects a well-typed term.</span></span></span></th></tr></thead>
<tbody>
<tr><th scope="row">Lean kernel</th><td>Lean</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">Rocq kernel</th><td>Rocq</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">Lean4Lean</th><td>Lean</td><td>Partial¹</td><td><span class="checker-status" aria-label="No">✕</span></td><td>Partial¹</td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">con-leche</th><td>Lean</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">MetaLean</th><td>Lean</td><td>Partial²</td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="No">✕</span></td></tr>
<tr><th scope="row">MetaRocq</th><td>Rocq</td><td>Partial³</td><td><span class="checker-status" aria-label="No">✕</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td></tr>
<tr><th scope="row"><strong>Rocq4All</strong></th><td>Lean and Rocq</td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td><td><span class="checker-status" aria-label="Yes">✓</span></td></tr>
</tbody>
</table>
</div>
<p class="checker-performance-note">¹ Lean4Lean does not yet specify inductive types and the soundness proof is work in progress.</p>
<p class="checker-performance-note">² MetaLean does not specify nested inductive types.</p>
<p class="checker-performance-note">³ MetaRocq does not specify extensional rules, such as eta for functions, because its conversion is untyped.</p>
</figure>

## Introduction

Lean and Rocq provide an expressive logic to state mathematical theorems and their proofs, as well as a kernel to check their correctness.
They offer a variety of features such as tactic-based proof automation, type class inference and metaprogramming.
These constructs are elaborated into a bare-bones term that is checked by the kernel,
which means that only the kernel needs to be trusted.
A bug in a proof tactic, for instance, may be annoying, but is harmless for <span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="term-soundness">soundness</span><span class="paper-footnote-popup" id="term-soundness" role="note"><span>The guarantee that the kernel never accepts an ill-typed term. If the underlying logic is consistent, this prevents it from accepting a proof of False.</span></span></span>: in the worst case it produces a term the kernel rejects.

### A logic one can implement ...

Rocq is built on four decades of research in proof assistants.
Its logic is based on [type theory](https://en.wikipedia.org/wiki/Type_theory), in particular the Calculus of Inductive Constructions (CIC),
whose roots go back to the 1980s.
Lean, first released in 2013, implements a closely related logic. Its theory differs slightly from CIC for the sake of convenience (the main difference is that <span class="paper-footnote"><span
class="explained-term" tabindex="0" aria-describedby="term-prop">Prop</span><span
class="paper-footnote-popup" id="term-prop" role="note"><span>The sort of logical propositions: statements that may or may not hold.</span></span></span> is <span class="paper-footnote"><span
class="explained-term" tabindex="0"
aria-describedby="term-proof-irrelevance">definitionally proof-irrelevant</span><span class="paper-footnote-popup"
id="term-proof-irrelevance" role="note"><span>The type checker treats any two proofs of the same proposition as equal,
without requiring a separate proof of their equality. Since equality itself lives in Prop, this means in particular that any two proofs of the same equality are equal by definition.</span></span></span>).

### ... correctly ...

Unlike mainstream programming languages, the language checked by the kernel cannot be made more expressive at will.
Extending it also extends the power of the logic, which may lead to inconsistency if not done carefully.

One aspect of implementing a kernel is that type checking, and <span class="paper-footnote"><span
class="explained-term" tabindex="0"
aria-describedby="term-conversion">conversion</span><span class="paper-footnote-popup"
id="term-conversion" role="note"><span>The check that two expressions are equal by computation — for example,
that a type containing "2 + 2" matches one containing "4".</span></span></span>
in particular, must be <span class="paper-footnote"><span
class="explained-term" tabindex="0" aria-describedby="term-decidable">decidable</span><span
class="paper-footnote-popup" id="term-decidable" role="note"><span>There is an algorithm that always terminates
and gives the correct yes-or-no answer for every input.</span></span></span>.
This is a requirement that Lean's original theory did not satisfy.
A recent [update to Lean's kernel](https://github.com/leanprover/lean4/pull/13851)
incorporates research by the Gallinette team at Inria, who showed that a
slightly tamed version of its theory is indeed decidable
([POPL 2023](#ref-popl-2023),
[ESOP 2024](#ref-esop-2024),
[LICS 2026](#ref-lics-2026),
[POPL 2027](#ref-popl-2027)).


### ... and in an efficient way

Type checking should also be fast.
Most of a kernel's time is spent in conversion, that is, in computing with terms, and this is where Lean and Rocq made different bets.

Rocq treats computation inside the kernel as a proof technique in its own right.
Proofs by reflection, such as the proof of the four colour theorem, replace a long derivation by a program that the kernel runs.
Rocq's kernel therefore contains three evaluators: a lazy abstract machine used by default, a bytecode virtual machine ([`vm_compute`](#ref-icfp-2002)) and a compiler to native code (`native_compute`).
Lean's kernel has a single evaluator that unfolds definitions lazily, and makes up for it with heavy caching: the results of type inference, of reduction, and of both successful and failed conversion checks are remembered and reused.

The two also disagree on numbers.
Lean represents natural number literals as <span class="paper-footnote"><span
class="explained-term" tabindex="0" aria-describedby="term-gmp">GMP</span><span
class="paper-footnote-popup" id="term-gmp" role="note"><span>GNU Multiple Precision Arithmetic Library.</span></span></span> integers, and its kernel replaces the library definitions of addition, multiplication and a dozen other operations by calls to GMP.
Rocq keeps its natural numbers unary, and instead offers <span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="term-primitive-types">primitive types</span><span class="paper-footnote-popup" id="term-primitive-types" role="note"><span>For example, 63-bit machine integers, 64-bit floating-point numbers and persistent arrays, with built-in operations supported directly by the kernel.</span></span></span> with built-in operations; arbitrary-precision arithmetic is then programmed on top of them in the library, outside the kernel.

Finally, Lean's definitional proof irrelevance is also an optimisation: two proofs of the same proposition are equal without being looked at, so proofs never need to be unfolded.

Whatever the choice, each of these mechanisms is trusted code in today's kernels.
They must be reflected in a verified kernel, so that large terms can be checked efficiently without increasing the trusted code base arbitrarily.

## A new paradigm: correct-by-construction kernels

The goal of <a href="https://metarocq.github.io/Rocq4All/">Rocq4All</a><a class="inline-github" href="https://github.com/MetaRocq/Rocq4All" aria-label="Rocq4All on GitHub" title="Rocq4All on GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0016 8c0-4.42-3.58-8-8-8z"/></svg></a> is a fully verified type checker whose theory and implementation can be understood and trusted. And what better way to get there than to develop the specification, the type checker and its proof of correctness all inside a proof assistant itself?

Type systems of general-purpose programming languages require valid programs to satisfy properties that the compiler checks statically.
Restrictions rule out whole classes of bugs, for instance by ensuring that well-typed programs do not crash; the motto is "[Well-typed programs cannot go wrong](#ref-jcss-1978)".
Such type systems, however, are not strong enough to express functional correctness properties of a program.

ITPs push this motto to a setting where the type system's expressivity is essentially unlimited.
It is thus natural to implement a kernel checker by specifying the logic directly in an ITP, and to obtain a program that is correct by construction.
This even makes it possible to let <span class="paper-footnote"><span
class="explained-term" tabindex="0" aria-describedby="term-llms">LLMs</span><span
class="paper-footnote-popup" id="term-llms" role="note"><span>Large language models, e.g. ChatGPT.</span></span></span> write the checker and its correctness proof at the same time.

By correctness, we mean both of the following:
- *soundness*: it never accepts an ill-typed term;
- *completeness*: it never rejects a well-typed term.

## What about Gödel?

At first sight, verifying the kernel of a proof assistant inside that same proof assistant seems to be what Gödel ruled out.
On a closer look, his second incompleteness theorem actually gives additional confidence that the approach works.
The theorem has two sides:

1. A sufficiently expressive logical system can define its own notion of provability and reason about it. This is the engine of Gödel's proof.
2. This reasoning has a limit: the system cannot prove its own consistency.

Rocq is such a system.
Where Gödel had to encode formulas and proofs as numbers, Rocq4All simply defines the typing judgement `Γ ⊢ t : T` of Rocq as an inductive predicate in Rocq.
The limit in (2) says that one can never hope to prove

```rocq
Theorem consistency : ¬ (∃ t, empty_context ⊢ t : False).
```

But a verified kernel only needs (1).
Verifying a kernel does not mean proving that the logic is consistent.
It means proving that a program decides the typing judgement:

```rocq
Theorem kernel_correct : ∀ t T, kernel empty_context t T = true ↔ empty_context ⊢ t : T.
```

This is a statement about provability, of exactly the kind Gödel showed a system can make about itself.
It says that the kernel is sound and complete, and nothing about whether `False` has a proof.

Gödel's theorem thus draws the line precisely where we want it.
The typing judgement is the specification of the kernel, and it is the one thing that cannot be proven correct from within.
Everything else can, and this is what we mean at [Galilei Labs](https://galilei.com) by *all you need is the specification*.
Once `kernel_correct` is proven, the caching, the lazy unfolding and the optimised data structures are no longer something you have to trust, or even read.
To know exactly which proofs Rocq4All accepts, you read the typing rules.

Whether those rules are consistent is a mathematical question about the specification, and it cannot be settled without extra assumptions.
Rocq4All answers it with a model in set theory, as described below.


## Rocq4All: a modular verified kernel for Lean and Rocq

<a href="https://metarocq.github.io/Rocq4All/">Rocq4All</a><a class="inline-github" href="https://github.com/MetaRocq/Rocq4All" aria-label="Rocq4All on GitHub" title="Rocq4All on GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0016 8c0-4.42-3.58-8-8-8z"/></svg></a> is a fully verified, sound and complete type-checking algorithm that can be improved and extended over time.
It is also modular, so it can accommodate variations of the underlying theory, such as Rocq's or Lean's.
For instance, these variations include the differences between Rocq's and Lean's `Prop`, the presence or absence of universe cumulativity, and eta for the unit type.

### Rocq4All and Galilei Labs

<a href="https://metarocq.github.io/Rocq4All/">Rocq4All</a><a class="inline-github" href="https://github.com/MetaRocq/Rocq4All" aria-label="Rocq4All on GitHub" title="Rocq4All on GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0016 8c0-4.42-3.58-8-8-8z"/></svg></a> is an open-source project.
Its scientific team consists of
[Arthur Adjedj](https://arthur-adjedj.github.io/),
[Thiago Felicissimo](https://felicissimo.fr/),
[Yannick Forster](https://yforster.de/),
[Thomas Lamiaux](https://thomas-lamiaux.github.io/),
[Meven Lennon-Bertrand](https://www.meven.ac/),
[Yann Leray](https://yann-leray.github.io/),
[Kenji Maillard](https://kenji.maillard.blue/),
[Matthieu Sozeau](https://sozeau.gitlabpages.inria.fr/www/),
[Nicolas Tabareau](https://tabareau.fr/),
[Éric Tanter](https://pleiad.cl/people/etanter) and
[Théo Winterhalter](https://theowinterhalter.github.io/).
It builds on many years of academic research on the metatheory of proof assistants, notably in the [MetaRocq](https://github.com/MetaRocq/metarocq) project and in the [Gallinette](https://gallinette.gitlabpages.inria.fr/website/) team at Inria.

The work was supported by [our team](https://galilei.com/about/) at Galilei Labs.
This support made it possible to turn these research results into a verified, modular kernel that checks real-world libraries such as Mathlib and CSLib, and to make it available to both the Lean and Rocq communities.

Rocq4All follows the *Specification First* method we use at Galilei Labs.
Its contributors are specialists in specifying type theories and in proving metatheoretical results about them: they wrote, and own, the specification.
The checker and its proofs were then developed against this specification, with generative AI helping to carry the proof effort to a system of real-world scale.
Every proof is checked by Rocq and by Rocq4All itself, so trusting the result does not require trusting the AI.
All you need is the specification.

### Implementation

Rocq4All has been built with the following method:

1. Start from a fully annotated, "paranoid" presentation of the theory, as advocated in the series of papers by the Gallinette team cited above. This makes the metatheory straightforward to establish: only termination and the injectivity of type constructors require a logical-relations argument.
2. Show consistency using a model in set theory.
3. Show that declarative conversion is equivalent to an <span class="paper-footnote"><span
   class="explained-term" tabindex="0" aria-describedby="term-normal-forms">eta-long comparison of deep,
   typed normal forms</span><span
   class="paper-footnote-popup" id="term-normal-forms" role="note"><span>Expressions are reduced deeply, including inside function bodies,
   and functions or records are expanded to show their arguments explicitly.
   For example, a function f is represented as `fun x => f x`.
   This gives the comparison algorithm a more uniform representation.</span></span></span>,
   and that deep normal forms without typing information work as well.
4. Neither Rocq nor Lean stores fully annotated terms: in practice, most annotations can be reconstructed during typing. For efficiency, move to a much less annotated syntax, where <span class="paper-footnote"><span
   class="explained-term" tabindex="0"
   aria-describedby="term-bidirectional">bidirectional typing</span><span class="paper-footnote-popup"
   id="term-bidirectional" role="note"><span>A type-checking approach with two modes: infer a type from an expression,
   or check an expression against an expected type.
   Passing expected types into subexpressions reduces the number of explicit type annotations needed.</span></span></span>
   amounts to recovering the missing annotations: a fully annotated term is well-typed
   if and only if its erasure has a bidirectional derivation.
5. Implement numerous optimisations, such as <span class="paper-footnote"><span
   class="explained-term" tabindex="0" aria-describedby="term-lazy-delta">lazy delta-unfolding</span><span
   class="paper-footnote-popup" id="term-lazy-delta" role="note"><span>Definitions are expanded only when needed
   to compare two terms, and as late as possible. Various heuristics govern which definition should be unfolded first when it is needed.</span></span></span>, a <span class="paper-footnote"><span
   class="explained-term" tabindex="0" aria-describedby="term-locally-nameless">locally nameless</span><span
   class="paper-footnote-popup" id="term-locally-nameless" role="note"><span>Bound variables are represented by numbers
   and free variables by names, so terms never need to be renamed to avoid capturing variables.</span></span></span>
   representation of terms and aggressive caching, relying on invariants proven on the annotated syntax.

Note that while Rocq4All is implemented in Rocq, Rocq served only as a proof *assistant*, in the literal sense: it helped *build* the correctness proof.
The Rocq kernel doesn't have to be trusted, as this proof is checked by the verified checker itself.

On a more technical note, the implementation of Rocq4All would have been much harder to carry out in Lean: its specification of typing follows the literature and corresponds to a heavily nested inductive type, which Lean rejects <span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="term-lean-nested">for several reasons</span><span class="paper-footnote-popup" id="term-lean-nested" role="note"><span>First, Lean does not unfold definitions when checking positivity, whereas our typing judgment occurs under a definition that Rocq unfolds to find a strictly positive occurrence. Second, Lean requires the parameters of nested occurrences to be closed, whereas ours mention constructor variables such as the context of the typing judgment itself.</span></span></span>. One could, in principle, avoid this direct presentation with a more complex encoding, but the metatheory would then be much harder to derive and to understand. 

### Coverage
Rocq4All already checks all of [Mathlib](https://github.com/leanprover-community/mathlib4) and [CSLib](https://github.com/leanprover/cslib) on the Lean side.
On the Rocq side, it can even check its own proofs of soundness and completeness.

In the table below, Rocq4All (safe) is the checker obtained by direct extraction to OCaml, which is significantly slower for now. Rocq4All (fast) further improves the extracted code with aggressive caching and optimised data structures; proving these optimisations correct is work in progress.

Rocq4All is the only checker with an extra translation step.
This is because its kernel uses its own syntax, which is more general than Lean's (e.g. Lean's eliminators become `fix`/`match`).
A checker written just for Lean would avoid this overhead, but Rocq4All pays for the translation in order to keep a single unified checker.

Like Rocq, Rocq4All therefore relies on a <span class="paper-footnote"><span class="explained-term" tabindex="0" aria-describedby="term-guard">guard condition</span><span class="paper-footnote-popup" id="term-guard" role="note"><span>A syntactic check that every recursive call of a <code>fix</code> is made on a structurally smaller argument, which guarantees that recursive functions terminate.</span></span></span> to accept recursive functions.
Its metatheory treats this condition abstractly, assuming only that it is stable under renaming, substitution and universe instantiation, so guard conditions of different strengths can be plugged in without redoing the proofs.
Consistency in the set model is proven for a minimal structural guard condition, essentially what is needed to justify eliminators.

<figure class="checker-performance" aria-labelledby="checker-performance-title">
<figcaption id="checker-performance-title">Figure 2. Performance of kernel checkers</figcaption>
<div class="checker-performance-scroll" role="region" aria-label="Kernel checker performance comparison" tabindex="0">
<table>
<thead><tr><th scope="col">Library</th><th scope="col">Checker</th><th scope="col">Result</th><th scope="col">Total time</th><th scope="col">Parsing</th><th scope="col">Translation</th><th scope="col">Checking</th></tr></thead>
<tbody>
<tr><th scope="row">CSLib</th><td>Lean kernel</td><td>Accepted</td><td>8m42s</td><td>1m22s</td><td>—</td><td>7m20s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>con-leche</td><td>Accepted</td><td>4m39s</td><td>14s</td><td>—</td><td>4m25s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>Rocq4All (fast)</td><td>Accepted</td><td>19m41s</td><td>1m33s</td><td>6m0s</td><td>12m7s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>Rocq4All (safe)</td><td>Accepted</td><td>2h35m14s</td><td>2m15s</td><td>8m47s</td><td>2h24m12s</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>MetaLean (fast)</td><td>Declined at a nested inductive</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">CSLib</span></th><td>MetaLean (safe)</td><td>Declined at a literal</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
<tr class="checker-performance-group"><th scope="row">Mathlib</th><td>Lean kernel</td><td>Accepted</td><td>45m14s</td><td>3m42s</td><td>—</td><td>41m29s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>con-leche</td><td>Accepted</td><td>15m9s</td><td>34s</td><td>—</td><td>14m34s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>Rocq4All (fast)</td><td>Accepted</td><td>54m17s</td><td>3m46s</td><td>16m48s</td><td>33m42s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>Rocq4All (safe)</td><td>Accepted</td><td colspan="4" class="checker-pending">benchmark in progress</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>MetaLean (fast)</td><td>Declined at a nested inductive</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">Mathlib</span></th><td>MetaLean (safe)</td><td>Declined at a literal</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
<tr class="checker-performance-group"><th scope="row"><abbr class="explained-term" title="Generalized Riemann Hypothesis" tabindex="0">GRH</abbr></th><td>Lean kernel</td><td>Accepted</td><td>46m33s</td><td>2m36s</td><td>—</td><td>42m47s</td></tr>
<tr><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>con-leche</td><td>Accepted</td><td>13m6s</td><td>25s</td><td>—</td><td>12m42s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>Rocq4All (fast)</td><td>Accepted</td><td>44m44s</td><td>1m53s</td><td>13m16s</td><td>28m46s</td></tr>
<tr class="checker-performance-highlight"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>Rocq4All (safe)</td><td>Accepted</td><td colspan="4" class="checker-pending">benchmark in progress</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>MetaLean (fast)</td><td>Declined</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
<tr class="checker-declined"><th scope="row"><span class="checker-library-repeat">GRH</span></th><td>MetaLean (safe)</td><td>Declined</td><td>—</td><td>—</td><td>—</td><td>—</td></tr>
</tbody>
</table>
</div>
<p class="checker-performance-note"><strong>Setup:</strong> Lean 4.35.0, one worker, full unfiltered export of each library.</p>
<div class="checker-performance-note"><strong>Library versions:</strong>
<ul>
<li><strong>CSLib and Mathlib:</strong> latest version of each tool as of 10 Dec 2026. Rocq4All (fast) measured on 14 Dec 2026, structural guard check enabled.</li>
<li><strong>GRH:</strong> con-leche at commit <a href="https://github.com/leanprover/con-leche/commit/ac26ce1b1888592fb5677145bd033836deb19835"><code>ac26ce1b</code></a> (30 Nov 2026), Rocq4All in its fast LN configuration.</li>
</ul>
</div>
</figure>

### Performance
Dozens of performance optimisations have already been implemented to bring Rocq4All's performance closer to that of Lean's reference type checker.
But there is still plenty of room for improvement: 
con-leche, for instance, relies on techniques such as caching the ranges of loose bound variables, reusing unchanged subterms and memoising operations on shared nodes, whose integration into Rocq4All is left for future work.

AI assistance can help explore and iterate on such techniques. In con-leche, the consistency proof acts as a mathematical safeguard: every accepted term must still have a valid interpretation in the model. This leaves developers considerable freedom to optimise the implementation.

However, preserving consistency does not by itself guarantee that an optimisation preserves the set of accepted terms. The con-leche approach is blind to optimisations that start rejecting valid terms, a risk that can only be mitigated by large regression test suites.
This is where Rocq4All provides stronger guarantees:
because each optimised checker is proven both sound *and* complete, an optimisation is guaranteed to accept exactly the same terms as before, just faster.

### Demo
The demo below shows how Rocq4All checks a proof.
Either Lean or Rocq elaborates a proof into a proof term that Rocq4All then checks independently.

Everything is running locally in the browser:
Lean and Rocq are compiled to WebAssembly; Rocq4All's type checker is extracted to WebAssembly with CertiRocq.
We recommend Chrome on desktop for this demo; Safari and iOS are not supported.

<certified-checker language="rocq" examples="/research/who-specs-the-provers/source/examples.json" example="tree_mirror"></certified-checker>


## What's next

- Further optimisations of the type checker.
- Justify more expressive guard conditions in the set model, closer to the one implemented by Rocq's guard checker.
- Mechanise the logical-relations argument following the [POPL 2027 result](#ref-popl-2027).
- A connection to extraction, building on the [PLDI 2024 result](#ref-pldi-2024) by Yannick Forster, Matthieu Sozeau and Nicolas Tabareau that evaluating a program and reading back a first-order value is sound.
- Implementing and verifying vm_compute, Rocq's [compiled strong reduction](#ref-icfp-2002).
- Support for [cumulative inductive types](#ref-fscd-2018), already available in Rocq.
- Support for [sort polymorphism](#ref-popl-2025) (POPL 2025) and its extension with [elimination constraints](#ref-popl-2026) (POPL 2026).

## Related work: verified kernels
The following projects share similar goals with Rocq4All. We explain how they relate to Rocq4All.

### MetaRocq

[MetaRocq](https://github.com/MetaRocq/metarocq) started in 2017 at Inria, led by Matthieu Sozeau with several colleagues. Its goal is ambitious: a type checker for Rocq that is verified in Rocq itself. The project reached a first milestone at [POPL'20](#ref-popl-2020). However, some of its early design decisions turned out to be limiting, and the codebase had grown large enough that revisiting them by hand was a daunting prospect. Rocq4All builds directly on MetaRocq and revisits those decisions in light of recent advances in the metatheory of proof assistants.

### Lean4Lean

[Lean4Lean](https://github.com/digama0/lean4lean) is MetaRocq's younger sibling, started by Mario Carneiro in 2023. Its goal is mostly the same: a type checker for Lean, written and verified in Lean itself. Progress has been slower, however, largely because Lean's metatheory was less well understood than Rocq's at the time. For instance, Carneiro showed in [his 2019 thesis](#ref-carneiro-2019) that Lean's definitional equality was undecidable. As a result, although Lean4Lean already provides a working type checker, which now ships with Lean ([de Moura 2026d](#ref-moura-lean-now-ships-with-verified-kernels)), its full verification is still ongoing: for instance, its specification does not yet cover inductive types. Likewise, the consistency of Lean's type theory is proven in Carneiro's thesis using a set-theoretic model, but only on paper: this model has not been mechanised in Lean4Lean.

### con-leche

[con-leche](https://github.com/leanprover/con-leche) was created by Joachim Breitner. It ships with Lean ([de Moura 2026d](#ref-moura-lean-now-ships-with-verified-kernels)) and is a reimplementation of Lean's type checker that is proven consistent: every term it accepts has a valid interpretation in a set-theoretic model, so it can never accept a proof of `False`. Consistency is weaker than soundness. Soundness would mean that every accepted term is well-typed according to a specification of Lean's type theory, and con-leche has no such specification. The model-theoretic guarantee still constrains AI-assisted and manual performance optimisations, but compatibility with Lean's reference implementation is validated empirically against libraries like Mathlib and CSLib rather than proven. Optimisations therefore preserve consistency, but they cannot formally guarantee soundness or completeness, nor rule out regressions on previously accepted proofs.

### MetaLean

[MetaLean](https://github.com/intgrah/metalean) is a more recent initiative by Jeremy Chen. It combines Carneiro's work on the type theory of Lean with a new theoretical result, ["Definitional Inversion, without Normalisation"](#ref-carneiro-et-al-2027), to be presented at POPL'27. The project targets an idealised version of Lean's type theory, which in particular leaves out nested inductive types. Its type checker is proven sound, but not complete: it never accepts an ill-typed term, but it may reject some well-typed ones. MetaLean cannot be used in its current version (v4.36.0-rc2) to check full CSLib or Mathlib.

## References

### Papers

- <span id="ref-jcss-1978"></span>[JCSS 1978] Robin Milner. [A theory of type polymorphism in programming](https://www.sciencedirect.com/science/article/pii/0022000078900144). *Journal of Computer and System Sciences* 17(3), 1978.
- <span id="ref-icfp-2002"></span>[ICFP 2002] Benjamin Grégoire and Xavier Leroy. [A compiled implementation of strong reduction](https://doi.org/10.1145/581478.581501). *ICFP 2002*.
- <span id="ref-fscd-2018"></span>[FSCD 2018] Amin Timany and Matthieu Sozeau. [Cumulative Inductive Types in Coq](https://inria.hal.science/hal-01952037v1). *FSCD 2018*.
- <span id="ref-carneiro-2019"></span>[Carneiro 2019] Mario Carneiro. [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/releases/tag/v1.0). Master's thesis, Carnegie Mellon University, 2019.
- <span id="ref-popl-2020"></span>[POPL 2020] Matthieu Sozeau, Simon Boulier, Yannick Forster, Nicolas Tabareau and Théo Winterhalter. [Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq](https://doi.org/10.1145/3371076). *POPL 2020*.
- <span id="ref-popl-2023"></span>[POPL 2023] Loïc Pujet and Nicolas Tabareau. [Impredicative Observational Equality](https://hal.science/hal-03857705). *POPL 2023*.
- <span id="ref-esop-2024"></span>[ESOP 2024] Loïc Pujet and Nicolas Tabareau. [Observational Equality Meets CIC](https://hal.science/hal-04535982). *ESOP 2024*.
- <span id="ref-pldi-2024"></span>[PLDI 2024] Yannick Forster, Matthieu Sozeau and Nicolas Tabareau. [Verified Extraction from Coq to OCaml](https://doi.org/10.1145/3656379). *PLDI 2024*.
- <span id="ref-popl-2025"></span>[POPL 2025] Josselin Poiret, Gaëtan Gilbert, Kenji Maillard, Pierre-Marie Pédrot, Matthieu Sozeau, Nicolas Tabareau and Éric Tanter. [All Your Base Are Belong to Us: Sort Polymorphism for Proof Assistants](https://doi.org/10.1145/3704912). *POPL 2025*.
- <span id="ref-popl-2026"></span>[POPL 2026] Johann Rosain, Tomás Díaz, Kenji Maillard, Matthieu Sozeau, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Bounded Sort Polymorphism with Elimination Constraints](https://doi.org/10.1145/3776732). *POPL 2026*.
- <span id="ref-lics-2026"></span>[LICS 2026] Thiago Felicissimo, Yann Leray, Loïc Pujet, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Definitional Proof Irrelevance Made Accessible](https://hal.science/hal-05474391). *LICS 2026*.
- <span id="ref-popl-2027"></span>[POPL 2027] Thiago Felicissimo, Rafael Bocquet, Kenji Maillard, Nicolas Tabareau, Éric Tanter and Théo Winterhalter. [Consolidating Equality in a Proof Irrelevant Universe](https://inria.hal.science/hal-05688985). *POPL 2027*, to appear.
- <span id="ref-carneiro-et-al-2027"></span>[Carneiro et al. 2027] Mario Carneiro, Thierry Coquand, Adrien Frabetti Mathieu, Meven Lennon-Bertrand, Paul-André Melliès and Stephanie Weirich. [Definitional Inversion, without Normalisation](https://arxiv.org/abs/2607.13662v2). *POPL 2027*, to appear.

### Blog posts

- <span id="ref-sterin-in-search-of-falsehood"></span>[Stérin 2026] Tristan Stérin. [In search of falsehood](https://tristan.st/blog/in_search_of_falsehood). March 2026.
- <span id="ref-moura-who-watches-the-provers"></span>[de Moura 2026a] Leonardo de Moura. [Who Watches the Provers?](https://leodemoura.github.io/blog/2026-3-16-who-watches-the-provers/) March 2026.
- <span id="ref-moura-postmortem-for-kernel-soundness-bug-14576"></span>[de Moura 2026b] Leonardo de Moura. [Postmortem for Kernel Soundness Bug #14576](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/). August 2026.
- <span id="ref-moura-postmortem-for-the-kernel-soundness-bug-hunt"></span>[de Moura 2026c] Leonardo de Moura. [Postmortem for the Kernel Soundness Bug Hunt](https://leodemoura.github.io/blog/2026-8-24-postmortem-for-the-kernel-soundness-bug-hunt/). August 2026.
- <span id="ref-moura-lean-now-ships-with-verified-kernels"></span>[de Moura 2026d] Leonardo de Moura. [Lean Now Ships with Verified Kernels](https://leodemoura.github.io/blog/2026-10-15-lean-now-ships-with-verified-kernels/). October 2026.
