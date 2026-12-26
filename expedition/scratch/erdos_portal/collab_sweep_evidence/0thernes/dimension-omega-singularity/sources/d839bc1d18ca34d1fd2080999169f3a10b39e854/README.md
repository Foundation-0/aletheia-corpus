# DIMENSION Omega (`dimension-omega-singularity`)

[![CI](https://github.com/0thernes/dimension-omega-singularity/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/dimension-omega-singularity/actions/workflows/ci.yml)

Browser-based WebGL2 and WebAudio 6-DOF non-Euclidean mathematical manifold and artificial-life visualization workbench (`v5.4.0`) documenting and coupling 3,000 parameterized real-time simulation mechanisms across 60 domains.

- **Live Demo (GitHub Pages):** <https://0thernes.github.io/dimension-omega-singularity/>
- **Author:** Alexander Stephen Donahue (Independent Researcher, 0thernes, Spokane, WA, USA) — ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Status:** Active experimental research visualization (`v5.4.0`)

> **Real-vs-Metaphor Boundary:** Biological, neurological, consciousness-indicator, and quantum-inspired terms in this repository refer strictly to classical floating-point JavaScript/WebGL2 mathematical operators and diagnostic UI indicators. This software does **not** claim sentience, consciousness, biological life, artificial general intelligence, or physical quantum speedup. See [`LIMITATIONS.md`](LIMITATIONS.md).

## Quickstart

Zero build step is required. From a clean clone:

```bash
git clone https://github.com/0thernes/dimension-omega-singularity.git
cd dimension-omega-singularity
python3 -m http.server 8080
```

Open <http://127.0.0.1:8080/index.html> in a WebGL2-capable browser (Chrome, Edge, Firefox, or Safari).
Alternate entry points:
- `index.html` (and byte-identical `quantum_neural_manifold_3d.html`): Primary DIMENSION Omega v5.4 OMEGA-3000 3D interactive workbench.
- `studio.html`: Companion generative manifold synthesizer (`Autumn of the Shattered Manifold`).

## Verification & Automated Checks

Verify inline JavaScript syntax, HTML structure, and mirror parity from a clean clone using Node.js 20+:

```bash
node scripts/verify.mjs
```

See [`CLAIMS.md`](CLAIMS.md) for the scoped claims ledger and [`REPLICATION.md`](REPLICATION.md) for clean-clone verification steps.

## Documentation & Catalog Reports

- [`TSOTCHKE_1000_BIOLOGIC_SUBSTRATES_REPORT.md`](TSOTCHKE_1000_BIOLOGIC_SUBSTRATES_REPORT.md) — Domains D01–D20 (`#0001`–`#1000`)
- [`SUPER_INTELLIGENCE_1000_HIGH_WEIRDNESS_REPORT.md`](SUPER_INTELLIGENCE_1000_HIGH_WEIRDNESS_REPORT.md) — Domains D21–D40 (`#1001`–`#2000`)
- [`ALIFE_CONSCIOUSNESS_1000_CREATURE_REPORT.md`](ALIFE_CONSCIOUSNESS_1000_CREATURE_REPORT.md) — Domains D41–D60 (`#2001`–`#3000`)
- [`AGENTS.md`](AGENTS.md) — Canonical instructions for coding agents (Build Standard v1.2.0)
- [`CLAIMS.md`](CLAIMS.md) | [`LIMITATIONS.md`](LIMITATIONS.md) | [`REPLICATION.md`](REPLICATION.md) | [`SECURITY.md`](SECURITY.md) | [`CHANGELOG.md`](CHANGELOG.md)

## AI-Assistance Disclosure

This repository was developed by Alexander Stephen Donahue with substantial code-generation, mathematical-structuring, and documentation assistance from AI coding assistants under human direction and review. It is an unreviewed independent research artifact, not a peer-reviewed publication.

## License

**Owner decision pending.** No `LICENSE` file has been committed to this repository yet; until the author adds an explicit license file, standard default copyright applies (`Copyright (c) 2026 Alexander Stephen Donahue`). Contact `0_0@0thernes.art` for permissions.
