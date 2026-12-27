# P = NP = PSPACE — Lean 4 formalization

An open collaborative project to formalize and investigate the proposed argument through relativization in paraconsistent logic.

**Status:** work in progress. The target equalities are conjectural in this repository; the initial lemma establishes a non-explosion property of an explicit four-valued semantics, not a complexity-class collapse.

[![Lean CI](https://github.com/PolloXDDD/P-NP-PSPACE-Formalization/actions/workflows/lean.yml/badge.svg)](https://github.com/PolloXDDD/P-NP-PSPACE-Formalization/actions/workflows/lean.yml)

## Original paper

### English

- [PDF](paper/Proving_P%3DNP%3DPSPACE_Through_Relativization_in_Paraconsistent_Logic.pdf)
- [LaTeX source](paper/main.tex)
- [Original announcement on X (English)](https://x.com/AguileraKa63305/status/2136179647616279025)

### Español

- [Artículo original en PDF](paper/es/v2%20Probando_P%3DNP%3DPSPACE_mediante_relativizacion_en_logica_paraconsistente.pdf)
- [Artículo original en LaTeX](paper/es/main.tex)

## Start contributing

Fork the repository, implement a definition or lemma, and open a [pull request](https://github.com/PolloXDDD/P-NP-PSPACE-Formalization/pulls). No invitation is required. See [CONTRIBUTING.md](CONTRIBUTING.md) and the [formalization roadmap](docs/ROADMAP.md).

Install Lean via [Elan](https://github.com/leanprover/elan), then run:

```sh
lake build
lake env lean PNPPSPACE/Audit.lean
```

The project pins Lean 4.19.0 and currently uses only its core library. GitHub Actions builds on pushes and pull requests, checks the starter lemmas and can also run manually. First-time external contributors may need workflow approval under GitHub's settings.

## Layout

- `paper/`: original article and source
- `PNPPSPACE/Logic/`: paraconsistent semantics
- `PNPPSPACE/Complexity/`: complexity-class interfaces and oracle questions
- `PNPPSPACE/Audit.lean`: theorem dependency audit
- `docs/`: roadmap and open obligations
- `.github/`: CI and contribution templates

