# AlphaXiv Draft Outline

## Title

Exact rational lower bounds for the triangular-lattice J1-J2 Heisenberg antiferromagnet
from integer Cholesky certificates

## Abstract (draft)

We prove exact rational lower bounds on the ground-state energy per site of the spin-1/2
J1-J2 Heisenberg antiferromagnet on the two-dimensional triangular lattice. The bounds
hold for every periodic L x L torus with L >= 4 and for the thermodynamic limit.

At four coupling values we certify specific rational bounds. A piecewise-linear
concavity envelope extends the bounds continuously across [0, 3/16]. All certificates
and verification code are publicly available.

## 1. Introduction

- The triangular-lattice J1-J2 model as a candidate spin liquid host
- Why exact lower bounds matter: they constrain any proposed ground state
- Prior numerical and variational results; the gap this work closes

## 2. Model and notation

- Hamiltonian definition, spin operators S = sigma/2, bond counting convention
- Periodic L x L triangular torus geometry

## 3. Method

- Integer Cholesky factorisation as a sum-of-squares witness
- Reflection-positive transfer structure for the thermodynamic limit
- Compact handoff: 7-spin standalone example

## 4. Results

- Table of four certified bounds with exact rationals
- Concavity envelope across [0, 3/16]
- Ceiling computations showing what the auxiliary comparison cannot reach

## 5. Verification

- Three-mode byte-identical replay
- 51 adversarial mutations, all rejected
- Public certificate dataset with SHA-256 manifest

## 6. Scope and limitations

- One-sided bounds only; no phase identification, gap, or order parameter
- No proof-assistant verification claimed

## 7. Data availability

- Hugging Face dataset with full 318 MB certificate
- GitHub study directory with all scripts