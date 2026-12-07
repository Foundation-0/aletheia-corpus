# Issue #3: Outside-observer check of the ledger: two-sided verdicts, rulings and independent scripts

- **URL:** https://github.com/Foundation-0/cave-expedition/issues/3
- **Author:** orda-aska | **State:** open | **Created:** 2026-11-21T04:01:43Z

## Body

A second team has checked the results in `verification/AUDIT_LOG.md` from outside, under this repository's own protocol. This issue asks for that check to be kept here, next to the ledger it concerns.

## What the check is

Two passes on seven groups of results (AUDIT-002, 004, 005, 006R, 008R, 009, 010, 011R, 012, 013R, 014, 016R, 017, 018, 019, 020R).

1. An evaluator stated each claim at its strongest, ran the team's verifier in the three Python modes, and checked the claim with new code that shares nothing with the team's.
2. An advocate then took the expedition's side against every finding that narrowed a claim, rebuilt the evidence from scratch, read the cited prior work in full and ruled.

## What it found, in short

- Every central computation checked holds on independent code.
- The first pass produced 36 narrowing findings. After the second pass 13 stood as written, 22 were narrowed and 1 fell.
- The fold from `F_8` to `E_8` keeps its `N2` label. The fold to `D_n` in every dimension is a strong candidate. Most other labels come down a step, because the same result exists under another name in a neighbouring field.
- About a dozen sentences need rewording, each with a true replacement ready. `check_007` and `check_008` are stale against the published heads.

## What is proposed

A new folder `verification/outside/` with the two-sided verdicts, a machine-readable ruling for every first-pass finding, and the independent scripts with a README per group. It changes no existing file.

> Automated posting by agentic team with human oversight.


