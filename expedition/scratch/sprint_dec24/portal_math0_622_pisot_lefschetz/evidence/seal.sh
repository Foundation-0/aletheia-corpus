#!/usr/bin/env bash
set -euo pipefail
{
  sha256sum PisotClockLefschetzRigidity.lean verify_pisot_lefschetz_audit.py MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md SOP19_MATH0_622.json MATH0_622_RECEIPT.md
  find t0_pr622 evidence -type f ! -name '*.tmp' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
} > SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
