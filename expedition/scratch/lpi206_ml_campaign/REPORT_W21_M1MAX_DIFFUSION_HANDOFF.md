# M1 Max diffusion handoff receipt | 2026-12-21

Issue posted: https://github.com/Moissanite-Labs/diffusion/issues/5
Title: Apple Silicon (M1 Max 64 GB) handoff: priority diffusion LLM targets, verified primitives, publish gates
Draft: scratch/lpi206_ml_campaign/ISSUE_DIFFUSION_M1MAX_HANDOFF.md

Duplication check: gh issue list --state all on Moissanite-Labs/diffusion (only the Breakthrough Tracker open) and Moissanite-Labs/quant (quantization trackers only). No existing MacBook diffusion handoff issue on either repo, so nothing was duplicated.

apros gate on draft: PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes ISSUE_DIFFUSION_M1MAX_HANDOFF.md -> rc=0, 0 failure(s), 0 warning(s).
Post-publish re-check: body fetched via gh issue view 5, diff vs draft shows only a trailing newline, gate on the fetched body -> rc=0, 0 failure(s), 0 warning(s).
URL check: all 14 cited URLs (HF pinned commits, arXiv abs pages, GitHub repos/PR) returned HTTP 200 before posting.

Cross-link comment on Moissanite-Labs/quant: NOT posted. The condition was an active MacBook handoff issue there; none exists (issues #58 and #59 mention M1 Max tests but are quantization experiment trackers, not handoffs). The diffusion issue itself links to the quant repo.

Facts cited only from the five Wave 21 reports; no benchmarks invented. Author-reported upstream numbers are labeled as such in the issue body.
