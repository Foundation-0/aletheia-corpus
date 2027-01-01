# LINK DAG — Oddish Share `MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE`

Harvest date: 2026-12-31 (UTC). Method: standard HTTP GET only; no CAPTCHA/auth/challenge bypass.
Source page served `200 OK`, `x-clerk-auth-status: signed-out`, full data embedded in RSC flight payload.

## Depth 0 — Root

| Node | URL | Status |
|---|---|---|
| D0 | `https://www.oddish.app/share/MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE` | FETCHED (200, 3,207,989 bytes HTML) |

Content: shared eval-results page for experiment **`frontier-rsi-v1.2`** (Oddish platform, vendor "Abundant").
24 tasks x 24 agent-models (incl. `nop_oracle` baseline) = 2040 trial records, 1 experiment record, 1 summary record.

## Depth 1 — Outbound links found in page (exhaustive sweep of raw HTML + decoded flight data)

| # | URL | Class | Followed? |
|---|---|---|---|
| 1 | `https://abundant.ai` (x4) | Platform vendor footer link ("Oddish by Abundant") | No — vendor marketing site, not shared content |
| 2 | `https://www.abundant.ai/` | Vendor footer | No — same |
| 3 | `https://www.abundant.ai/privacy-notice` | Vendor legal | No — same |
| 4 | `https://www.abundant.ai/terms-and-conditions` | Vendor legal | No — same |
| 5 | `http://www.w3.org/2000/svg` (x15) | XML namespace identifier, not a fetchable link | No — namespace URI |
| 6 | `https://clerk.oddish.app/npm/...` (x6) | Platform-internal auth CDN (Clerk JS) | No — platform machinery |
| 7 | `https://www.oddish.app/oddish.png` (x4) | Platform-internal image asset | No — platform machinery |
| 8 | `s3://tasks/frsi12-*/v1/` (35 distinct, incl. per-trial `task_path`) | Internal task-artifact storage URIs | No — not public HTTP; S3 bucket not publicly listable |

## Depth 1 content links (papers / GitHub / HF / benchmarks): **NONE**

- All 24 task records carry `"github_meta": null`. No repository is linked to any task.
- Zero `github.com`, `arxiv.org`, `huggingface.co`, `papers.*`, or benchmark URLs anywhere in the
  3.2 MB raw HTML or the 2.28 MB decoded flight payload.
- Task content itself (prompts, tests, trajectories) lives behind `s3://tasks/...` URIs and
  `has_trajectory: true` flags; none of it is exposed through the public share page.

## SOP-9 (non-main branches + open PRs via `gh api`): **NOT APPLICABLE**

No GitHub repository is linked from the shared content (depth-1 content-link set is empty),
so there is nothing to enumerate. Honest status: `NO_LINKED_REPOS`.

## SOP-10 (author public repos, `isPrivate==false`): **NOT APPLICABLE**

No author identity or repo owner is exposed by the share page (signed-out share exposes no
user profile; Clerk session claims contain only an anonymous session id). Honest status: `NO_LINKED_AUTHOR`.

## DAG summary

```
D0 oddish.app/share/MUpSL... (frontier-rsi-v1.2 eval results)
├── abundant.ai / www.abundant.ai (/ , /privacy-notice, /terms-and-conditions)   [vendor footer — not content]
├── clerk.oddish.app CDN, oddish.app/oddish.png                                  [platform machinery]
├── w3.org/2000/svg                                                              [XML namespace]
├── s3://tasks/frsi12-*/v1/ (x35)                                                [internal artifact URIs — not public]
└── (no papers, no GitHub repos, no HF models/datasets, no external benchmarks)
```

Depth 1->2 traversal terminates immediately: there are no content outbound links to follow.
