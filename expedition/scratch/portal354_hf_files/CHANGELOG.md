# 2026-12-01 (paper link)

The dataset card now links the paper on arXiv (2611.40962), the code, project page, demo and
public API, and gives a BibTeX citation. Data files are unchanged.

# 2026-12-01 (English translation)

This repository now holds the English translation of the InsightPro release of 2026-11-12.
The previous version, with the structured text in Chinese, is kept at the tag `insightpro-20261112-zh`.
Same files, schema, row counts and IDs; every Chinese text field translated into English with
GPT-6 Astra; SQLite search tables rebuilt from the English text; checksums regenerated.

# 2026-11-30

Renamed from LitGraph to InsightPro (dataset id `Einsia/InsightPro`; the old id redirects).
Only names changed: the dataset card, the launcher and API messages, and the library database
environment variable (`LITGRAPH_LIBRARY_DB` -> `INSIGHTPRO_LIBRARY_DB`). Data files are unchanged.

# Release 2026-11-12

Built from the frozen 856-domain export used for the manuscript library counts,
plus the original paper metadata used by the current API. Original IDs and
scientific fields are preserved.

Compared with the older live API snapshot:

- 97 additional insight/problem entries and 47 changed shared entries, all in
  `end-to-end-driving`. Total entries are 105,159 instead of 105,062.
- All 256,129 available paper cards are included, instead of the 255,435-card
  subset selected by the old database builder. This adds 694 existing cards;
  it does not generate new cards.
- The catalog remains 856 domains and 256,227 unique papers. There are 98
  metadata-only papers after including every available card.
- The API is rebuilt against this snapshot without changing the running
  production database or altering historical experiment artifacts.

This is not a byte-identical copy of the database used by every historical run.
Use the original run provenance for reproduction of a historical experiment.
