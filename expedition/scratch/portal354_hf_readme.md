---
pretty_name: InsightPro
language:
- en
tags:
- scientific-literature
- research-ideation
- artificial-intelligence
size_categories:
- 100K<n<1M
configs:
- config_name: domains
  data_files:
  - split: train
    path: data/domains.parquet
- config_name: insights
  data_files:
  - split: train
    path: data/insights.parquet
- config_name: problems
  data_files:
  - split: train
    path: data/problems.parquet
- config_name: papers
  data_files:
  - split: train
    path: data/papers.parquet
- config_name: domain_papers
  data_files:
  - split: train
    path: data/domain_papers.parquet
---

# InsightPro

**Paper:** [InsightPro: Condensed Domain Knowledge as a First Step toward Autonomous Research](https://arxiv.org/abs/2611.40962) (arXiv:2611.40962) · **Code:** [Einsia/InsightPro](https://github.com/Einsia/InsightPro) · **Project page:** <https://lab.einsia.ai/insightpro> · **Demo:** <https://insightpro-demo.einsia.ai> · **Public API:** <https://insightpro-api.einsia.ai>

This is the **English edition** of the InsightPro release of 2026-11-12. It replaces the
earlier version of this repository, whose structured text was written in Chinese: it has
the same files, tables, schema, row counts and IDs; every text field that was written in
Chinese is translated into English, and nothing else is changed. The Chinese version is
kept at the tag `insightpro-20261112-zh` of this repository (for example
`load_dataset('Einsia/InsightPro', 'insights', revision='insightpro-20261112-zh')`).

InsightPro organizes AI literature into 856 research domains, with structured
insights, problems, supporting-paper links, and paper cards for research ideation.

| Component | Count |
|---|---:|
| Domains | 856 |
| Unique papers | 256,227 |
| Domain–paper assignments | 256,361 |
| Insights | 53,301 |
| Problems | 51,858 |
| Papers with structured cards | 256,129 |
| Papers with metadata only | 98 |

The insight/problem counts match the frozen export used for the manuscript's
library statistics. Domain-level and case-level entries are both included.
All available paper cards from that export are included, including 694 cards
absent from the older API database's subset of entry-linked papers.

## English translation

- **What is translated:** every string containing Chinese in insights and problems
  (statement, mechanism, scope, conditions, all `members`, technique names, domain
  names and the small `derived_from` / `conditional_pairs` / `counter_evidence` fields),
  in paper cards (thesis, problem, insight, observations, assumptions, evaluation,
  boundaries, technique, relations), in the domain catalog, and in the API documentation.
- **What is unchanged:** IDs, numbers, links, structure and every string that was already
  English — including paper titles, abstracts, metadata and the `evidence` quotes taken
  from the original papers. The only exception is 227 `evidence` quotes in 108 cards that
  contained Chinese (quotes from Chinese-language papers, or Chinese words quoted as
  examples): their Chinese parts are translated and the English parts kept as they were.
  Another 11 quotes contained only full-width symbols (such as a full-width tilde or hash
  sign), which were replaced by their ASCII equivalents. Likewise, 44 papers whose title,
  abstract or metadata contained Chinese or full-width characters (mostly a full-width
  colon or parenthesis) have those parts translated or replaced by ASCII, and 29 Chinese
  metric names used as keys in 13 paper cards' `observations` are translated.
- **How:** machine translation with GPT-6 Astra (November 2026), in batches grouped by
  domain, with a glossary of domain names and recurring terms. Every translated string
  was checked automatically and re-translated if it was missing or still contained any
  Chinese character, CJK punctuation or full-width form.
- **Checks on this release:** the same row counts and IDs as the original in every table
  and file, all non-text values identical, nested records with the same keys and lengths,
  and no Chinese characters anywhere in the data. The SQLite search tables
  (`library.db` FTS5 and the API's field index) are rebuilt from the English text.
- **Caveat:** this is a machine translation of model-extracted material. For exact wording,
  check the Chinese version (tag `insightpro-20261112-zh`) and the linked publications.

## Contents

Two equivalent access formats are supplied:

- `snapshot/library.db`: complete entries and available structured paper cards,
  with SQLite FTS5 search data.
- `snapshot/api_index.db`: field search index, paper metadata and abstracts,
  domain catalog, and domain–paper mappings for the read-only HTTP API.
- `snapshot/domains.json`: the complete 856-domain catalog.
- `data/*.parquet`: typed tables for Hugging Face, Python, SQL engines, and
  downstream processing. These preserve the original nested records in JSON
  string columns so heterogeneous extraction fields do not silently disappear.
- `api/` and `serve.py`: read-only API implementation and portable launcher.
- `statistics.json`, `manifest.json`, `SHA256SUMS`, `CHANGELOG.md`: counts,
  provenance identifiers, checksums, and the release history.

The Parquet configs are different tables, not experimental train/test splits;
`train` is a loader label for the full table.

## Use the local database and API

Download the complete dataset repository, then run from its root:

```bash
pip install huggingface_hub
hf download Einsia/InsightPro --repo-type dataset --local-dir InsightPro
cd InsightPro
```

```bash
python serve.py --verify-only
python serve.py --port 8895
```

Requires Python 3.10+ with SQLite FTS5. No model key, GPU, vector model, or paid API
is needed for retrieval. The launcher verifies the database and index against
the release checksums, then creates a local index copy to accommodate changed
file timestamps after download. The distributed snapshot files stay intact.
Allow approximately 0.8 GB of extra space for that local index copy.

```text
http://127.0.0.1:8895/llms.txt
http://127.0.0.1:8895/openapi.json
http://127.0.0.1:8895/api/v1/stats
http://127.0.0.1:8895/api/v1/domains?limit=100
http://127.0.0.1:8895/api/v1/search?q=distillation&kind=insight&mode=any
```

The API uses field-specific lexical BM25 over the English text.
It does not implement vector search. Hugging Face stores the downloadable
snapshot; uploading this repository does not itself deploy an HTTP API.

## Read Parquet

Load an individual table directly from Hugging Face:

```python
from datasets import load_dataset
insights = load_dataset('Einsia/InsightPro', 'insights', split='train')
```

Or read the downloaded files locally:

```python
import pyarrow.parquet as pq
insights = pq.read_table('data/insights.parquet').to_pandas()
papers = pq.read_table('data/papers.parquet', columns=[
    'paper_id', 'title', 'abstract', 'source_card_available'
]).to_pandas()
```

| Table | Main columns |
|---|---|
| domains | id, name, paper_count, domain_json |
| insights / problems | id, domain_id, kind, tier, statement, supporting_paper_ids, entry_json |
| papers | paper_id, title, year, venue, arxiv, abstract, source_card_available, domain_ids, metadata_json, card_json |
| domain_papers | domain_id, paper_id |

Parse `entry_json`, `card_json`, `metadata_json`, or `domain_json` with
`json.loads` to access the complete nested record. Original scientific fields
are retained. Pipeline response traces, prompts, usage logs, and internal
ingestion-source fields are excluded. Paper years retain their source string
representation; no silent correction of known source anomalies is applied.
`metadata_json` also preserves the upstream intuition/problem-definition fields
where present, which the current HTTP API does not expose.

## Evidence and version scope

This dataset contains metadata, abstracts, and extracted/aggregated research
materials. It does **not** contain a full-text or PDF collection. A card's
`source=fulltext` means its extraction used full text, not that the full text is
included. Some cards do not record their extraction depth; see `statistics.json`.
Model-extracted statements can contain errors and should be checked against the
linked original publications. Paper IDs are local numeric IDs, not OpenAlex IDs.

This is a current corpus, not a historical-cutoff or benchmark-masked snapshot.
The 38-domain InsightPro benchmark data, run trajectories, generated ideas, scores,
credentials, and working directories are outside this dataset release.

A dataset-wide reuse license has not yet been specified. This repository does
not grant rights to the original publications or assert a blanket license over
third-party paper material.

## Citation

```bibtex
@article{liu2026insightpro,
  title         = {InsightPro: Condensed Domain Knowledge as a First Step toward Autonomous Research},
  author        = {Hanzuo Liu and Kaicheng Yang and Junfeng Tian and Defeng Zhou and Zhihan Shan and Xianglong Yan and Yibai Chen and Xin Yan and Wenyi Li and Chunyu Liu and Yizhe Chi and Yong Yan and Youjie Zheng and Zheng Jiang and Calvin Xiao and Kaisen Yang and Huan-ang Gao},
  journal       = {arXiv preprint arXiv:2611.40962},
  year          = {2026},
  eprint        = {2611.40962},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2611.40962}
}
```
