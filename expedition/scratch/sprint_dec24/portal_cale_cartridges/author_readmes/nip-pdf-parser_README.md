# nip-pdf-parser

Built in 2025 for the data-mining competition of UVA's National Security Data and Policy Institute (NSDPI), which asked what can be learned about the U.S. National Intelligence Program (NIP) budget from public sources.

A pipeline that pulls NIP and MIP budget figures out of public PDFs.

## What it does

For each URL in `pdf_urls.py`, `candidate_search.py`:

1. Downloads the PDF into `tmp_pdfs/`. Failed URLs go to `failed_downloads.txt`.
2. Runs MinerU on it to get text and tables.
3. Finds passages about money (`pdf_to_context.py`). A sentence counts if spaCy tags a money, percent, number or quantity entity in it, a number pattern matches, or it contains "budget", "fiscal", "spend" or "alloc". Each hit is kept with 5 sentences on each side, plus the page's tables, in chunks of up to 3000 characters.
4. Sends each passage to a local Ollama model, `qwen2.5:7b-instruct` (temperature 0), with a strict extraction prompt (`context_to_json.py`). The prompt asks for NIP and MIP entries, such as "National Intelligence Program (NIP)", only when the passage says so.
5. Checks every record against a JSON schema and drops the ones that fail.

Records are written to `tmp_pdfs/<file>_extracted.json`. Each has:

| Field | Values |
|---|---|
| `date`, `agency`, `function`, `number` | text |
| `number_type` | `Amount` or `Percentage` |
| `budget_type` | `Increase`, `Decrease`, `Total Budget` or `Share` |
| `context`, `context_index`, `source_pdf`, `source_url`, `source_pdf_hash` | where it came from |

## Run it

```
pip install -r requirements.txt
ollama pull qwen2.5:7b-instruct
ollama serve
python candidate_search.py
```

`mineru` must be on your PATH (`pip install mineru` is in `requirements.txt`). The code calls Ollama at `http://localhost:11434`. The NLTK sentence tokenizer data (`punkt`) must be installed.

## Notes

- The `MinerU` folder is an empty submodule pointer, with no `.gitmodules`. Install MinerU from pip instead.
- `Fix_Everything/fix.py` is a helper that matches the extracted JSON files back to their source PDFs and writes `json_pdf_matches.csv`.
