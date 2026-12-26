# nip-assistant

Built in 2025 for the data-mining competition of UVA's National Security Data and Policy Institute (NSDPI), which asked what can be learned about the U.S. National Intelligence Program (NIP) budget from public sources.

A Streamlit app that answers questions about U.S. intelligence-related congressional hearings, and cites its sources.

## What it does

**Page 1, NIP Research Assistant (`LLM_Tool.py`).** You type a question. The app:

1. Searches a Qdrant collection named `nip_docs` with hybrid retrieval: Gemini embeddings (`gemini-embedding-001`) plus SPLADE sparse vectors (`prithivida/Splade_PP_en_v1`). It takes the top 15 chunks, ranked with MMR.
2. Sends the chunks and the question to Llama-3.1-8B-Instruct through Hugging Face. A system prompt tells the model to quote its evidence and say "Data unavailable" when the text does not support an answer.
3. Shows the answer and the retrieved sources (link plus the first 400 characters).

**Page 2, Keyword Context Finder (`pages/Keyword_Search_Tool.py`).** Upload PDFs, enter keywords, and get the surrounding sentences for each hit. It does not use the model or Qdrant.

## Run it

```
pip install -r requirements.txt
streamlit run LLM_Tool.py
```

Put these variables in a `.env` file (names only here):

- `QDRANT_API_KEY`
- `HUGGINGFACEHUB_API_TOKEN`
- `GOOGLE_TYPE`, `GOOGLE_PROJID`, `GOOGLE_PKEYID`, `GOOGLE_PKEY`, `GOOGLE_CLIENT_EMAIL`, `GOOGLE_CLIENT_ID`, `GOOGLE_AUTH_URI`, `GOOGLE_TOKEN_URI`, `GOOGLE_AUTH_CERT`, `GOOGLE_CLIENT_CERT`, `GOOGLE_UNIVERSE` (the fields of a Google service-account key; the app writes them to `gen-lang-client.json` at start)

## Notes

- The app expects the `nip_docs` collection to exist already on the Qdrant server set in `src/RAG/rag_config.py`. Pointing it at your own server means changing `QDRANT_URL` there. Filling a new collection is only a code path in `src/RAG/vectorstore.py` (`force_recreate`), which loads the hearing pages listed in `langchain_docs.txt`.
- `govinfo.py` builds that list. It tries govinfo.gov hearing links (`chrg`, House and Senate intelligence committees, serials 1 to 300, Congresses 113 to 118) and keeps the ones that exist. `langchain_docs.txt` is its output (55 links).
