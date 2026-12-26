#!/usr/bin/env python3
"""Build link_dag.json for Model Specializer portal (SOP-18). Depth 1->2, cycle-safe, public-only."""
import json
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/link_dag.json")

nodes = []
edges = []

def node(nid, kind, url, label, license_=None, status="verified", note=""):
    nodes.append({"id": nid, "kind": kind, "url": url, "label": label,
                  "license": license_, "status": status, "note": note})

def edge(src, dst, rel):
    edges.append({"source": src, "target": dst, "relation": rel})

# ---- Depth 0: the two target sources ----
node("paper", "arxiv_html", "https://arxiv.org/html/2612.25603v2",
     "Model Specializer: An Agentic System to Democratize LLM Fine-Tuning (arXiv:2612.25603v2, 17 Dec 2026)",
     license_="CC-BY-4.0", note="Full text read end-to-end (3311 lines extracted); v1 15 Dec 2026")
node("paper_abs", "arxiv_abs", "https://arxiv.org/abs/2612.25603v2", "arXiv abstract page", license_="CC-BY-4.0")
node("paper_pdf", "arxiv_pdf", "https://arxiv.org/pdf/2612.25603v2", "arXiv PDF v2 (991,434 bytes, downloaded)")
node("blog", "blog", "https://research.google/blog/beyond-the-bottleneck-rapid-ai-prototyping-with-model-specializer/",
     "Google Research blog: Beyond the bottleneck: Rapid AI prototyping with Model Specializer (18 Dec 2026, Peggy Bui & Andy Gao)",
     note="Full text read; HTML downloaded (199,272 bytes)")
edge("blog", "paper_abs", "links_to (Read the paper)")
edge("paper_abs", "paper", "html_version")
edge("paper_abs", "paper_pdf", "pdf_version")

# ---- Depth 1 from blog ----
node("early_access_form", "google_form",
     "https://docs.google.com/forms/d/1jfLu3XOZWDaSEj7ejpA_EHE0eI9u1dkWK718mlv1H1c/preview",
     "Early access sign-up form (research preview; non-clinical/de-identified data only per disclaimer)",
     status="linked_not_opened", note="Only access path to the system; NO public code release")
node("vertex_prompt_optimizer_doc", "docs",
     "https://cloud.google.com/vertex-ai/generative-ai/docs/learn/prompts/prompt-optimizer",
     "Vertex AI prompt optimizer docs (managed APO backend; reference-free LLM-judge rubrics only)")
node("vertex_sft_doc", "docs",
     "https://cloud.google.com/vertex-ai/generative-ai/docs/models/gemini-supervised-tuning",
     "Vertex AI Gemini supervised tuning docs (managed SFT backend; LoRA adapter rank<=16)")
node("gh_google_research", "github_org", "https://github.com/google-research",
     "github.com/google-research org (footer link; NO model-specializer repo found via web search 2026-12-18)",
     status="checked_no_matching_repo")
node("labs_google", "product_page", "https://labs.google/", "Google Labs (experiments portal)", status="linked_not_opened")
node("trec_cds", "external_site", "https://www.trec-cds.org/", "TREC Clinical Decision Support track (TrialGPT context)", status="linked_not_opened")
node("wiki_fscore", "reference", "https://en.wikipedia.org/wiki/F-score", "F-score reference (blog metric explainer)", status="linked_not_opened")
for n in ("early_access_form", "vertex_prompt_optimizer_doc", "vertex_sft_doc", "gh_google_research",
          "labs_google", "trec_cds", "wiki_fscore"):
    edge("blog", n, "links_to")

# ---- Depth 1 from paper: HF datasets (Table 6 URIs), licenses verified via HF API 2026-12-18 ----
hf = [
    ("hf_medfact", "https://huggingface.co/datasets/ncbi/MedFact-Bench", "ncbi/MedFact-Bench", "mit", "API-verified: mit; 182 downloads; modified 2026-03-12"),
    ("hf_cochrane", "https://huggingface.co/datasets/GEM/cochrane-simplification", "GEM/cochrane-simplification", "cc-by-4.0", "API-verified: cc-by-4.0; 654 downloads"),
    ("hf_trialgpt", "https://huggingface.co/datasets/ncbi/TrialGPT-Criterion-Annotations", "ncbi/TrialGPT-Criterion-Annotations", "other", "API license tag 'other' (paper Table 6 says Public Domain) — verify per-file terms; 680 downloads; modified 2026-08-30"),
    ("hf_civil", "https://huggingface.co/datasets/google/civil_comments", "google/civil_comments", "cc0-1.0", "API-verified: cc0-1.0; 81,570 downloads"),
    ("hf_medcalc", "https://huggingface.co/datasets/nsk7153/MedCalc-Bench-Verified", "nsk7153/MedCalc-Bench-Verified", "cc-by-sa-4.0", "API-verified: cc-by-sa-4.0 (share-alike!); 2,057 downloads; third-party 'Verified' re-upload by nsk7153, not the original authors"),
    ("hf_bc5cdr", "https://huggingface.co/datasets/tner/bc5cdr", "tner/bc5cdr", "other", "API license tag 'other' (paper says Public Domain; BC5CDR corpus itself is public domain) — check tner repo terms; 2,169 downloads"),
    ("hf_chemprot", "https://huggingface.co/datasets/bigbio/chemprot", "bigbio/chemprot", "other", "API license tag 'other' (paper says Public Domain; BioCreative VI track) — verify bigbio terms; 1,991 downloads"),
    ("hf_medecc", "https://huggingface.co/datasets/mkieffer/MEDEC-MS", "mkieffer/MEDEC-MS", "cc-by-4.0", "API-verified: cc-by-4.0; 191 downloads; third-party re-upload (original: Ben Abacha et al., ACL 2025 Findings)"),
    ("hf_headqa", "https://huggingface.co/datasets/dvilares/head_qa", "dvilares/head_qa", "mit", "API-verified: mit; 2,936 downloads"),
    ("hf_medq", "https://huggingface.co/datasets/truehealth/medicationqa", "truehealth/medicationqa", None, "NO license in HF cardData (paper Table 6 claims CC-BY-4.0) — UNVERIFIED, treat as all-rights-reserved until confirmed; 734 downloads"),
    ("hf_medhallu", "https://huggingface.co/datasets/UTAustin-AIHealth/MedHallu", "UTAustin-AIHealth/MedHallu", None, "NO license in HF cardData (paper Table 6 claims MIT) — UNVERIFIED; 7,082 downloads"),
    ("hf_billsum", "https://huggingface.co/datasets/FiscalNote/billsum", "FiscalNote/billsum", "cc0-1.0", "API-verified: cc0-1.0; 13,574 downloads"),
]
for nid, url, label, lic, note in hf:
    node(nid, "hf_dataset", url, label, license_=lic, note=note)
    edge("paper", nid, "uses_dataset (Table 6 URI)")
    edge("blog", nid, "links_to") if nid in ("hf_medfact", "hf_cochrane", "hf_trialgpt", "hf_civil", "hf_medcalc", "hf_bc5cdr", "hf_medecc", "hf_medhallu", "hf_billsum", "hf_chemprot") else None
node("ehrqa_internal", "internal_data", "Internal Cloud Storage (no public URI)",
     "EHRQA — internal de-identified Google dataset, NOT public", license_="internal", status="not_public",
     note="Only non-public dataset in the 13; results not independently reproducible")
edge("paper", "ehrqa_internal", "uses_dataset")

# ---- Depth 1 from paper: cited works with public IDs (depth-2 targets) ----
cited = [
    ("cite_era", "https://arxiv.org/abs/2509.06503", "ERA — An AI system to help scientists write expert-level empirical software (Aygün et al., Nature 654:909-916, 2026)", "tree-search ML agent; cited as contrast for single-pass limitation"),
    ("cite_medecc", "https://arxiv.org/abs/2412.19260", "MEDEC benchmark (Ben Abacha et al., ACL 2025 Findings)", "source of MEDEC-MS"),
    ("cite_medv1", "https://arxiv.org/abs/2603.05308", "Med-V1 (Jin et al. 2026)", "source of MedFact"),
    ("cite_medcalc", "https://arxiv.org/abs/2406.12036", "MedCalc-Bench (Khandekar et al., NeurIPS D&B 2024)", "source of MedCalc-Bench"),
    ("cite_dspy", "https://arxiv.org/abs/2310.03714", "DSPy (Khattab et al., ICLR 2024)", "declarative prompt search; MIPROv2 used for Cochrane APO control"),
    ("cite_mipro", "https://dx.doi.org/10.18653/v1/2024.emnlp-main.525", "Opsahl-Ong et al., EMNLP 2024 (MIPRO instruction/demonstration optimization)", "APO method cited in Sec 2.3"),
    ("cite_mlagentbench", "https://arxiv.org/abs/2310.03302", "MLAgentBench (Huang et al. 2024)", "prior LLM-agent ML eval"),
    ("cite_medgemma", "https://arxiv.org/abs/2507.05201", "MedGemma technical report (Sellergren et al. 2025)", "open-weight model family used (medgemma-1.5-4b-it)"),
    ("cite_medhallu", "https://arxiv.org/abs/2502.14302", "MedHallu (Pandit et al., EMNLP 2025)", "source of MedHallu"),
    ("cite_gpt4med", "https://arxiv.org/abs/2303.13375", "Nori et al. 2023, GPT-4 medical capabilities", "motivation"),
    ("cite_gemini_med", "https://arxiv.org/abs/2404.18416", "Saab et al. 2024, Capabilities of Gemini models in medicine", "motivation"),
    ("cite_trialgpt_nc", "https://dx.doi.org/10.1038/s41467-024-53081-z", "Jin et al. 2024, TrialGPT, Nature Communications 15:9074", "source of TrialGPT"),
    ("cite_singhhal", "https://dx.doi.org/10.1038/s41586-023-06291-2", "Singhal et al. 2023, Large language models encode clinical knowledge, Nature 620:172-180", "motivation"),
    ("cite_era_nature", "https://dx.doi.org/10.1038/s41586-026-10658-6", "ERA Nature 2026 DOI", "companion DOI for ERA"),
    ("cite_bc5cdr_db", "https://dx.doi.org/10.1093/database/baw068", "Li et al. 2016, BC5CDR corpus, Database baw068", "source of TNER BC5CDR"),
    ("cite_civil-www", "https://dx.doi.org/10.1145/3308560.3317593", "Borkan et al. 2019, Civil Comments, WWW 2019", "source of Civil Comments"),
    ("cite_tner", "https://dx.doi.org/10.18653/v1/2021.eacl-demos.7", "Ushio & Camacho-Collados 2021, T-NER library, EACL demo", "NER tooling"),
    ("cite_cochrane_naacl", "https://dx.doi.org/10.18653/v1/2021.naacl-main.395", "Devaraj et al. 2021, Cochrane simplification, NAACL", "source of Cochrane Simplification"),
    ("cite_medhallu_emnlp", "https://dx.doi.org/10.18653/v1/2025.emnlp-main.143", "MedHallu EMNLP 2025 DOI", "companion DOI"),
    ("cite_medecc_acl", "https://dx.doi.org/10.18653/v1/2025.findings-acl.1159", "MEDEC ACL 2025 Findings DOI", "companion DOI"),
    ("cite_billsum", "https://dx.doi.org/10.18653/v1/D19-5406", "Kornilova & Eidelman 2019, BillSum, EMNLP WS", "source of BillSum"),
    ("cite_headqa", "https://dx.doi.org/10.18653/v1/P19-1092", "Vilares & Gómez-Rodríguez 2019, HEAD-QA, ACL", "source of HeadQA"),
    ("cite_medinfo", "https://dx.doi.org/10.3233/SHTI190176", "Ben Abacha et al. 2019, MedicationQA, MEDINFO", "source of MedicationQA"),
]
for nid, url, label, note in cited:
    node(nid, "cited_work", url, label, status="cited_not_fetched", note=note)
    edge("paper", nid, "cites")

# ---- Depth 2 spot-checks performed ----
node("d2_hf_api", "api_check", "https://huggingface.co/api/datasets/<id>",
     "HF dataset API license/existence spot-check for all 12 public datasets (2026-12-18)",
     status="performed", note="Results embedded in each hf_* node note")
node("d2_gh_search", "web_search", "web_search: 'Model Specializer github google-research repository'",
     "Code-release search: no public repo for the Model Specializer system itself found (2026-12-18)",
     status="performed", note="System available only via early-access form; ADK/Vertex AI are the platform deps")
edge("paper", "d2_hf_api", "depth2_check")
edge("blog", "d2_gh_search", "depth2_check")
edge("gh_google_research", "d2_gh_search", "checked_via")

# ---- Cycle-safe summary ----
dag = {
    "portal": "P710 / LPI-141 — Model Specializer (arXiv:2612.25603v2)",
    "generated": "2026-12-18",
    "scope": "depth 0 (targets) -> depth 1 (outbound links) -> depth 2 (spot-checks); public URLs only; cycle-safe (DAG, no cycles introduced)",
    "code_release_status": "NO public code/weights release for the Model Specializer system; access via Google early-access form only; platform deps (Google ADK, Vertex AI, Bubblewrap) are external proprietary/managed services",
    "nodes": nodes,
    "edges": edges,
    "stats": {"nodes": len(nodes), "edges": len(edges)},
}
OUT.write_text(json.dumps(dag, indent=2))
print("wrote", OUT, "nodes:", len(nodes), "edges:", len(edges))
