import json, subprocess, concurrent.futures

def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True, timeout=60)
    if r.returncode != 0: return {"__error__": r.stderr.strip()[:150]}
    try: return json.loads(r.stdout)
    except Exception: return {"__error__": r.stdout[:150]}

targets = [
    ("Zer0codestuff/fast-matrix-multiplication", "main"),
    ("Zer0codestuff/fast-matrix-multiplication", "astra-research-results"),
    ("Zer0codestuff/OpenProblemsInNLA", "main"),
    ("SerafimBatzoglou/ordinal-determinacy", "v3.0.0"),
    ("SerafimBatzoglou/ordinal-determinacy", "v2.0.0"),
    ("SerafimBatzoglou/pequalnp-proofs", "main"),
    ("SerafimBatzoglou/continuum-coding", "main"),
    ("SerafimBatzoglou/definable-choice", "main"),
    ("SerafimBatzoglou/supercompact-galvin", "main"),
    ("SerafimBatzoglou/boolean-scott-spectral-gaps", "main"),
    ("SerafimBatzoglou/bipole-packing", "main"),
    ("SerafimBatzoglou/hp-folding", "main"),
    ("SerafimBatzoglou/strong-compactness-continuum", "main"),
    ("SerafimBatzoglou/continuum-neutrality", "main"),
    ("Stratum-Research-Group/Post-Millennium.Problems", "main"),
    ("Stratum-Research-Group/Arrhetos", "main"),
    ("Stratum-Research-Group/Exetasis-Peira", "main"),
    ("Stratum-Research-Group/EllipticCurveRiemannHypothesis", "main"),
    ("Stratum-Research-Group/0.LeanMathlibs_proofed", "main"),
    ("Stratum-Research-Group/where-von-neumann-stopped", "main"),
    ("Stratum-Research-Group/onset-reference-dataset", "main"),
    ("Stratum-Research-Group/Skiagraphia-Stoicheion", "main"),
    ("Stratum-Research-Group/Rule30PrizeKit", "main"),
    ("Stratum-Research-Group/deixis", "main"),
    ("Stratum-Research-Group/imf", "v2.2.0-symplectic-clutch"),
    ("Stratum-Research-Group/imf", "v2.1.0-century-prover"),
    ("Stratum-Research-Group/imf", "v1.9.5-imf-langlands-hecke"),
    ("Stratum-Research-Group/imf", "main"),
    ("tavisrudd/ergodis", "main"),
    ("tavisrudd/sym5-griffiths-density", "main"),
    ("tavisrudd/sym5-griffiths-tower", "main"),
    ("tavisrudd/sym5-fano-selmer", "main"),
    ("tavisrudd/math-papers-summary", "main"),
    ("tavisrudd/finitegeom", "main"),
    ("tavisrudd/sym3-bst-selmer", "main"),
    ("tavisrudd/adjacent-odd-descent", "main"),
    ("tavisrudd/init-working-notes", "main"),
]

def probe(t):
    repo, ref = t
    d = gh(f"repos/{repo}/commits/{ref}")
    sha = d.get("sha", "ERR") if isinstance(d, dict) else "ERR"
    msg = (d.get("commit",{}).get("message","") or "").split("\n")[0][:90] if isinstance(d, dict) else ""
    date = (d.get("commit",{}).get("committer",{}).get("date","") or "") if isinstance(d, dict) else ""
    return f"{repo} @ {ref} => {sha} | {date} | {msg}"

with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
    for line in ex.map(probe, targets):
        print(line)
