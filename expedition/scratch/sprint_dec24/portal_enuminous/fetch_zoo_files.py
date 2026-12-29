#!/usr/bin/env python3
import os, subprocess, json
from concurrent.futures import ThreadPoolExecutor, as_completed
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/zoo_files"
os.makedirs(RAW,exist_ok=True)
FILES = {
"Monolithic-Zoo-Lean4": ["README.md","VERIFICATION.md","COVERAGE.md","EXACT_ARITHMETIC.md","FORMALIZATION_NOTES.md","ALTERNATIVE_REPORT.md","EXTENSION_COVERAGE.md","SOURCE_RECORD_COVERAGE.md","LICENSE","Zoo.lean","Audit.lean","ProofAudit.lean","Registry.lean","Core.lean","SourceRecords.lean","Extensions.lean","Main.lean","Regression.lean","verify.py","limiter-policy.json","limiter-input.example.json","limiter-output.example.json","coverage.json","reference-fixtures.json","ranked-components.json","UPSTREAM_SOURCES.json","lean-toolchain","lakefile.lean",".github/workflows/lean.yml","scripts/alternative_report.py","scripts/extension_fixtures.py","scripts/report_fixtures.py","scripts/test_alternative_report.py","scripts/test_axiom_audit.py","scripts/threshold_fixtures.py"],
"papers": ["README.md","The-Monolithic-Zoo-Dissertation.md","Monolithic-Zoo-Certified-Auditor-Licensing-Business-Model.md","What-Would-Change-Our-Minds-2026-11-22.md","EFMW-Zoo-R001-Primordial-Recursion-Boundary.md","Monolithic-Zoo-Audit-IT3-Topological-Periodic-Matrix-2026-12-26.md","EFMW-TLON-AUDIT-001-Ontological-Zoo-2026-11-25.md","research/rotation-convergence-001/ZOO-AUDIT.md","research/rotation-convergence-001/ZOO-RUN-2026-10-21.md","research/rotation-convergence-001/README.md","research/physlib-maxwell-zoo-2026-11-16/AUDIT_PLAN.md","research/physlib-maxwell-zoo-2026-11-16/README.md","The-Peer-Review-Apocalypse.md"],
"Monolithic-102-Zoo-Lean4": ["README.md","VERIFICATION.md","BUILD_REPORT.md","FORMALIZATION_STATUS.md","Monolithic102/ZooAudit.lean","Audit.lean","Monolithic102/Schema.lean","scripts/audit_zoo.py"],
"EFMW_Post156_Zoo_Audit": ["README.md","REVIEW_START_HERE.md","RELEASE_AND_REPRODUCIBILITY_POLICY.md","WHAT_THIS_DOES_NOT_CLAIM.md","CLAIMS_EVIDENCE_REGISTER.md","zoo/readme.md","zoo/CANONICAL_46_PASS.md","research_engine/README.md","research_engine/engine.py","research_engine/kernels.py","research_engine/catalog.py","research_engine/__main__.py","research_engine/data/zoo-specifications.json","research_engine/data/zoo-coverage.json","scripts/check_axioms.py","lean/ProofAudit.lean","docs/COUNTING_RULES.md"],
"Cadence-Zoo-Evidence": ["README.md","CADENCE_ZOO_REVIEW.md","audit-protocol.json","zoo-results.json","MANIFEST.json"],
"Zoo-Monster": ["README.md","LEAN_VERIFICATION.md"],
"Boardy-Monolithic-Lean4-Zoo": ["README.md","study/ZOO.md","study/PROTOCOL.md","verify.py"],
"Nightengale-Full-Zoo-Audit": ["README.md","REPORT.md","protocol.json","nightingale.py","run.py"],
}
# add all files in Zoo-Monster tree
t=json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/tree_Zoo-Monster.json"))
FILES["Zoo-Monster"] += [x["path"] for x in t["tree"] if x["type"]=="blob" and x["path"] not in FILES["Zoo-Monster"]]
# add all scripts in Monolithic-102-Zoo-Lean4
t=json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/tree_Monolithic-102-Zoo-Lean4.json"))
FILES["Monolithic-102-Zoo-Lean4"] += [x["path"] for x in t["tree"] if x["type"]=="blob" and x["path"].startswith("scripts/") and x["path"] not in FILES["Monolithic-102-Zoo-Lean4"]]

def get(item):
    repo,path=item
    url=f"https://raw.githubusercontent.com/enuminous/{repo}/main/{path}"
    dest=os.path.join(RAW,repo,path)
    os.makedirs(os.path.dirname(dest),exist_ok=True)
    p=subprocess.run(["curl","-sS","-f","-L","-o",dest,url],capture_output=True,text=True)
    if p.returncode!=0:
        return "MISS "+repo+"/"+path
    return f"OK {repo}/{path} {os.path.getsize(dest)}"

jobs=[(r,p) for r,ps in FILES.items() for p in ps]
ok=0
with ThreadPoolExecutor(max_workers=16) as ex:
    for f in as_completed([ex.submit(get,j) for j in jobs]):
        s=f.result()
        if s.startswith("MISS"): print(s)
        else: ok+=1
print("downloaded",ok,"/",len(jobs))
