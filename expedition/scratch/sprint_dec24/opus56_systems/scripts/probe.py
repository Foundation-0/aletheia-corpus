import sys, time, tempfile, json
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from aletheia import sop12_guard as s, law2b_rescue_guard as l
def t(name, f):
    a=time.perf_counter()
    try: r=f()
    except Exception as e: r=f"{type(e).__name__} {getattr(e,'code','')} {str(e)[:140]}"
    print(f"[{time.perf_counter()-a:6.2f}s] {name}: {str(r)[:330]}")
H=Path.home()
board=H/".gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/swarm/board.jsonl"
keep=lambda r:{k:r[k] for k in r if k in("status","risk_score","scanned_messages","scanned_replies","finding_count","scanned_rows","scanned_falsified_rows","evidence")}
t("live board",lambda:keep(s.diagnose_sop12_board(board)))
log=H/"Projects/expedition/verification/AUDIT_LOG.md"
t("live audit log",lambda:keep(l.diagnose_law2b_audit_log(log)))
for q in ("Should we dispatch a worker for this?","Do you want me to queue this?","Shall we queue it?","Would you like us to spawn a probe?","Let me know if I should dispatch a worker.","Happy to queue this if you agree.","Want me to queue this and publish to HF?","Ready when you are.","Should I go ahead?"):
    r=s.detect_confirmation_stall(q); print("  ",r["status"],r["reason_code"],"|",q)
with tempfile.TemporaryDirectory() as td:
    td=Path(td)
    t("sop12 expedition-dir only",lambda:keep(s.check_sop12_pattern(td)))
    head="| id | a | b | claim | oracle | detail | result | verdict |\n|---|---|---|---|---|---|---|---|\n"
    good="| A1 | x | y | near-miss, wins 1 regime | c | d | e | FALSIFIED |\n"
    rows={"plain":good,"escaped pipe":good.replace("| c |",r"| p \| q |"),"code pipe":good.replace("| c |","| `p|q` |"),"empty first cell":good.replace("| A1 |","||"),"u2028 in row":good.replace(" c "," c\u2028 "),"mixed verdict":good.replace("FALSIFIED |","NOT FALSIFIED in arm A; FALSIFIED in arm B |"),"prereg":good.replace("FALSIFIED |","PREREGISTERED |")}
    for n,row in rows.items():
        p=td/"L.md"; p.write_text(head+row,encoding="utf-8"); t("audit "+n,lambda:keep(l.diagnose_law2b_audit_log(p)))
    (td/"torn.jsonl").write_text(json.dumps({"seq":1,"agent":"coordinator","text":"hi"})+'\n{"seq":2,"agent":"coor')
    t("torn last line",lambda:keep(s.diagnose_sop12_board(td/"torn.jsonl")))
