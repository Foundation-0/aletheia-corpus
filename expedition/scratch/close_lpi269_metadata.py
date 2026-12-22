import pathlib, re

ledger = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md")
txt = ledger.read_text(encoding="utf-8")
old_txt = txt
txt = re.sub(
    r"(LPI-269[^\n]*)\bALIVE\b",
    r"\1VERIFIED",
    txt,
    count=1,
)
if txt != old_txt:
    ledger.write_text(txt, encoding="utf-8")
    print("PI_IDEAS_LEDGER: LPI-269 -> VERIFIED")
else:
    print("PI_IDEAS_LEDGER: no ALIVE match on LPI-269 line")

queue = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md")
qtxt = queue.read_text(encoding="utf-8")
old_q = qtxt
qtxt = re.sub(
    r"(EXP-Q-LPI269[^\n]*)\b(OPEN|IN_PROGRESS|ACTIVE|RUNNING|QUEUED)\b",
    r"\1DONE",
    qtxt,
    count=1,
)
if qtxt != old_q:
    queue.write_text(qtxt, encoding="utf-8")
    print("EXPERIMENTATION_QUEUE: EXP-Q-LPI269 -> DONE")
else:
    print("EXPERIMENTATION_QUEUE: no open status match on EXP-Q-LPI269 line")
