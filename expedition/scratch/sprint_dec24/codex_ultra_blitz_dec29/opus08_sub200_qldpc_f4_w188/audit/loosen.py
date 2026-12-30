import re

def loosen(path):
    lines = open(path).read().splitlines()
    out = []
    prev_blank = True
    for i, l in enumerate(lines):
        is_item = l.startswith("- ")
        if is_item and not prev_blank and out and out[-1].strip():
            out.append("")
        out.append(l)
        prev_blank = (l.strip() == "")
    open(path, "w").write("\n".join(out) + "\n")

loosen("audit/prB/pkg/README.md")
loosen("audit/prA/pkg/README.md")
print("loosened")
