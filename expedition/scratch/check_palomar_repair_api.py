import re, urllib.request
req = urllib.request.Request("https://submit.palomar-registry.org/status.js", headers={"User-Agent": "Aletheia-Palomar-Check/1.0"})
js = urllib.request.urlopen(req, timeout=20).read().decode("utf-8", errors="replace")
for pat in (r"/api/repair", r"registration_consent", r"repair"):
    print(f"=== {pat} ===")
    for i, m in enumerate(re.finditer(pat, js)):
        if i >= 3:
            break
        s = max(0, m.start() - 100)
        e = min(len(js), m.end() + 260)
        print(" ", js[s:e].replace("\n", " "))
