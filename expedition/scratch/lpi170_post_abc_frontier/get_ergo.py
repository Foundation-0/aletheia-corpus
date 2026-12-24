import json, pathlib
db = json.loads((pathlib.Path.home()/".gemini/config/plugins/aletheia-research/data/model_pareto_db.json").read_text())
for m in db["models"]:
    if "ergo" in json.dumps(m).lower():
        print(json.dumps({k: m.get(k) for k in ("id", "cli", "model_arg", "status", "canonical_launcher")}, indent=2))
