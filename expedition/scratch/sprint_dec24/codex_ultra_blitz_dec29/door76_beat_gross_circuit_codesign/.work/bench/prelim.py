from pathlib import Path
s=Path("bench/present.py").read_text().replace("if paired(*args):","if False:")
exec(compile(s,'bench/present.py','exec'),dict(__file__='bench/present.py',__name__='__main__'))
