from pathlib import Path
p=Path('results/registration/PROTOCOL.txt')
s=p.read_text()
text=s.replace('\n* ','\n\n* ').replace('\n\n\n* ','\n\n* ').replace(' Use the full activation Gram','\n\n  Use the full activation Gram').replace(' Reflect all BEST','\n\n  Reflect all BEST')
assert s.split()==text.split()
out=Path('PROTOCOL.md')
if out.is_symlink():out.unlink()
out.write_text(text)
