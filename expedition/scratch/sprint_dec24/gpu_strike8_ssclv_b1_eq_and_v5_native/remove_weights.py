from pathlib import Path
for name,expected in [("hybrid",808),("dense",952)]:
 p=Path("temporary")/name
 if p.is_symlink() or p.resolve().parent!=Path.cwd()/"temporary":raise ValueError(p)
 weights=list(p.glob("*.safetensors"))
 if len(weights)!=expected or not all(t.name.startswith(("eq1-","eq2-","eq3-","nf-")) for t in weights):raise ValueError(p)
 outputs=[*weights,p/"test.raw",p/"validation.raw"]
 print(p,len(outputs),sum(x.stat().st_size for x in outputs))
 for x in outputs:x.unlink()
 p.rmdir()
