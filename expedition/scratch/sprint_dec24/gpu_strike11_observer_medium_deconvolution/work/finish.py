from pathlib import Path
p=Path("report.py")
t=p.read_text().replace('No candidate was retimed.', 'No candidate was retimed. The first seed 11 admission was refused for a concurrent host job before launch. work/resume.sh resumed with the three untouched seeds after the conflict cleared.')
t=t.replace('The ranges include setup through teardown as well as measured requests and timed warmups.', 'The second table includes setup through teardown as well as measured requests and timed warmups. The sample count includes brackets.')
p.write_text(t)
