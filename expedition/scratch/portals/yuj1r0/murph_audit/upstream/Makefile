PYTHON ?= python3
PDFLATEX ?= pdflatex
TEXFLAGS ?= -halt-on-error -interaction=nonstopmode
export PYTHONDONTWRITEBYTECODE=1

.PHONY: all paper notes examples test clean
all: check paper

.PHONY: check lean audit
lean:
	lake build

audit: lean
	$(PYTHON) scripts/check_lean.py
	lake env lean Audit.lean

check: test audit
	lake env lean examples/Deadline.lean
	lake env lean examples/Watch.lean

paper:
	cd paper && $(PDFLATEX) $(TEXFLAGS) murph-conjecture.tex && $(PDFLATEX) $(TEXFLAGS) murph-conjecture.tex && $(PDFLATEX) $(TEXFLAGS) murph-conjecture.tex

notes:
	@set -e; for file in notes/*/*.tex; do \
		(cd "$$(dirname "$$file")" && \
		$(PDFLATEX) $(TEXFLAGS) "$$(basename "$$file")" && \
		$(PDFLATEX) $(TEXFLAGS) "$$(basename "$$file")"); \
	done

examples:
	$(PYTHON) examples/run.py

test:
	$(PYTHON) -m unittest discover -s examples -v

clean:
	rm -f paper/murph-conjecture.aux paper/murph-conjecture.log paper/murph-conjecture.out
	rm -f notes/*/*.aux notes/*/*.log notes/*/*.out
