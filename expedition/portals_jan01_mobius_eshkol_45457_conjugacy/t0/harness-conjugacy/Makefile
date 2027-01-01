SHELL := /bin/sh
# Respect the user's PATH and fall back to Elan in non-login shells.
export LAKE := $(shell command -v lake || echo "$(HOME)/.elan/bin/lake")

PAPER_FILES := $(sort $(wildcard paper/*.tex paper/*.bib paper/*.sty)) paper/main.pdf

.PHONY: all check demo paper verify-paper arxiv clean
all: check paper

check:
	"$(LAKE)" build
	"$(LAKE)" env lean -DwarningAsError=true Demo.lean
	"$(LAKE)" env lean -DwarningAsError=true ConjugacyCheck.lean > verification.log || { cat verification.log; exit 1; }
	python3 scripts/audit.py

demo:
	"$(LAKE)" build HarnessLisp.RichLive HarnessLisp.RichRunner
	"$(LAKE)" env lean -DwarningAsError=true Demo.lean

paper:
	cd paper && TZ=UTC SOURCE_DATE_EPOCH=1798588800 latexmk -g -pdf -halt-on-error -file-line-error -interaction=nonstopmode main.tex
	@if grep -E 'Overfull|undefined references|Citation .* undefined|Reference .* undefined|Missing character:' paper/main.log; then exit 1; fi
	shasum -a 256 $(PAPER_FILES) > paper/SHA256SUMS

# Check the published source/PDF set before a different TeX installation rebuilds it.
verify-paper:
	shasum -a 256 $(PAPER_FILES) | diff -u paper/SHA256SUMS -

arxiv: paper
	cd paper && python3 -m zipfile -c ../harness-conjugacy-arxiv.zip \
		main.tex model.tex reference.tex specialization.tex matching.tex \
		boundary.tex reduction.tex recovery.tex costs.tex artifact.tex \
		arxiv.sty main.bbl

clean:
	cd paper && latexmk -c main.tex
	rm -f paper/main.bbl verification.log harness-conjugacy-arxiv.zip
