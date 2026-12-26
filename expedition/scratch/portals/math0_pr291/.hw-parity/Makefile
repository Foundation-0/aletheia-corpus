.DELETE_ON_ERROR:
all: lib/HasseWeilRat.olean
include deps.mk
lib/OAI/NumberTheory/BSD/RADCOM/%.olean: OPTS=-Dbackward.isDefEq.respectTransparency=false -Dbackward.inferInstanceAs.wrap.reuseSubInstances=false
lib/%.olean:
	@mkdir -p $(@D)
	@echo "$*"
	@lean -j2 -DautoImplicit=false $(OPTS) -o $@ $*.lean
