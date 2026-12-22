# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard NonnegativeSums/*.lean)
d = $(patsubst %,$(OUT)/NonnegativeSums/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call d,Audit): $(call d,Matching)
$(call d,Cases): $(call d,Ending)
$(call d,Classification): $(call d,Collisions)
$(call d,Ending): $(call d,Samples)
$(call d,Main): $(call d,Statement Three Two)
$(call d,PairMatchingStatement): $(call d,Statement)
$(call d,Matching): $(call d,PairMatchingStatement Theorems)
$(call d,Pairing): $(call d,Sampling Signs)
$(call d,Patterns): $(call d,Structure SmallCases)
$(call d,Samples): $(call d,Patterns)
$(call d,SmallCases): $(call d,Classification)
$(call d,Structure): $(call d,Pairing)
$(call d,Theorems): $(call d,Main)
$(call d,Three): $(call d,Cases)
$(call d,Two): $(call d,Cases)
.PHONY: all
