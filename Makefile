ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
SBCL ?= sbcl
SBCL_RUNTIME := --dynamic-space-size 16GB --control-stack-size 64MB
KLEAN := $(ROOT)/build/klean
STD ?= $(ROOT)/reference/nano-lean/.local/std-v4.34.1.ndjson
NANO_LEAN ?= $(ROOT)/reference/nano-lean/target/release/nl-fast
OUT ?= $(ROOT)/out

.PHONY: all build test fixtures mutate check-std profile-std perf-nano-lean clean

all: build

# asdf:make dumps build/klean (program-op). The system is compiled in a
# separate process first: compiling leaves garbage scattered over the heap,
# which would otherwise be saved into the executable as zero pages.
build: $(KLEAN)

$(KLEAN): $(wildcard $(ROOT)/src/*.lisp) $(ROOT)/klean.asd
	@mkdir -p $(ROOT)/build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/klean.asd")' \
	  --eval '(asdf:compile-system :klean)'
	$(SBCL) $(SBCL_RUNTIME) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/klean.asd")' \
	  --eval '(asdf:make :klean)'
	@test -x $(KLEAN)

test: fixtures mutate

# Golden verdicts from nano-lean's test fixtures.
fixtures: build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/klean.asd")' \
	  --eval '(asdf:test-system :klean)'

# Soundness smoke test: corrupted declarations must be rejected.
mutate: build
	@mkdir -p $(OUT)
	head -200000 $(STD) > $(OUT)/head200k.ndjson
	python3 $(ROOT)/tests/mutate.py $(KLEAN) $(OUT)/head200k.ndjson $(OUT) 40

# Check the whole Std export.
check-std: build
	@mkdir -p $(OUT)
	/usr/bin/time -v -o $(OUT)/klean-std.time.txt $(KLEAN) $(STD) 2>&1 | tee $(OUT)/klean-std.log

# Statistical profile of klean with sb-sprof (cpu mode).
profile-std: build
	@mkdir -p $(OUT)
	$(KLEAN) --profile $(OUT)/klean-std.sprof.txt $(STD) 2>&1 | tee $(OUT)/klean-std.sprof.log

# perf profile of nano-lean on the same input, single worker.
perf-nano-lean:
	@mkdir -p $(OUT)
	perf record -F 999 -g -e cycles:u -o $(OUT)/nano-lean-std.perf.data -- \
	  /usr/bin/time -v -o $(OUT)/nano-lean-std.time.txt $(NANO_LEAN) --no-cache -j 1 $(STD)
	perf report -i $(OUT)/nano-lean-std.perf.data --stdio --no-children \
	  --sort dso,symbol --percent-limit 0.5 > $(OUT)/nano-lean-std.perf-report.txt

clean:
	rm -rf $(ROOT)/build
