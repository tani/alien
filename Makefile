ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
SBCL ?= sbcl
SBCL_RUNTIME := --dynamic-space-size 16GB --control-stack-size 64MB
BIN := $(ROOT)/build/alien
STD ?= $(ROOT)/reference/nano-lean/.local/std-v4.34.1.ndjson
NANO_LEAN ?= $(ROOT)/reference/nano-lean/target/release/nl-fast
OUT ?= $(ROOT)/out

.PHONY: all build test fixtures mutate check-std profile-std perf-nano-lean clean

all: build

# asdf:make dumps build/alien (program-op). The system is compiled in a
# separate process first: compiling leaves garbage scattered over the heap,
# which would otherwise be saved into the executable as zero pages.
build: $(BIN)

$(BIN): $(wildcard $(ROOT)/src/shared/*.lisp) $(wildcard $(ROOT)/src/inductive/*.lisp) $(wildcard $(ROOT)/src/io/*.lisp) $(wildcard $(ROOT)/src/cli/*.lisp) $(wildcard $(ROOT)/src/nbe/*.lisp) $(ROOT)/alien.asd
	@mkdir -p $(ROOT)/build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/alien.asd")' \
	  --eval '(asdf:compile-system :alien)'
	$(SBCL) $(SBCL_RUNTIME) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/alien.asd")' \
	  --eval '(asdf:make :alien)'
	@test -x $(BIN)

test: fixtures mutate

# Golden verdicts from nano-lean's test fixtures.
fixtures: build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/alien.asd")' \
	  --eval '(asdf:test-system :alien)'

# Soundness smoke test: corrupted declarations must be rejected.
mutate: build
	@mkdir -p $(OUT)
	head -200000 $(STD) > $(OUT)/head200k.ndjson
	python3 $(ROOT)/tests/mutate.py $(BIN) $(OUT)/head200k.ndjson $(OUT) 40

# Check the whole Std export.
check-std: build
	@mkdir -p $(OUT)
	/usr/bin/time -v -o $(OUT)/alien-std.time.txt $(BIN) $(STD) 2>&1 | tee $(OUT)/alien-std.log

# Statistical profile of alien with sb-sprof (cpu mode).
profile-std: build
	@mkdir -p $(OUT)
	$(BIN) --profile $(OUT)/alien-std.sprof.txt $(STD) 2>&1 | tee $(OUT)/alien-std.sprof.log

# Profile nano-lean single-threaded. For release comparisons, set NANO_LEAN to a scripts/pgo.sh build.
perf-nano-lean:
	@mkdir -p $(OUT)
	perf record -F 999 -g -e cycles:u -o $(OUT)/nano-lean-std.perf.data -- \
	  /usr/bin/time -v -o $(OUT)/nano-lean-std.time.txt $(NANO_LEAN) --no-cache --import-threads 1 -j 1 $(STD)
	perf report -i $(OUT)/nano-lean-std.perf.data --stdio --no-children \
	  --sort dso,symbol --percent-limit 0.5 > $(OUT)/nano-lean-std.perf-report.txt

clean:
	rm -rf $(ROOT)/build
