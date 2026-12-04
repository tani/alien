ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
SBCL ?= sbcl
SBCL_RUNTIME := --dynamic-space-size 16GB --control-stack-size 64MB
BIN := $(ROOT)/build/clean
STD ?= $(ROOT)/reference/nano-lean/.local/std-v4.34.1.ndjson
NANO_LEAN ?= $(ROOT)/reference/nano-lean/target/release/nl-fast
OUT ?= $(ROOT)/out

.PHONY: all build build-nbe test fixtures mutate check-std profile-std perf-nano-lean clean

all: build

# asdf:make dumps build/clean (program-op). The system is compiled in a
# separate process first: compiling leaves garbage scattered over the heap,
# which would otherwise be saved into the executable as zero pages.
build: $(BIN)

$(BIN): $(wildcard $(ROOT)/src/*.lisp) $(ROOT)/clean.asd
	@mkdir -p $(ROOT)/build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean.asd")' \
	  --eval '(asdf:compile-system :clean)'
	$(SBCL) $(SBCL_RUNTIME) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean.asd")' \
	  --eval '(asdf:make :clean)'
	@test -x $(BIN)

NBE_BIN := $(ROOT)/build/clean-nbe

build-nbe: $(NBE_BIN)

$(NBE_BIN): $(wildcard $(ROOT)/src/*.lisp) $(wildcard $(ROOT)/src/nbe/*.lisp) $(ROOT)/clean.asd $(ROOT)/clean-nbe.asd
	@mkdir -p $(ROOT)/build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean.asd")' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean-nbe.asd")' \
	  --eval '(asdf:compile-system :clean-nbe)'
	$(SBCL) $(SBCL_RUNTIME) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean.asd")' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean-nbe.asd")' \
	  --eval '(asdf:make :clean-nbe)'
	@test -x $(NBE_BIN)

test: fixtures mutate

# Golden verdicts from nano-lean's test fixtures.
fixtures: build
	$(SBCL) --non-interactive --eval '(require :asdf)' \
	  --eval '(asdf:load-asd #p"$(ROOT)/clean.asd")' \
	  --eval '(asdf:test-system :clean)'

# Soundness smoke test: corrupted declarations must be rejected.
mutate: build
	@mkdir -p $(OUT)
	head -200000 $(STD) > $(OUT)/head200k.ndjson
	python3 $(ROOT)/tests/mutate.py $(BIN) $(OUT)/head200k.ndjson $(OUT) 40

# Check the whole Std export.
check-std: build
	@mkdir -p $(OUT)
	/usr/bin/time -v -o $(OUT)/clean-std.time.txt $(BIN) $(STD) 2>&1 | tee $(OUT)/clean-std.log

# Statistical profile of clean with sb-sprof (cpu mode).
profile-std: build
	@mkdir -p $(OUT)
	$(BIN) --profile $(OUT)/clean-std.sprof.txt $(STD) 2>&1 | tee $(OUT)/clean-std.sprof.log

# perf profile of nano-lean on the same input, single worker.
perf-nano-lean:
	@mkdir -p $(OUT)
	perf record -F 999 -g -e cycles:u -o $(OUT)/nano-lean-std.perf.data -- \
	  /usr/bin/time -v -o $(OUT)/nano-lean-std.time.txt $(NANO_LEAN) --no-cache -j 1 $(STD)
	perf report -i $(OUT)/nano-lean-std.perf.data --stdio --no-children \
	  --sort dso,symbol --percent-limit 0.5 > $(OUT)/nano-lean-std.perf-report.txt

clean:
	rm -rf $(ROOT)/build
