# The checker of designs, the executable `checker` of the theory (`Export.Main`), built for
# WebAssembly as the Worker of `applications/checker` runs it: `checker.mjs`, the ES-module glue of
# Emscripten for the web, and `checker.wasm` beside it, both in `applications/checker/build`.
#
#   make -C applications/checker/wasm -j<jobs>
#
# Inputs, on PATH or already made:
#
# - elan, with the toolchain that `theory/lean-toolchain` names, which fixes the version of Lean
#   every other input is taken at;
# - Emscripten 7.0.1: `emcc`, `em++` and `emar`;
# - git, which fetches the sources of Lean and of libuv at their tags;
# - the C that Lake writes into `theory/.lake/build/ir` for every module of the package that the
#   checker imports, by `lake build Export checker` in `theory`, whose modules `lake query` lists.
#
# Everything else the recipe makes in `applications/checker/build/wasm`, which nothing commits:
#
# - the sources of Lean at the tag of the toolchain, `src` alone, with `lean4-wasm.patch` applied;
# - the sources of libuv at the tag that `src/CMakeLists.txt` of Lean builds for Emscripten;
# - the headers that CMake configures for a build of Lean from their templates in `src`;
# - the C of the library of Lean, the modules of Init, Std, Lean and LeanExport, which the release
#   binaries are built from and no release ships: the toolchain compiles every module to C with
#   its own `lean -c` against its own .olean files. It takes the longest and depends on the tag
#   alone, so it is kept between builds, and `LIBRARY_C=<directory>` takes it from elsewhere;
# - the libraries of the runtime, the kernel, the library and libuv for wasm32, and the link.

CHECKER := $(abspath $(dir $(lastword $(MAKEFILE_LIST)))/..)
THEORY := $(abspath $(CHECKER)/../../theory)
BUILD := $(CHECKER)/build
WORK := $(BUILD)/wasm
OBJ := $(WORK)/obj
LIB := $(WORK)/lib

LEAN := $(shell cd $(THEORY) && elan which lean)
LEAN_VERSION := $(shell $(LEAN) --short-version)
LEAN_GITHASH := $(shell $(LEAN) --githash)
LEAN_SOURCES := $(WORK)/lean4
SRC := $(LEAN_SOURCES)/src
LIBRARY_C ?= $(WORK)/library
LIBUV := $(WORK)/libuv
# The tag of libuv that `src/CMakeLists.txt` of Lean fetches for Emscripten, read once the sources are there.
LIBUV_TAG = $(shell sed -n '/GIT_REPOSITORY https:\/\/github.com\/libuv\/libuv/,/GIT_TAG/s/^ *GIT_TAG //p' $(SRC)/CMakeLists.txt)
IR := $(THEORY)/.lake/build/ir

EMSCRIPTEN_VERSION := 7.0.1
ifneq ($(firstword $(subst -, ,$(shell emcc -dumpversion))),$(EMSCRIPTEN_VERSION))
$(error Emscripten $(EMSCRIPTEN_VERSION) is needed, and `emcc -dumpversion` gives $(shell emcc -dumpversion))
endif
# Emscripten's own cache of its system libraries, built on the first link, in the build unless set.
EM_CACHE ?= $(WORK)/emscripten
export EM_CACHE

# The flags `src/CMakeLists.txt` of Lean sets for a release built by Emscripten, `-O3`, `-DNDEBUG`,
# `-ffp-contract=off`, `-fwasm-exceptions` and `-DLEAN_EMSCRIPTEN`, without the `-pthread` of its
# `EMSCRIPTEN_SETTINGS`, as a Worker runs one thread, and without its `-flto`. `LEAN_EMSCRIPTEN`
# reaches the C of the library too: `lean.h` then splits every 64-bit scalar of a closed term, such
# as the hash of a `Name`, into two words of 32 bits, as the C that `lean -c` writes expects.
COMMON := -O3 -DNDEBUG -ffp-contract=off -fwasm-exceptions -DLEAN_EMSCRIPTEN
CXXFLAGS := $(COMMON) -std=c++20 -DLEAN_EXPORTING -DLEAN_BUILD_TYPE=\"Release\" -Wno-deprecated-declarations \
  -I$(SRC) -I$(WORK) -I$(WORK)/include -I$(SRC)/include -I$(LIBUV)/include
CFLAGS := $(COMMON) -I$(WORK)/include -I$(SRC)/include
# The definitions the CMakeLists.txt of libuv sets on every system but Windows.
UVFLAGS := -O2 -DNDEBUG -D_FILE_OFFSET_BITS=64 -D_LARGEFILE_SOURCE -I$(LIBUV)/include -I$(LIBUV)/src

# The sources of the CMakeLists.txt in `src/runtime`, `src/util`, `src/kernel`, `src/library` and
# `src/library/constructions` of Lean.
RUNTIME := debug thread mpz utf8 object apply exception interrupt memory stackinfo compact init_module io \
  hash byteslice platform alloc allocprof sharecommon stack_overflow process object_ref mpn mutex libuv \
  uv/net_addr uv/event_loop uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal openssl cadical
UTIL := name escaped init_module timeit name_generator kvmap options option_declarations
KERNEL := level expr expr_eq_fn for_each_fn replace_fn abstract instantiate local_ctx declaration environment \
  type_checker init_module quot inductive trace
LIBRARY := expr_lt constants module dynlib util print init_module profiling time_task formatter \
  elab_environment init_attribute llvm ir_interpreter instantiate_mvars
CONSTRUCTIONS := cases_on init_module util
# The sources the CMakeLists.txt of libuv compiles on every system but Windows, and
# `src/unix/no-proctitle.c`, which libuv ships and the patch of libuv in `src/CMakeLists.txt` of
# Lean adds for Emscripten.
UV := fs-poll idna inet random strscpy strtok thread-common threadpool timer uv-common uv-data-getter-setters \
  version unix/async unix/core unix/dl unix/fs unix/getaddrinfo unix/getnameinfo unix/loop-watcher unix/loop \
  unix/pipe unix/poll unix/process unix/random-devurandom unix/signal unix/stream unix/tcp unix/thread unix/tty \
  unix/udp unix/no-proctitle

HEADERS := $(WORK)/include/lean/version.h $(WORK)/include/lean/config.h $(WORK)/githash.h

# Every module of the library, listed once the sources are there: make makes the list, then reads
# this file again.
include $(WORK)/modules.mk

# The C of the checker, which Lake writes for its main and every module of the package it imports.
# The imports that Lake lists hold those of `meta import` as well, such as Mathlib, whose C lies in
# the packages and which no program initializes, so the list keeps the modules of the package alone.
CHECKER_MODULES := Export.Main $(shell cd $(THEORY) && lake query +Export.Main:transImports 2>/dev/null)
CHECKER_C := $(patsubst $(IR)/%.c,%,$(wildcard $(foreach module,$(CHECKER_MODULES),$(IR)/$(subst .,/,$(module)).c)))
ifeq ($(filter Export/Main,$(CHECKER_C)),)
$(error No C of the checker in $(IR): run `lake build Export checker` in theory first)
endif

all: $(BUILD)/checker.mjs

# The link: the main of the checker and the libraries, the minimal initialization of Lean ahead of
# `libleancpp.a`, as upstream links `leanchecker-paranoid`, so that the C++ side initializes only
# the modules it calls into. `INVOKE_RUN=0` and `EXIT_RUNTIME=0` keep the instance alive between
# calls of `main`, so the image it holds stays loaded; `ENVIRONMENT=web` leaves out every path of
# the glue for Node.js and workers, which the Worker does not take. `--fatal-warnings` fails the link
# on every warning of wasm-ld, as it links a call through a signature that differs to a trap and
# only warns of it.
$(BUILD)/checker.mjs: $(CHECKER_C:%=$(OBJ)/checker/%.o) $(LIB)/libinitialize_minimal.a $(LIB)/libstdlib.a \
  $(LIB)/libleancpp.a $(LIB)/libleanrt.a $(LIB)/libuv.a
	em++ $(COMMON) $(filter %.o,$^) -L$(LIB) -linitialize_minimal -lstdlib -lleancpp -lleanrt -luv -Wl,--fatal-warnings \
	  -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=8MB -sMODULARIZE=1 -sEXPORT_ES6=1 \
	  -sINVOKE_RUN=0 -sEXIT_RUNTIME=0 -sEXPORTED_RUNTIME_METHODS=FS,callMain -sENVIRONMENT=web -o $@

$(LEAN_SOURCES)/.patched: lean4-wasm.patch
	rm -rf $(LEAN_SOURCES)
	git -c advice.detachedHead=false clone --quiet --depth 1 --branch v$(LEAN_VERSION) --filter=blob:none --sparse \
	  https://github.com/leanprover/lean4 $(LEAN_SOURCES)
	git -C $(LEAN_SOURCES) sparse-checkout set src
	test "$$(git -C $(LEAN_SOURCES) rev-parse HEAD)" = $(LEAN_GITHASH)
	git -C $(LEAN_SOURCES) apply $(CURDIR)/lean4-wasm.patch
	touch $@

$(LIBUV)/.fetched: | $(LEAN_SOURCES)/.patched
	rm -rf $(LIBUV)
	git -c advice.detachedHead=false clone --quiet --depth 1 --branch $(LIBUV_TAG) https://github.com/libuv/libuv $(LIBUV)
	touch $@

# Every source of libuv is there once libuv is fetched.
$(LIBUV)/src/%.c: | $(LIBUV)/.fetched ;

$(WORK)/modules.mk: | $(LEAN_SOURCES)/.patched
	cd $(SRC) && find Init Std Lean LeanExport Init.lean Std.lean Lean.lean LeanExport.lean -name '*.lean' \
	  | sed 's/\.lean$$//' | sort | sed 's/^/MODULES += /' > $@

# The headers as CMake configures them for a release of the toolchain's version for wasm32, built
# without mimalloc.
$(WORK)/include/lean/version.h: | $(LEAN_SOURCES)/.patched
	@mkdir -p $(@D)
	sed -e 's/@LEAN_VERSION_MAJOR@/$(word 1,$(subst ., ,$(LEAN_VERSION)))/' \
	  -e 's/@LEAN_VERSION_MINOR@/$(word 2,$(subst ., ,$(LEAN_VERSION)))/' \
	  -e 's/@LEAN_VERSION_PATCH@/$(word 3,$(subst ., ,$(LEAN_VERSION)))/' \
	  -e 's/@LEAN_VERSION_IS_RELEASE@/1/' -e 's/@LEAN_SPECIAL_VERSION_DESC@//' \
	  -e 's/@LEAN_VERSION_STRING@/$(LEAN_VERSION)/' -e 's/@LEAN_PLATFORM_TARGET@/wasm32-unknown-emscripten/' \
	  -e 's|@LEAN_MANUAL_ROOT@|https://lean-lang.org/doc/reference/$(LEAN_VERSION)/|' $(SRC)/version.h.in > $@

$(WORK)/include/lean/config.h: | $(LEAN_SOURCES)/.patched
	@mkdir -p $(@D)
	sed -e 's/@LEAN_MIMALLOC@//' -e 's/@LEAN_IS_STAGE0@/#define LEAN_IS_STAGE0 0/' $(SRC)/config.h.in > $@

$(WORK)/githash.h: | $(LEAN_SOURCES)/.patched
	sed -e 's/@GIT_SHA1@/$(LEAN_GITHASH)/' $(SRC)/githash.h.in > $@

# The flags `util/ffi.cpp` reports to `leanc`, which the checker never runs.
$(WORK)/util/ffi.cpp: | $(LEAN_SOURCES)/.patched
	@mkdir -p $(@D)
	sed -e 's/@[A-Z_]*@//g' $(SRC)/util/ffi.cpp > $@

$(LIBRARY_C)/%.c: | $(LEAN_SOURCES)/.patched
	@mkdir -p $(@D)
	cd $(SRC) && $(LEAN) --root=. -c $@.tmp $*.lean
	mv $@.tmp $@

$(OBJ)/stdlib/%.o: $(LIBRARY_C)/%.c | $(HEADERS)
	@mkdir -p $(@D)
	@emcc $(CFLAGS) -c $< -o $@

$(OBJ)/checker/%.o: $(IR)/%.c | $(HEADERS)
	@mkdir -p $(@D)
	emcc $(CFLAGS) -c $< -o $@

$(OBJ)/util/ffi.o: $(WORK)/util/ffi.cpp | $(HEADERS) $(LIBUV)/.fetched
	@mkdir -p $(@D)
	em++ $(CXXFLAGS) -c $< -o $@

$(OBJ)/initialize/init_minimal.o: $(SRC)/initialize/init.cpp | $(HEADERS) $(LIBUV)/.fetched
	@mkdir -p $(@D)
	em++ $(CXXFLAGS) -DLEAN_MINIMAL_CORE_INIT -c $< -o $@

$(OBJ)/lean/%.o: $(SRC)/%.cpp | $(HEADERS) $(LIBUV)/.fetched
	@mkdir -p $(@D)
	em++ $(CXXFLAGS) -c $< -o $@

$(OBJ)/uv/%.o: $(LIBUV)/src/%.c | $(LIBUV)/.fetched
	@mkdir -p $(@D)
	emcc $(UVFLAGS) -c $< -o $@

$(LIB)/libleanrt.a: $(RUNTIME:%=$(OBJ)/lean/runtime/%.o)
$(LIB)/libleancpp.a: $(UTIL:%=$(OBJ)/lean/util/%.o) $(OBJ)/util/ffi.o $(KERNEL:%=$(OBJ)/lean/kernel/%.o) \
  $(LIBRARY:%=$(OBJ)/lean/library/%.o) $(CONSTRUCTIONS:%=$(OBJ)/lean/library/constructions/%.o)
$(LIB)/libinitialize_minimal.a: $(OBJ)/initialize/init_minimal.o
$(LIB)/libuv.a: $(UV:%=$(OBJ)/uv/%.o)
$(LIB)/libstdlib.a: $(MODULES:%=$(OBJ)/stdlib/%.o)
$(LIB)/%.a:
	@mkdir -p $(@D)
	rm -f $@
	emar rcs $@ $^

# The sources, the C of the library and the objects are kept once made, however they were reached.
.SECONDARY:
.PHONY: all
