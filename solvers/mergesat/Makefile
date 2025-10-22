###################################################################################################
CXX=g++
.PHONY: fuzz clean distclean

# Flags for AddressSanitizer and UndefinedBehaviorSanitizer (SANFLAGS)
# We want these for fuzzing.
SANFLAGS := -fsanitize=address -fsanitize=undefined -fsanitize-recover=all

# Flags for code coverage (COVFLAGS)
COVFLAGS := -g -O0 -fno-omit-frame-pointer -fno-optimize-sibling-calls -ftest-coverage -fprofile-arcs

# Target file name
MINISAT      = mergesat

# Support more customization
CXX_EXTRA_FLAGS ?=
LD_EXTRA_FLAGS ?=

# Base CXXFLAGS
MINISAT_CXXFLAGS = -I. -Iminisat -D __STDC_LIMIT_MACROS -D __STDC_FORMAT_MACROS
MINISAT_CXXFLAGS += -Wall -Wextra -pedantic -Wno-unused-but-set-variable
MINISAT_CXXFLAGS += -Wno-unused-parameter
MINISAT_CXXFLAGS += -std=c++11 $(CXX_EXTRA_FLAGS)
# Add SANFLAGS and COVFLAGS to CXXFLAGS for compilation
MINISAT_CXXFLAGS += $(SANFLAGS) $(COVFLAGS)

# Base LDFLAGS
MINISAT_LDFLAGS  = -Wall $(LD_EXTRA_FLAGS)
# Add SANFLAGS and COVFLAGS to LDFLAGS for linking
MINISAT_LDFLAGS  += $(SANFLAGS) $(COVFLAGS)

# Build only the 'simp' (simple) version of the solver for fuzzing.
BUILD_TYPE=simp

ECHO=@echo
ifeq ($(VERB),)
VERB=@
else
VERB=
endif

SRCS = $(wildcard minisat/core/*.cc) $(wildcard minisat/simp/*.cc) $(wildcard minisat/utils/*.cc)
HDRS = $(wildcard minisat/mtl/*.h) $(wildcard minisat/core/*.h) $(wildcard minisat/simp/*.h) $(wildcard minisat/utils/*.h)
# Object files will be in the same directory as source files.
OBJS = $(filter-out %Main.o, $(SRCS:.cc=.o))
# The main executable object file
MAIN_OBJ = minisat/$(BUILD_TYPE)/Main.o

# The final executable name
TARGET_BIN = $(MINISAT)

all: $(TARGET_BIN)

fuzz: $(MAIN_OBJ) $(OBJS)
	$(ECHO) Linking Binary: $(TARGET_BIN)
	$(VERB) $(CXX) $^ $(MINISAT_LDFLAGS) $(LDFLAGS) -o $(TARGET_BIN)

## Compile rule (unified for ASan/UBSan and coverage)
%.o: %.cc
	$(ECHO) Compiling: $@
	$(VERB) $(CXX) $(MINISAT_CXXFLAGS) $(CXXFLAGS) -c -o $@ $< -MMD -MF $*.d

## Clean rule
clean:
	$(ECHO) Cleaning project...
	$(VERB) rm -f $(SRCS:.cc=.o) $(SRCS:.cc=.d) $(TARGET_BIN)
	$(VERB) rm -f $(MAIN_OBJ) # Remove the main object file specifically
	$(VERB) find . -name "*.gcno" -delete
	$(VERB) find . -name "*.gcda" -delete # Also remove gcda files for coverage
	$(VERB) find . -name "*.gcov" -delete
	$(VERB) find . -name "*.profdata" -delete
	$(VERB) find . -name "mergesat" -delete
	$(VERB) find . -name "*.d" -delete
	$(VERB) find . -name "*.o" -delete # Ensure all object files are removed (redundant but safe)

distclean:	clean
	# No config.mk is generated or used in this simplified setup.

## Include generated dependencies (optional for fuzzing, but good practice)
-include $(SRCS:.cc=.d)
