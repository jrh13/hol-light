#!/bin/bash
# Check the HOLLIGHT_VERBOSE setting. Built with HOLLIGHT_VERBOSE=0,
# 'verbose' and 'report_timing' must be initially false, so that the
# informative output (remark) and timing reports (time) are printed neither
# while the core library is loaded nor afterwards. Built with
# HOLLIGHT_VERBOSE=1 (the default), that output must be printed, which also
# makes sure that the checks of HOLLIGHT_VERBOSE=0 are not passing
# vacuously. The environment variable HOLLIGHT_VERBOSE must override the
# build setting.
#
# This is checked for hol.sh and, in a HOLLIGHT_USE_MODULE=1 build, for a
# unit test program linked with hol_lib, which is run without hol.sh. The
# setting saved in config.mk is restored at the end.
set -xe

saved=$(sed -n 's/^HOLLIGHT_VERBOSE=//p' config.mk 2>/dev/null | head -n 1)
use_module=$(sed -n 's/^HOLLIGHT_USE_MODULE=//p' config.mk 2>/dev/null | head -n 1)
dir=$(mktemp -d)
trap 'rm -r "$dir"; make HOLLIGHT_VERBOSE="${saved:-1}" > /dev/null' EXIT

build() {
  make HOLLIGHT_VERBOSE=$1
  grep -x "HOLLIGHT_VERBOSE=$1" hol_config.ml
  grep -x "# HOLLIGHT_VERBOSE=$1" hol.sh
  ./hol.sh -help | grep -E "^ +HOLLIGHT_VERBOSE=$1 "
}

# load <name> <true|false> [environment]: load HOL Light through hol.sh with
# the given environment, check that both flags have the given value after
# loading, and then call MESON through time. The log is in $dir/<name>.txt,
# and the part of it after loading in $dir/<name>-after.txt.
load() {
  name=$1; flags=$2; shift 2
  echo 'Printf.printf "flags after loading: %b %b\n%!"
          !verbose !report_timing;;
        time (MESON[]) `(?x:num. P x) ==> (?y. P y)`;;' |
    env "$@" ./hol.sh 2>&1 | tee "$dir/$name.txt"
  grep -F "flags after loading: $flags $flags" "$dir/$name.txt"
  sed -n '/flags after loading:/,$p' "$dir/$name.txt" > "$dir/$name-after.txt"
}

# The informative output must (or must not) be in the log $dir/<name>.txt.
# The progress output of MESON ("solved at ...") and of the Groebner basis
# procedure ("... basis elements and ... critical pairs") is printed through
# remark, and the core library times a few steps using time ("CPU time
# (user): ...").
loud() {
  grep -F "solved at" "$dir/$1.txt"
  grep -F "critical pairs" "$dir/$1.txt"
  grep -F "CPU time (user):" "$dir/$1.txt"
}
quiet() {
  if grep -F "solved at" "$dir/$1.txt"; then exit 1; fi
  if grep -F "critical pairs" "$dir/$1.txt"; then exit 1; fi
  if grep -F "CPU time (user):" "$dir/$1.txt"; then exit 1; fi
}
# The same for the MESON call after loading, which prints no Groebner output.
loud_after() {
  grep -F "solved at" "$dir/$1-after.txt"
  grep -F "CPU time (user):" "$dir/$1-after.txt"
}

# Run the programs of a unit test (which does not use MESON itself) linked
# with hol_lib, with the environment given as arguments.
unit_test() {
  name=$1; shift
  for t in UnitTests/parser_tests.native UnitTests/parser_tests.byte; do
    env "$@" ./$t 2>&1 | tee "$dir/$name-$(basename $t).txt"
  done
}
unit_test_loud() {
  loud "$1-parser_tests.native"; loud "$1-parser_tests.byte"
}
unit_test_quiet() {
  quiet "$1-parser_tests.native"; quiet "$1-parser_tests.byte"
}

build 1
load hol1 true
loud hol1; loud_after hol1
if [ "$use_module" = 1 ]; then
  unit_test unit1; unit_test_loud unit1
  unit_test unit1-env0 HOLLIGHT_VERBOSE=0; unit_test_quiet unit1-env0
fi

build 0
load hol0 false
quiet hol0
load hol0-env1 true HOLLIGHT_VERBOSE=1
loud hol0-env1; loud_after hol0-env1
if [ "$use_module" = 1 ]; then
  unit_test unit0; unit_test_quiet unit0
  unit_test unit0-env1 HOLLIGHT_VERBOSE=1; unit_test_loud unit0-env1
fi
