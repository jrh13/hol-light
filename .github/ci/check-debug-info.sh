#!/bin/bash
# Check that ocaml-hol honors HOLLIGHT_DEBUG_INFO (OCaml 4.14 and above): both
# the build setting, compiled into ocaml-hol through hol_config.ml, and the
# environment variable, which overrides it. ocaml-hol is started the way
# hol.sh starts it, but with a small -init file instead of hol.ml.
#
# A function defined in the -init file (where hol.ml would be loaded) raises
# an exception, and its backtrace is printed from standard input. Without
# debug information, the frames have no location. The setting saved in
# config.mk is restored at the end.
set -xe

saved=$(sed -n 's/^HOLLIGHT_DEBUG_INFO=//p' config.mk 2>/dev/null | head -n 1)
dir=$(mktemp -d)
trap 'rm -r "$dir"; make hol.sh HOLLIGHT_DEBUG_INFO="${saved:-1}" > /dev/null' EXIT
cat > "$dir/init.ml" <<'EOF'
Printexc.record_backtrace true;;
let check_debug_info_f x = (if x > 0 then failwith "boom" else x) + 1;;
EOF

# run <log name> [environment]
run() {
  name=$1; shift
  echo 'try ignore (check_debug_info_f 1)
        with _ -> Printexc.print_backtrace stdout;;' |
    env "$@" ./ocaml-hol -init "$dir/init.ml" -I . 2>&1 |
    tee "$dir/$name.txt"
}
with_info() {
  grep -F "init.ml\", line 2" "$dir/$1.txt"
}
without_info() {
  grep -F "Called from unknown location" "$dir/$1.txt"
  if grep -F "init.ml\", line" "$dir/$1.txt"; then exit 1; fi
}

make hol.sh HOLLIGHT_DEBUG_INFO=1
grep -x "# HOLLIGHT_DEBUG_INFO=1" hol.sh
run build1; with_info build1
run build1-env0 HOLLIGHT_DEBUG_INFO=0; without_info build1-env0

make hol.sh HOLLIGHT_DEBUG_INFO=0
grep -x "# HOLLIGHT_DEBUG_INFO=0" hol.sh
run build0; without_info build0
run build0-env1 HOLLIGHT_DEBUG_INFO=1; with_info build0-env1
