#!/bin/bash
# Check that ocaml-hol honors HOLLIGHT_DEBUG_INFO (OCaml 4.14 and above).
# The variable is set at runtime on ocaml-hol itself, started the way hol.sh
# starts it, rather than through hol.sh, which exports the value it was built
# with.
#
# A function defined in the -init file (where hol.ml would be loaded) raises
# an exception, and its backtrace is printed from standard input. Without
# debug information, the frames have no location.
set -xe

dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
cat > "$dir/init.ml" <<'EOF'
Printexc.record_backtrace true;;
let check_debug_info_f x = (if x > 0 then failwith "boom" else x) + 1;;
EOF

run() {
  echo 'try ignore (check_debug_info_f 1)
        with _ -> Printexc.print_backtrace stdout;;' |
    HOLLIGHT_DEBUG_INFO=$1 ./ocaml-hol -init "$dir/init.ml" -I . 2>&1 |
    tee "$dir/log$1.txt"
}

run 1
grep -F "init.ml\", line 2" "$dir/log1.txt"

run 0
grep -F "Called from unknown location" "$dir/log0.txt"
if grep -F "init.ml\", line" "$dir/log0.txt"; then exit 1; fi
