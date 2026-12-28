# Building HOL Light

HOL Light needs OCaml. It has been tried on OCaml 3.04, 3.06, 3.07+2, 3.08.1,
3.09.3, 3.10.0, 3.11.2, 4.00, 4.05, 4.14, 5.1.0, 5.2.0, 5.4.0 and 5.5.2. The
instructions below target OCaml 4.14 and later. For older versions, see
[Older OCaml versions](#6-older-ocaml-versions).

The instructions assume Linux or macOS. On Windows, use WSL.
To install HOL Light through a package manager, please read the latest
instructions in the
[tutorial](https://hol-light.github.io/tutorial/HTML/tutorial.html).

Contents:

1. [Get the sources](#1-get-the-sources)
2. [Install OCaml and the dependencies](#2-install-ocaml-and-the-dependencies)
3. [Build and run](#3-build-and-run)
4. [Build options](#4-build-options)
5. [Faster start-up with a checkpoint](#5-faster-start-up-with-a-checkpoint)
6. [Older OCaml versions](#6-older-ocaml-versions)

## 1. Get the sources

```sh
git clone https://github.com/jrh13/hol-light.git
cd hol-light
```

## 2. Install OCaml and the dependencies

Use OPAM (OCaml Package Manager) to install the packages HOL Light uses.

To install OPAM, use your system package manager (for example
`brew install opam` on macOS or `sudo apt-get install opam` on Debian/Ubuntu),
or the official script, then run `opam init` once and
`eval $(opam env)`:

```sh
bash -c "sh <(curl -fsSL https://opam.ocaml.org/install.sh)"
opam init
eval $(opam env)
```

See the [OPAM install guide](https://opam.ocaml.org/doc/Install.html) for
other platforms.

After installation of OPAM, there are three ways to install the necessary
OCaml packages.

**`make switch(-5)`.**

This creates a local package switch in this directory with a suitable OCaml
and all dependencies:

```sh
make switch        # OCaml 4.14
# or
make switch-5      # OCaml 5

eval $(opam env --set-switch)
```

**Use `opam install . --deps-only`.**

If you already have an OPAM switch with a suitable OCaml, run this inside the
directory. It installs the dependencies listed in the `opam` file here, with
the versions that file allows.

```sh
opam install . --deps-only
```

Without `--deps-only`, `opam install .` would also build HOL Light and install
it into the switch, like `opam install hol_light` does.

**Use the system package manager.**

Alternatively, install the dependencies yourself with your system package
manager like `apt`. The dependencies for OCaml 4.14 and later are `camlp5` (>= 8.0),
`zarith` (>= 1.5) and `ledit` (for line editing). The exact ranges are in the
`opam` file in this directory.

## 3. Build and run

```sh
make
./hol.sh
```

If you installed your local switch through `make switch(-5)`, don't forget
to run `eval $(opam env --set-switch)` before `make`.

`./hol.sh` then loads the core
theories, which takes less than a minute, and ends at the OCaml prompt:

```
        Camlp5 parsing version (HOL-Light) 8.05.03

#
```

HOL Light is now ready for use.

**Troubleshooting.**

If `make` fails with `Error while loading "pa_extend.cmo": file not found in
path`, camlp5 is not in a standard location. Point `CAMLP5LIB` to it, for
example:

```sh
export CAMLP5LIB=$HOME/mylib/ocaml/camlp5
```

### Advanced: Running without `hol.sh`

In the HOL Light directory, start the `./ocaml-hol` toplevel that `make` built
and load HOL Light by typing `#use "hol.ml";;` at the prompt (the `#` is part
of the command). `make` builds `ocaml-hol` with `ocamlmktop` and links
`zarith`, `bignum.cmo`, `hol_loader.cmo` and other modules that HOL Light
needs. A plain `ocaml` toplevel fails with
``Reference to undefined compilation unit `Bignum'``.

To start HOL Light from another directory, export `HOLLIGHT_DIR` and pass the
directory and `hol.ml` on the command line:

```sh
export HOLLIGHT_DIR=/path/to/hol-light
"$HOLLIGHT_DIR/ocaml-hol" -I "$HOLLIGHT_DIR" -init "$HOLLIGHT_DIR/hol.ml"
```

If you installed a local switch with `make switch(-5)`, activate it first with
`eval $(opam env --switch "$HOLLIGHT_DIR" --set-switch)`.

### Running proofs on several domains

With OCaml 5, independent proofs can run in parallel on several domains of
one HOL Light process.

```ocaml
let d = Domain.spawn (fun () -> prove(`p /\ q ==> q`, MESON_TAC[]));;
let th = prove(`!n:num. n < n + 1`, ARITH_TAC);;
let th' = Domain.join d;;
```

The kernel protects its own tables. The following conditions let independent
proofs produce the same results as on a single domain.

- `MESON_TAC`, `METIS_TAC`, `LEANCOP_TAC`, `NANOCOP_TAC`, rewriting,
  simplification, arithmetic and `Compute.EVAL_CONV` may run on any domain,
  as may parsing and printing. Printing uses the `Format` settings of the
  domain that prints, including its margin.
- Run calls to `SMT` and tactics that invoke it, including `SET_TAC`, one at
  a time. SMT searches share an integer-branch counter and timing data.
- Definitions (`new_definition`, `define`, `define_type`,
  `new_type_definition` and the like) may be made on any domain. They are
  made one at a time. Parsing and some rewrites depend on which constants
  and types exist, so a proof that uses a new definition, or a quotation
  that mentions its name, must start after the definition is made.
- While proofs run on other domains, keep the parser, interface, overloads,
  and default rewrites and conversions of `REWRITE_TAC`, `SIMP_TAC` and
  `Compute.EVAL_CONV` fixed. Call `parse_as_infix`, `overload_interface`,
  `extend_basic_rewrites` or `Compute.add_funs` before or after those proofs.
- The goal stack (`g`, `e`, `b`, `p`, ...) belongs to one domain.
- Run one thread per domain. All threads of a domain share its proof state.
- Code outside the core system, for example in `Library/` or `Multivariate/`,
  may keep global state that needs its own protection.

Each domain allocates into its own minor heap, and a minor collection stops
all domains. A larger minor heap, set with the `s` parameter of
`OCAMLRUNPARAM` (in words), reduces that cost.

With OCaml 4, HOL Light runs on one domain. The kernel relies on callers
to serialize access from multiple systhreads.

## 4. Build options

NOTE: Settings are saved in `config.mk`, so later runs of plain `make` keep using
them. Run `make distclean` to reset.

### Compiling HOL Light as an OCaml module

```sh
make HOLLIGHT_USE_MODULE=1
```

This compiles `hol_lib.ml` into `hol_lib.cmo` and `hol_lib.cmx`, and makes
`hol.sh` use `hol_lib.cmo` (not `hol_lib.cmx`). It requires OCaml 4.14 or later.
Pass `HOLLIGHT_USE_MODULE=0` to switch back.

**Compiling HOL Light proofs.**

To compile an OCaml file that opens `Hol_lib` as an executable or library:

```sh
# native
hol.sh compile <input.ml>
hol.sh link <input.cmx> -o <output.native>

# byte-code
hol.sh compile-byte <input.ml>
hol.sh link-byte <input.cmo> -o <output.byte>
```

The load functions (`loads`, `loadt`, `needs`) are not available in this mode.
Use `hol.sh inline-load <input.ml> <output.ml>` to inline their calls.

> **Note:** this mode adds the inliner script `inline_load.ml` to the trusted
> base of HOL Light. The script replaces the `loads`/`loadt`/`needs` calls in a
> proof with the contents they load. Use the flag only if you accept that.

### Reducing memory use (`HOLLIGHT_DEBUG_INFO`)

```sh
make HOLLIGHT_DEBUG_INFO=0
```

This starts the toplevel without debug information (OCaml 4.14 or later), which
reduces memory use in long sessions. Exception backtraces
(`Printexc.record_backtrace true`) then show no file names or line numbers. The
default is 1.

## 5. Faster start-up with a checkpoint

Instead of loading the sources each time, you can save a process image with HOL
Light already loaded. This needs a checkpointing program, which may not exist
for your platform. Three are supported.

### DMTCP

[DMTCP](https://github.com/dmtcp/dmtcp/releases) currently supports only Linux.
For build instructions, see its
[INSTALL.md](https://github.com/dmtcp/dmtcp/blob/master/INSTALL.md).

```sh
make hol

# to run several instances: ./hol -p <fresh port number>
./hol
```

You can also make your own checkpoint with `make-checkpoint.sh` in this
directory.

### selfie

[selfie](https://github.com/hol-light-family/selfie) is an OCaml checkpointing
tool, initiated and written by Quentin Carbonneaux. It supports Linux (x86-64
and arm64) and macOS (arm64). See its README for how to build it and set it up
with HOL Light.

On Linux, start `hol.sh`, load `selfie.cma` and take a checkpoint:

```ocaml
# #directory "/path/to/selfie";;
# #load "selfie.cma";;
# (* ... load the theories you want to keep ... *)
# Selfie.snap "/path/to/session.img";;
```

The image is an executable; run `/path/to/session.img` on the same machine to
resume. If the resumed session calls `gettimeofday` or similar functions, run
both the original session and the image without ASLR:

```sh
setarch $(uname -m) -R /path/to/hol-light/hol.sh
setarch $(uname -m) -R /path/to/session.img
```

On macOS, HOL Light must first be built with selfie. Apply selfie's patch to
HOL Light and build with `HOLLIGHT_SELFIE` set to the selfie directory:

```sh
cd /path/to/hol-light
git apply /path/to/selfie/hol/hol-light-selfie.patch
make HOLLIGHT_SELFIE=/path/to/selfie
```

Then call `Selfie.snap` in `hol.sh` as above (without the `#directory` and
`#load` lines), and resume with:

```sh
/path/to/hol-light/hol.sh -restore /path/to/session.img
```

The `-restore` option exists only after the patch. Without it, `hol.sh`
ignores the arguments and loads HOL Light from scratch.

### CRIU

[CRIU](https://criu.org/Download/criu) is similar to DMTCP and faster, but may
need `sudo` depending on your environment (for example on WSL2). See
<https://criu.org/Installation> for installation.

1. Start OCaml and load HOL Light.
2. From another terminal: `criu dump -o dump.log -t <ocaml process id> --shell-job`
3. To restore: `criu restore -o restore.log --shell-job`

See <https://criu.org/Simple_loop> for details.

## 6. Older OCaml versions

The `opam` file records which camlp5 versions work with each OCaml version.
Consult it before choosing a camlp5.

| OCaml            | Bignum library        | camlp5            |
|------------------|-----------------------|-------------------|
| 4.14 and later   | `zarith` (>= 1.5)     | >= 8.0            |
| 4.10 to 4.13     | `num` (separate)      | >= 7.14           |
| 4.08 to 4.09     | `num` (separate)      | >= 7.11, < 8.01   |
| 4.06.1 to 4.07   | `num` (separate)      | >= 7.06, < 7.15   |
| 4.04 to 4.05     | `num` (in the core)   | >= 7.01, <= 7.1   |
| 3.10 to 4.03     | `num` (in the core)   | see `opam` file   |

Before OCaml 3.10, HOL Light used camlp4 instead of camlp5.

### Building `num` manually

OCaml 4.05 and earlier ship `num` in the core system. From 4.06 on it is a
separate package. The easy route is `opam install num`. To build it yourself,
get the sources from <https://github.com/ocaml/num>:

```sh
git clone https://github.com/ocaml/num mynums
cd mynums
make all
sudo make install       # assuming no earlier errors
```

### Building camlp5 manually

camlp5 is needed for any OCaml >= 3.10. You may need an older camlp5 to match
an older OCaml (see the table). Download sources from the
[camlp5 releases](https://github.com/camlp5/camlp5/releases) (the "tags" tab has
the full series) and build in "strict" mode:

```sh
cd software/camlp5-rel701    # or wherever you unpacked the sources
./configure --strict
make
sudo make install            # assuming no earlier errors
```

Packaged versions may work too (`sudo apt-get install camlp5`, or
`opam pin add camlp5 <version>` with a version from the table), but check with
`camlp5 -pmode` that you got "strict" mode.

### Mutable strings (OCaml 4.02 to 4.05)

On OCaml 4.02 to 4.05, pass `-safe-string` to avoid mutable strings. `hol.sh`
already does this. To start HOL Light without `hol.sh` (see
[Running without `hol.sh`](#advanced-running-without-holsh)) on these
versions, load camlp5 as `hol.sh` does:

```sh
./ocaml-hol -I `camlp5 -where` camlp5o.cma -safe-string
```

The flag was introduced in 4.02 and has been the default since 4.06, so newer
versions need nothing.
