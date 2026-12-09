(* ========================================================================= *)
(*                               HOL LIGHT                                   *)
(*                                                                           *)
(*              Modern OCaml version of the HOL theorem prover               *)
(*                                                                           *)
(*                            John Harrison                                  *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2024                       *)
(*              (c) Copyright, Juneyoung Lee 2026                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Reduce the memory footprint of the custom toplevel 'ocaml-hol'.           *)
(*                                                                           *)
(* The OCaml toplevel keeps typing information of every phrase in            *)
(* Cmt_format's saved types, which is never used by HOL Light and grows      *)
(* without bound as more files are loaded. This registers a GC alarm that    *)
(* clears it at the end of each major GC cycle.                              *)
(*                                                                           *)
(* This module is linked into 'ocaml-hol' by ocamlmktop (see Makefile)       *)
(* because Cmt_format is not visible from the plain 'ocaml' REPL. It is      *)
(* compiled with -I +compiler-libs. Do not rename it to gc.ml: a module      *)
(* named Gc would shadow the standard library's Gc.                          *)
(* ------------------------------------------------------------------------- *)

let _ = Gc.create_alarm (fun () -> Cmt_format.set_saved_types []);;

(* ------------------------------------------------------------------------- *)
(* Optionally compile phrases without debug information.                     *)
(*                                                                           *)
(* The toplevel compiles every phrase with debug events (Toploop.loop sets   *)
(* Clflags.debug := true), and the runtime copies them into tables outside   *)
(* the OCaml heap that live as long as the phrase's bytecode, i.e. forever   *)
(* for any phrase that defines a function. They are only used to print file  *)
(* names and line numbers in exception backtraces.                           *)
(*                                                                           *)
(* hol.sh exports HOLLIGHT_DEBUG_INFO as chosen at build time (see           *)
(* Makefile). If it is 0, debug information is turned off after the toplevel *)
(* has set it up and before the -init file (hol.ml) is loaded. It cannot be  *)
(* done when this module is initialized, because Toploop.loop runs           *)
(* afterwards and sets Clflags.debug again.                                  *)
(*                                                                           *)
(* On purpose, nothing is exported to change this in a running session:      *)
(* proofs run with hol.sh should also run on the plain 'ocaml' toplevel,     *)
(* where this module is not available.                                       *)
(* ------------------------------------------------------------------------- *)

let _ = Toploop.add_hook (function
  | Toploop.After_setup ->
      if Sys.getenv_opt "HOLLIGHT_DEBUG_INFO" = Some "0" then
        Clflags.debug := false
  | _ -> ());;
