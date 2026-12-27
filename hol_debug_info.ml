(* ========================================================================= *)
(*                               HOL LIGHT                                   *)
(*                                                                           *)
(*              Modern OCaml version of the HOL theorem prover               *)
(*                                                                           *)
(*                            John Harrison                                  *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-                           *)
(*              (c) Copyright, Juneyoung Lee 2026                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Optionally compile phrases without debug information (OCaml >= 4.14).     *)
(*                                                                           *)
(* The toplevel compiles every phrase with debug events (Toploop.loop sets   *)
(* Clflags.debug := true), and the runtime copies them into tables outside   *)
(* the OCaml heap that live as long as the phrase's bytecode, i.e. forever   *)
(* for any phrase that defines a function. They are only used to print file  *)
(* names and line numbers in exception backtraces.                           *)
(*                                                                           *)
(* The HOLLIGHT_DEBUG_INFO build setting is read from Hol_config (see        *)
(* hol_config.mli); the environment variable HOLLIGHT_DEBUG_INFO ("0" or     *)
(* "1"), if set, overrides it. If it is 0, debug information is turned off   *)
(* after the toplevel has set it up and before the -init file (hol.ml) is    *)
(* loaded. It cannot be done when this module is initialized, because        *)
(* Toploop.loop runs afterwards and sets Clflags.debug again. Nor can hol.ml *)
(* do it, because Clflags is not available in the plain 'ocaml' toplevel.    *)
(*                                                                           *)
(* On purpose, nothing is exported to change this in a running session:      *)
(* proofs run with hol.sh should also run on the plain 'ocaml' toplevel,     *)
(* where this module is not available.                                       *)
(*                                                                           *)
(* This module is linked into 'ocaml-hol' (after hol_config.cmo) only for    *)
(* OCaml 4.14 and above (see Makefile), and is compiled with                 *)
(* -I +compiler-libs.                                                        *)
(* ------------------------------------------------------------------------- *)

let _ = Toploop.add_hook (function
  | Toploop.After_setup ->
      let debug_info =
        match Sys.getenv_opt "HOLLIGHT_DEBUG_INFO" with
          Some "0" -> false
        | Some "1" -> true
        | _ -> Hol_config.debug_info in
      if not debug_info then Clflags.debug := false
  | _ -> ());;
