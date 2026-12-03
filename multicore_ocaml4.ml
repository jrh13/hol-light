(* ========================================================================= *)
(* Support for running HOL Light code in several OCaml 5 domains at once.    *)
(*                                                                           *)
(* The Makefile compiles this file to multicore.cmo/.cmx with OCaml versions *)
(* before 5, and multicore_ocaml5.ml, which has the same signature and       *)
(* explains it, with OCaml 5. These versions have only one domain (and may   *)
(* lack the Atomic module), so ordinary references suffice.                  *)
(* ========================================================================= *)

module Local : sig
  type 'a t
  val make : (unit -> 'a) -> 'a t
  val get : 'a t -> 'a
  val set : 'a t -> 'a -> unit
end = struct
  type 'a t = 'a ref
  let make init = ref (init())
  let get r = !r
  let set r x = r := x
end;;

module Counter : sig
  type t
  val make : int -> t
  val next : t -> int
end = struct
  type t = int ref
  let make (n:int) = ref n
  let next (c:t) = let n = !c in (c := n + 1; n)
end;;
