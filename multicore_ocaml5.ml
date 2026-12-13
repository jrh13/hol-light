(* ========================================================================= *)
(* Support for running HOL Light code in several OCaml 5 domains at once.    *)
(*                                                                           *)
(* The Makefile compiles this file to multicore.cmo/.cmx with OCaml 5, and   *)
(* multicore_ocaml4.ml, which has the same signature, with earlier versions, *)
(* which have no domains. So the code of HOL Light only sees Multicore.Local *)
(* and Multicore.Counter.                                                    *)
(*                                                                           *)
(* Local.make init gives a piece of state of which each domain has its own   *)
(* copy, created by init the first time the domain uses it (domain-local     *)
(* storage). It is meant for the working state of procedures that are not   *)
(* re-entrant but run from start to finish within one domain, which then     *)
(* behave in each domain exactly as they did with a single global copy.      *)
(*                                                                           *)
(* Counter.make n gives a counter starting at n, shared by all domains, of   *)
(* which Counter.next returns the current value and increments it in one     *)
(* atomic step, so no two calls ever return the same number.                 *)
(* ========================================================================= *)

module Local : sig
  type 'a t
  val make : (unit -> 'a) -> 'a t
  val get : 'a t -> 'a
  val set : 'a t -> 'a -> unit
end = struct
  type 'a t = 'a Domain.DLS.key
  let make init = Domain.DLS.new_key init
  let get = Domain.DLS.get
  let set = Domain.DLS.set
end;;

module Counter : sig
  type t
  val make : int -> t
  val next : t -> int
end = struct
  type t = int Atomic.t
  let make (n:int) = Atomic.make n
  let next (c:t) = Atomic.fetch_and_add c 1
end;;
