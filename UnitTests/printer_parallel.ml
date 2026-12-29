(* ========================================================================= *)
(*          HOL LIGHT unit tests for the printer in parallel domains         *)
(*                                                                           *)
(* string_of_term and the other conversions to strings print into a new      *)
(* buffer at each call, so terms printed from several domains at once, also  *)
(* in the failure messages of the arithmetic procedures, must give the same  *)
(* strings as sequential calls.                                              *)
(*                                                                           *)
(* Each test runs a list of jobs in ndomains domains at once, each domain    *)
(* going through the jobs several times starting at a different one, and     *)
(* compares the results with those of a sequential run.                      *)
(*                                                                           *)
(* This file uses the Domain module, so it only compiles with OCaml 5: the   *)
(* Makefile builds UnitTests/*_parallel.ml only when OCaml 5 is used.        *)
(* ========================================================================= *)

assert (int_of_string (String.sub Sys.ocaml_version 0 1) >= 5);;

let ndomains = 4;;

let rounds = 5;;

(* The result of a job: a value, or the message of the failure it raised. *)
type 'a outcome = Value of 'a | Failed of string;;

let run f x =
  try Value (f x) with Failure s -> Failed s;;

let check_parallel name f jobs =
  let jobs = Array.of_list jobs in
  let n = Array.length jobs in
  let expected = Array.map (run f) jobs in
  let worker k () =
    let out = Array.make n (Failed "not run") in
    for _ = 1 to rounds do
      for j = 0 to n - 1 do
        let i = (j + k) mod n in out.(i) <- run f jobs.(i)
      done
    done;
    out in
  let ds = map (fun k -> Domain.spawn (worker k)) (0--(ndomains-1)) in
  List.iter (fun d ->
      if Domain.join d <> expected then
        failwith ("check_parallel: " ^ name ^ " differs from sequential"))
    ds;;

(* The flags are global, so they are set before the domains are spawned. *)
let old_verbose = !verbose;;
verbose := false;;

check_parallel "string_of_term" string_of_term
  [`!x y. x + y = y + x`; `\f:A->B. f`; `{x | x IN s /\ P x}`;
   `if a then (b:num) else c`; `[1; 2; 3] = APPEND [1] [2; 3]`];;

check_parallel "arithmetic failures" (fun f -> dest_thm (f ()))
  [(fun () -> REAL_ARITH `x < y`);
   (fun () -> REAL_ARITH `x + y <= x`);
   (fun () -> ARITH_RULE `m + n < m`);
   (fun () -> ARITH_RULE `m + n = n + m`);
   (fun () -> INT_ARITH `x:int < y`);
   (fun () -> INT_ARITH `abs(x:int) >= &0`)];;

verbose := old_verbose;;
