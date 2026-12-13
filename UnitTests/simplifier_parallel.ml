(* ========================================================================= *)
(*        HOL LIGHT unit tests for the simplifier in parallel domains        *)
(*                                                                           *)
(* The simplifier keeps its stack of frames per domain, so simplifications   *)
(* made from several domains at once must give the same results as           *)
(* sequential ones.                                                          *)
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

let simp (ths,tm) = dest_thm (SIMP_CONV ths tm);;

check_parallel "SIMP_CONV" simp
  [[ARITH], `!x. x = 1 ==> (\y. y + x) = (\y. y + 1)`;
   [], `(\x. x = a /\ P x) = (\x. x = a /\ P a)`;
   [ARITH; LEFT_ADD_DISTRIB],
   `!n. n + 0 = n /\ (\m. 2 * (m + n)) 1 = 2 + 2 * n`;
   [], `x = 2 ==> (!y. y = x ==> f y = f 2)`;
   [IN_ELIM_THM], `{x | x = a /\ Q x} = {x | x = a /\ Q a}`];;

verbose := old_verbose;;
