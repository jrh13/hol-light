(* ========================================================================= *)
(*             HOL LIGHT unit tests for METIS in parallel domains            *)
(*                                                                           *)
(* METIS keeps its counters per domain and shares the domain-local tables of *)
(* MESON, so calls made from several domains at once must give the same      *)
(* results as sequential calls. It turns off the warnings about invented     *)
(* type variables only in its own domain, so the global flag must be left    *)
(* unchanged.                                                                *)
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

(* Unlike MESON and leanCoP, METIS does not stop on the goal               *)
(* s SUBSET t ==> s INTER u SUBSET t UNION v with SUBSET, IN_UNION and     *)
(* IN_INTER, even sequentially, so it is left out.                         *)
let fol_goals =
  [[], `(!x. P x ==> P (f x)) /\ P a ==> P (f (f (f a)))`;
   [], `(?x. !y. R x y) ==> (!y. ?x. R x y)`;
   [], `(!x y z. R x y /\ R y z ==> R x z) /\ R a b /\ R b c /\ R c d
        ==> R a d`;
   [], `?y:A. !x. P y ==> P x`;
   [ADD_SYM; ADD_ASSOC], `a + b + c = c + b + (a:num)`];;

let equality_goals =
  [[], `(!x:A. f(f x) = x) /\ f a = b ==> f b = a`;
   [], `a:A = b /\ b = c /\ P a ==> P c`;
   [], `(!x:A. g(f x):A = x) /\ f a = f b ==> a = b`;
   [], `(!x y:A. f x y = f y x) /\ (!x. f x e = x) ==> f e a = a`];;

let metis (ths,tm) = dest_thm (METIS ths tm);;

let old_warning = !type_invention_warning;;

check_parallel "METIS" metis (fol_goals @ equality_goals);;

assert (!type_invention_warning = old_warning);;

verbose := old_verbose;;
