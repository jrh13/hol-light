(* ========================================================================= *)
(*           HOL LIGHT unit tests for CBV_CONV in parallel domains           *)
(*                                                                           *)
(* Evaluation with CBV_CONV only reads the compset, and RESTR_EVAL_CONV      *)
(* restricts the evaluation only in the current domain, so evaluations made  *)
(* from several domains at once must give the same results as sequential     *)
(* ones.                                                                     *)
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

let cs = Compute.bool_compset();;
Compute.add_thms [HD; TL; LENGTH; ADD; APPEND] cs;;

check_parallel "CBV_CONV" (dest_thm o Compute.CBV_CONV cs)
  [`HD [LENGTH [a;b:num]; c] + EL 0 [d]`;
   `APPEND [a] (TL [b;c:A])`;
   `if LENGTH [x:B] = SUC 0 then f (HD [y]) else g (z:num)`;
   `REVERSE [a:A] = FILTER P (APPEND [] [b])`;
   `MAP f (TL [a:A]) = [] /\ ~(x = y)`];;

(* Evaluating terms does not change the compset, so domains can evaluate     *)
(* the constants it does not know with the same new compset at once.        *)
let _ =
  let consts = map (fun (c,_) -> mk_const(c,[])) (constants()) in
  let new_cs () = let cs = Compute.bool_compset() in
                  Compute.add_thms [HD; LENGTH] cs; cs in
  let eval cs = map (dest_thm o Compute.CBV_CONV cs) in
  let expected = eval (new_cs()) consts in
  let cs = new_cs() in
  let ds = map (fun k -> Domain.spawn (fun () ->
                  let rec rotate n l = if n = 0 then l else
                    match l with h::t -> rotate (n - 1) (t @ [h]) | [] -> [] in
                  let order = rotate (k * 37) consts in
                  rotate (length consts - k * 37) (eval cs order)))
               (0--(ndomains-1)) in
  List.iter (fun d -> assert (Domain.join d = expected)) ds;;

let restr_or_eval (restr,tm) =
  dest_thm ((if restr then Compute.RESTR_EVAL_CONV [`COND:bool->A->A->A`]
             else Compute.EVAL_CONV) tm);;

check_parallel "RESTR_EVAL_CONV" restr_or_eval
  (let tms = [`if T then a else (b:num)`; `if F /\ x then a else b:A`] in
   map (fun tm -> true,tm) tms @ map (fun tm -> false,tm) tms);;

verbose := old_verbose;;
