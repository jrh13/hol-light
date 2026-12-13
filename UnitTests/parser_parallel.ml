(* ========================================================================= *)
(*          HOL LIGHT unit tests for the parser in parallel domains          *)
(*                                                                           *)
(* The parser numbers its system type variables with an atomic counter, so   *)
(* quotations parsed from several domains at once must give the same terms   *)
(* as sequential parses, and the type variables it invents must all differ.  *)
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
let old_warning = !type_invention_warning;;
type_invention_warning := false;;
verbose := false;;

let quotations =
  ["!x y. x + y = y + x"; "\\x. f x"; "{x | P x}"; "a = b"; "x IN s";
   "!n:num. ?m. m > n"];;

check_parallel "parse_term"
  (fun s -> let tm = parse_term s in
            (* The invented type variables differ, so compare the shape *)
            string_of_term(inst (map (fun v -> `:A`,v) (type_vars_in_term tm))
                                tm))
  quotations;;

let _ =
  let count = 200 in
  let ds = map (fun _ -> Domain.spawn (fun () ->
                  map (fun _ -> type_vars_in_term (parse_term "\\x. f x"))
                      (1--count)))
               (1--ndomains) in
  let tyvs = List.concat (List.concat (map Domain.join ds)) in
  assert (length tyvs = 2 * ndomains * count &&
          length (setify tyvs) = length tyvs);;

verbose := old_verbose;;
type_invention_warning := old_warning;;
