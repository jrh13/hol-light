(* ========================================================================= *)
(*        HOL LIGHT unit tests for SAT_RULE and SMT in parallel domains      *)
(*                                                                           *)
(* SAT_RULE and SMT keep their working state per call, or per domain where  *)
(* it outlives a call (the count of case splits and the timings of SMT, the  *)
(* tables of results kept by the arithmetic solver), so calls made from      *)
(* several domains at once must give the same results as sequential calls.   *)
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

(* Propositional problems, among them ones with T and F as literals *)

let sat_goals =
  [`(p ==> q) <=> (~q ==> ~p)`;
   `(if p then q else r) <=> (p /\ q) \/ (~p /\ r)`;
   `T /\ (p \/ ~p) /\ ~F`;
   `~(~(a <=> b) <=> F) <=> ~(~(b <=> a) <=> F)`;
   `(p <=> q) /\ (q <=> r) /\ (r <=> s) ==> (p <=> s)`;
   `p ==> q`];;                                (* Not a tautology: fails *)

check_parallel "SAT_RULE" (fun tm -> dest_thm (SAT_RULE tm)) sat_goals;;

(* Arithmetic (with case splits on values that must be integers, and the
   functions given by cases such as abs), equality, quantifiers and sets *)

let smt_goals =
  [[], `abs(x - y) < e /\ abs(y - z) < e ==> abs(x - z) < &2 * e`;
   [], `max x y >= x /\ min x y <= y:real`;
   [], `abs(--x - --y) = abs(x - y:real)`;
   [], `&2 * x:int < &5 ==> x <= &2`;
   [], `abs(x:int) >= &0 /\ x rem &5 < &5`;
   [], `(2 * n + 1) DIV 2 = n`;
   [], `~(2 * x = 3)`;
   [], `&3 * (x:int) + &2 * y = &1 ==> x < &0 \/ y < &0`;
   [], `~(&3 * (x:int) <= &2 /\ &1 <= &3 * x)`;
   [], `&3 * x > &1 /\ &2 * x < &3 ==> x = &1:int`;
   [], `x = #1.5 /\ #0.1 * y <= x ==> f(&2 * x) = f(&3):A /\ y <= &15`;
   [], `(x:real) = y * z /\ y = &2 ==> x * w = &2 * w * z`;
   [], `(!x:A. f(f x) = x) /\ f a = b ==> f b = a`;
   [], `(!x. P x ==> P (f x)) /\ P a ==> P (f (f (f a)))`;
   [], `(!f:num->num. f 2 = 5 ==> R f) ==> R (\x. 2 * x + 1)`;
   [SUBSET; IN_UNION; IN_INTER], `s SUBSET t ==> s INTER u SUBSET t UNION v`;
   [], `x:real <= y /\ y <= z ==> z < x`];;    (* Not a theorem: fails *)

let smt (ths,tm) = dest_thm (SMT ths tm);;

check_parallel "SMT" smt smt_goals;;

(* Problems that need many of the case splits limited by smt_max_branches
   (12 and 14 here, of at most 30 by default): the count is per call, so the
   splits made by other domains at the same time must not use up the limit *)

let split_goals =
  [[], `~(2 * a = 1 \/ 2 * b = 3 \/ 2 * c = 5 \/ 2 * d = 7 \/ 2 * e = 9 \/
          2 * f = 11 \/ 2 * g = 13 \/ 2 * h = 15 \/ 2 * i = 17 \/
          2 * j = 19 \/ 2 * k = 21 \/ 2 * m = 23)`;
   [], `~(&2 * (a:int) = &1 \/ &2 * b = &3 \/ &2 * c = &5 \/ &2 * d = &7 \/
          &2 * e = &9 \/ &2 * f = &11 \/ &2 * g = &13 \/ &2 * h = &15 \/
          &2 * i = &17 \/ &2 * j = &19 \/ &2 * k = &21 \/ &2 * m = &23 \/
          &2 * n = &25 \/ &2 * p = &27)`];;

check_parallel "SMT (case splits)" smt split_goals;;

(* SET_TAC tries SMT first *)

let set_goals =
  [`s SUBSET t /\ t SUBSET u ==> s SUBSET (u:A->bool)`;
   `(s:A->bool) INTER (t UNION u) = (s INTER t) UNION (s INTER u)`;
   `x IN s /\ ~(x IN t) ==> ~(s SUBSET (t:A->bool))`];;

check_parallel "SET_RULE" (fun tm -> dest_thm (SET_RULE tm)) set_goals;;
