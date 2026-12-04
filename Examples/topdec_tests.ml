(* ========================================================================= *)
(* Examples and tests for the decision procedure for general topology in     *)
(* Multivariate/topdec.ml: TOPDEC_RULE and the tactics TOPDEC_TAC,           *)
(* ASM_TOPDEC_TAC and TOPDEC_SEARCH_TAC.                                     *)
(*                                                                           *)
(* After a few examples there are lists of goals and three tests, which      *)
(* are run at the end of the file and fail if anything is wrong:             *)
(*                                                                           *)
(*   topdec_test_examples()        goals: valid, not valid, and true but     *)
(*                                 outside the language understood           *)
(*   topdec_test_library()         statements of theorems in metric.ml       *)
(*   topdec_test_random n seed     n random goals; every proof is checked    *)
(* ========================================================================= *)

needs "Multivariate/topdec.ml";;

(* ------------------------------------------------------------------------- *)
(* A few examples to begin with.                                             *)
(* ------------------------------------------------------------------------- *)

TOPDEC_RULE
 `!top s:A->bool.
        top closure_of (top interior_of (top closure_of (top interior_of s))) =
        top closure_of (top interior_of s)`;;

TOPDEC_RULE
 `!top s t:A->bool.
        open_in top s
        ==> top closure_of (s INTER top closure_of t) =
            top closure_of (s INTER t)`;;

TOPDEC_RULE
 `!top u s:A->bool.
        open_in (subtopology top u) s <=>
        s = u INTER top interior_of (s UNION (topspace top DIFF u))`;;

TOPDEC_RULE
 `!top s t x:A.
        connected_in top s /\ connected_in top t /\ x IN s /\ x IN t
        ==> connected_in top (s UNION t)`;;

TOPDEC_RULE
 `!top s:A->bool.
        connected_space top /\ connected_in top (top frontier_of s)
        ==> connected_in top (top closure_of s)`;;

(* This one is not valid; the rule prints a counter-model with four points. *)

can TOPDEC_RULE
 `!top s:A->bool.
        connected_in top s ==> connected_in top (top interior_of s)`;;

(* As a tactic, with the hypotheses among the assumptions of the goal. *)

prove
 (`!top s t x:A.
        open_in top s /\ (!y. y IN t ==> y IN s) /\ x IN t
        ==> x IN top interior_of s`,
  REPEAT STRIP_TAC THEN ASM_TOPDEC_TAC);;

(* The search finds the witness top closure_of s. *)

prove
 (`!top u s. closed_in (subtopology top u) s <=>
             ?t:A->bool. closed_in top t /\ s = t INTER u`,
  TOPDEC_SEARCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Examples: goals that should be proved, goals that should be reported as   *)
(* not valid, and true statements that are outside the language, where the   *)
(* rule should say so instead of claiming that they are not valid.           *)
(* ------------------------------------------------------------------------- *)

let topdec_valid_examples =
 [`!top s:A->bool. open_in top s ==> closed_in top (topspace top DIFF s)`;
  `!top s:A->bool.
        top closure_of (top interior_of (top closure_of (top interior_of s))) =
        top closure_of (top interior_of s)`;
  `!top s t:A->bool.
        top closure_of (s UNION t) = top closure_of s UNION top closure_of t`;
  `!top s t:A->bool.
        open_in top s /\ closed_in top t
        ==> open_in top (s DIFF t) /\ closed_in top (t DIFF s)`;
  `!top s:A->bool.
        top frontier_of (top frontier_of (top frontier_of s)) =
        top frontier_of (top frontier_of s)`;
  `!top s t:A->bool x.
        x IN top closure_of s /\ open_in top t /\ x IN t
        ==> ~(s INTER t = {})`;
  `!top s x:A.
        open_in top (s DIFF {x}) ==> s DIFF {x} SUBSET top interior_of s`;
  `!top:A topology. !s t.
        connected_in top s /\ connected_in top t /\ ~(s INTER t = {})
        ==> connected_in top (s UNION t)`;
  `!top:A topology. !s t.
        connected_in top s /\ s SUBSET t /\ t SUBSET top closure_of s
        ==> connected_in top t`;
  `!top:A topology. !s u.
        connected_in top s /\ ~(s INTER u = {}) /\ ~(s DIFF u = {})
        ==> ~(s INTER top frontier_of u = {})`;
  `!top:A topology. !u.
        connected_space top /\ open_in top u /\ closed_in top u
        ==> u = {} \/ u = topspace top`;
  `!top:A topology. !s t.
        connected_in top s /\ connected_in top t /\ ~separated_in top s t
        ==> connected_in top (s UNION t)`;
  `!top:A topology. !s t u.
        open_in (subtopology top t) s /\ open_in (subtopology top u) t
        ==> open_in (subtopology top u) s`;
  `!top:A topology. !s t u.
        closed_in (subtopology top u) s /\ closed_in (subtopology top u) t
        ==> closed_in (subtopology top u) (s UNION t) /\
            closed_in (subtopology top u) (s INTER t)`;
  `!top:A topology. !s u.
        open_in top u
        ==> (subtopology top u) interior_of s = u INTER top interior_of s`;
  `!top:A topology. !s u.
        s SUBSET u
        ==> (connected_in (subtopology top u) s <=> connected_in top s)`;
  `!top:A topology. !s u.
        connected_space (subtopology top u) /\
        open_in (subtopology top u) s /\ closed_in (subtopology top u) s
        ==> s = {} \/ s = topspace top INTER u`;
  `!top:A topology. !s t. separated_in top s t ==> DISJOINT s t`;
  `!top:A topology. !s t.
        open_in top s /\ open_in top t /\ DISJOINT s t
        ==> separated_in top s t`;
  `!top:A topology. !s t u.
        s SUBSET u /\ t SUBSET u
        ==> (separated_in (subtopology top u) s t <=> separated_in top s t)`;
  `!top:A topology. !c s t.
        connected_in top c /\ separated_in top s t /\ c SUBSET s UNION t
        ==> c SUBSET s \/ c SUBSET t`;
  (* Quantifiers inside the statement. *)
  `!top:A topology. !s.
        open_in top s
        ==> !t. t SUBSET s ==> top closure_of t SUBSET top closure_of s`;
  `(!top s:A->bool. closed_in top (top closure_of s)) /\
   (!top s:A->bool. open_in top (top interior_of s))`;
  `!top:A topology. !s.
        (?t. open_in top t /\ s SUBSET t /\ t SUBSET top interior_of s)
        ==> open_in top s`;
  (* Several connected sets at once. *)
  `!top:A topology. !s t.
        connected_in top s /\ connected_in top t /\ open_in top s
        ==> connected_in top (s INTER top closure_of t) \/
            connected_in top (s UNION t)`;
  `!top:A topology. !s.
        connected_space top /\ connected_in top (top frontier_of s)
        ==> connected_in top (top closure_of s)`;
  (* No topology at all. *)
  `!s t u:A->bool. s SUBSET t /\ t SUBSET u ==> s INTER t SUBSET u`;
  `!p q. p /\ (p ==> q) ==> q`;
  (* A particular topology in place of a variable. *)
  `!s t. connected_in euclideanreal s /\ connected_in euclideanreal t /\
         ~(s INTER t = {})
         ==> connected_in euclideanreal (s UNION t)`;
  (* The same statement with two names for the set; the name must not     *)
  (* matter, though the search itself calls the space SPACE.              *)
  `!top s:A->bool.
        connected_space top /\ s = topspace top ==> connected_in top s`;
  `!top SPACE:A->bool.
        connected_space top /\ SPACE = topspace top
        ==> connected_in top SPACE`];;

let topdec_invalid_examples =
 [`!top s t:A->bool.
        top closure_of (s INTER t) = top closure_of s INTER top closure_of t`;
  `!top s:A->bool. top frontier_of (top frontier_of s) = top frontier_of s`;
  `!top s:A->bool. s SUBSET top interior_of (top closure_of s)`;
  `!top:A topology. !s t.
        connected_in top s /\ connected_in top t
        ==> connected_in top (s INTER t)`;
  `!top:A topology. !s.
        connected_in top (top closure_of s) ==> connected_in top s`;
  `!top:A topology. !s t.
        connected_space top
        ==> connected_in top (top closure_of t) \/
            connected_in top (t UNION s)`;
  `!top:A topology. !s u.
        open_in (subtopology top u) s ==> open_in top s`;
  `!top:A topology. !s u.
        (subtopology top u) closure_of s = top closure_of s`;
  `!top:A topology. !s t. DISJOINT s t ==> separated_in top s t`;
  `!top:A topology. !s.
        open_in top s ==> !t. top closure_of (s INTER t) = s INTER t`;
  (* Counter-models that need a point below two pieces of a set. *)
  `!top:A topology. !s.
        connected_space top /\ connected_in top s
        ==> connected_in top (s INTER topspace top) /\
            connected_in top (top interior_of s)`;
  `!top:A topology. !s t.
        connected_space top /\ connected_in top s /\ connected_in top t
        ==> connected_in top (s UNION t) \/
            connected_in top (top closure_of s INTER top closure_of t)`;
  `!top:A topology. !s.
        connected_space top /\ connected_in top (top frontier_of s)
        ==> connected_in top s`;
  `!s t:A->bool. s UNION t SUBSET s`;
  (* Many nested closures.  The counter-model has two points, and working *)
  (* out the terms in it must not take time exponential in the nesting.   *)
  `!top s:A->bool.
        top closure_of s = topspace top /\
        top closure_of (topspace top DIFF s) = topspace top
        ==> top closure_of (top closure_of (top closure_of (top closure_of
            (top closure_of (top closure_of (top closure_of (top closure_of
            (top closure_of (top closure_of (top closure_of (top closure_of
            (top closure_of (top closure_of s))))))))))))) = {}`;
  (* Many nested frontiers, each of which is the closure less the         *)
  (* interior of the same set: that set must not be gone through twice.   *)
  `!top s:A->bool.
        ~(top frontier_of (top frontier_of (top frontier_of
          (top frontier_of (top frontier_of (top frontier_of (top frontier_of
          (top frontier_of (top frontier_of (top frontier_of (top frontier_of
          (top frontier_of (top frontier_of (top frontier_of (top frontier_of
          (top frontier_of (top frontier_of (top frontier_of (top frontier_of
          (top frontier_of (top frontier_of (top frontier_of (top frontier_of
          (top frontier_of s))))))))))))))))))))))) = {})`;
  (* A proposition that happens to be called "connected s". *)
  list_mk_forall
   ([`top:A topology`; `s:A->bool`],
    mk_imp(mk_var("connected s",bool_ty),
           `connected_in (top:A topology) s`))];;

(* ------------------------------------------------------------------------- *)
(* More examples, from a second implementation of the same procedure         *)
(* that was made independently: its valid examples that are not among        *)
(* those above, and then its invalid ones.                                   *)
(* ------------------------------------------------------------------------- *)

let topdec_valid_examples2 =
 [
  `!top s t:A->bool.
        open_in top s /\ closed_in top t ==> open_in top (s DIFF t)`;
  `!top s:A->bool.
        open_in top (top interior_of s) /\ closed_in top (top closure_of s)`;
  `!top s:A->bool. top interior_of s SUBSET s`;
  `!top s:A->bool. top closure_of s SUBSET topspace top`;
  `!top s:A->bool. s SUBSET topspace top ==> s SUBSET top closure_of s`;
  `!top s:A->bool. top closure_of s = top closure_of (topspace top INTER s)`;
  `!top s t:A->bool.
        s SUBSET t ==> top closure_of s SUBSET top closure_of t`;
  `!top s t:A->bool.
        top interior_of (s INTER t) =
        top interior_of s INTER top interior_of t`;
  `!top s t:A->bool.
        open_in top s
        ==> s INTER top closure_of t SUBSET top closure_of (s INTER t)`;
  `!top s t:A->bool.
        open_in top s
        ==> top closure_of (s INTER top closure_of t) =
            top closure_of (s INTER t)`;
  `!top s:A->bool. closed_in top (top frontier_of s)`;
  `!top s:A->bool. top frontier_of s = top frontier_of (topspace top DIFF s)`;
  `!top s t:A->bool.
        top frontier_of (s UNION t) SUBSET
        top frontier_of s UNION top frontier_of t`;
  `!top s:A->bool.
        top closure_of (topspace top DIFF top closure_of (topspace top DIFF
          top closure_of (topspace top DIFF top closure_of s))) =
        top closure_of (topspace top DIFF top closure_of s)`;
  `!top s t:A->bool.
        open_in top s /\ open_in top t
        ==> top interior_of (top closure_of (s INTER t)) =
            top interior_of (top closure_of s) INTER
            top interior_of (top closure_of t)`;
  `!top s t u v:A->bool.
        open_in top s /\ open_in top t /\ open_in top u /\ open_in top v
        ==> top interior_of (top closure_of (s INTER t INTER u INTER v)) =
            top interior_of (top closure_of s) INTER
            top interior_of (top closure_of t) INTER
            top interior_of (top closure_of u) INTER
            top interior_of (top closure_of v)`;
  `!top a b c:A->bool.
        top interior_of (top closure_of a) = a /\
        top interior_of (top closure_of b) = b /\
        top interior_of (top closure_of c) = c
        ==> top interior_of (top closure_of
               (a UNION top interior_of (top closure_of (b UNION c)))) =
            top interior_of (top closure_of
               (top interior_of (top closure_of (a UNION b)) UNION c))`;
  `!top s x:A. x IN top interior_of s ==> x IN s`;
  `!top s x:A. open_in top s /\ x IN s ==> x IN top interior_of s`;
  `!top s x:A. x IN s /\ s SUBSET topspace top ==> x IN top closure_of s`;
  `!top s t x y:A.
        x IN top interior_of s /\ y IN top interior_of t
        ==> x IN top interior_of (s UNION t) /\ y IN s UNION t`;
  `!top s:A->bool. (!x. x IN s ==> x IN top interior_of s) ==> open_in top s`;
  `!top u s:A->bool.
        open_in (subtopology top u) s <=>
        s = u INTER top interior_of (s UNION (topspace top DIFF u))`;
  `!top u s:A->bool.
        closed_in (subtopology top u) s <=> s = u INTER top closure_of s`;
  `!top u s:A->bool.
        open_in top u /\ open_in (subtopology top u) s ==> open_in top s`;
  `!top u s:A->bool.
        closed_in top u /\ closed_in (subtopology top u) s
        ==> closed_in top s`;
  `!top u v s:A->bool.
        open_in (subtopology (subtopology top u) v) s <=>
        open_in (subtopology top (u INTER v)) s`;
  `!top u s:A->bool.
        (subtopology top u) closure_of s SUBSET top closure_of s`;
  `!top u s:A->bool.
        top interior_of s INTER u SUBSET (subtopology top u) interior_of s`;
  `!top:A topology. connected_in top {}`;
  `!top s t u:A->bool.
        connected_in top s /\ connected_in top t /\ connected_in top u /\
        ~(s INTER t = {}) /\ ~(t INTER u = {})
        ==> connected_in top (s UNION t UNION u)`;
  `!top s t x:A.
        connected_in top s /\ connected_in top t /\ x IN s /\ x IN t
        ==> connected_in top (s UNION t)`;
  `!top s:A->bool. connected_in top s ==> connected_in top (top closure_of s)`;
  `!top s u v:A->bool.
        connected_in top s /\ open_in top u /\ open_in top v /\
        s SUBSET u UNION v /\ s INTER u INTER v = {}
        ==> s SUBSET u \/ s SUBSET v`;
  `!top s:A->bool.
        connected_in top (topspace top) /\ open_in top s /\ closed_in top s
        ==> s = {} \/ s = topspace top`;
  `!top u s:A->bool.
        connected_in (subtopology top u) s ==> connected_in top s`];;

let topdec_invalid_examples2 =
 [
  `!top s:A->bool. open_in top s ==> closed_in top (UNIV DIFF s)`;
  `!top s:A->bool.
        open_in top s /\ closed_in top s ==> s = {} \/ s = topspace top`;
  `!top s:A->bool.
        top interior_of (top closure_of s) =
        top closure_of (top interior_of s)`;
  `!top:A topology. ~(topspace top = {})`;
  `!top s:A->bool. s SUBSET top closure_of s`;
  `!top s t:A->bool.
        s PSUBSET t ==> top closure_of s PSUBSET top closure_of t`;
  `!top s t:A->bool.
        connected_in top s /\ connected_in top t
        ==> connected_in top (s UNION t)`;
  `!top s:A->bool.
        connected_in top s ==> connected_in top (top interior_of s)`;
  `!top s:A->bool. s SUBSET topspace top ==> connected_in top s`;
  `!top u s:A->bool.
        (subtopology top u) interior_of s SUBSET top interior_of s`;
  `!top s x:A. x IN s ==> x IN top interior_of s`;
  `!top s x:A. x IN top closure_of s ==> x IN s`];;

(* That implementation can also search for a witness of an existential       *)
(* conclusion, or for an instance of a universally quantified hypothesis,    *)
(* among the set terms of the goal and their interiors, closures and         *)
(* complements, and TOPDEC_SEARCH_TAC does the same.  First some             *)
(* statements with the witness or instance filled in, which puts them in     *)
(* the language of TOPDEC_RULE (the comments name the library theorem);      *)
(* then the examples of the search itself, and a false statement on which    *)
(* it must fail.                                                             *)

let topdec_witness_examples =
 [
  (* CLOSED_IN_SUBTOPOLOGY: the witness is the closure *)
  `!top:A topology. !u s.
        closed_in (subtopology top u) s
        ==> closed_in top (top closure_of s) /\ s = top closure_of s INTER u`;
  `!top:A topology. !u s t.
        closed_in top t /\ s = t INTER u ==> closed_in (subtopology top u) s`;
  (* OPEN_IN_SUBTOPOLOGY: the witness is an interior *)
  `!top:A topology. !u s.
        open_in (subtopology top u) s
        ==> open_in top (top interior_of (s UNION (topspace top DIFF u))) /\
            s = top interior_of (s UNION (topspace top DIFF u)) INTER u`;
  `!top:A topology. !u s t.
        open_in top t /\ s = t INTER u ==> open_in (subtopology top u) s`;
  (* CLOSURE_OF_UNIQUE, INTERIOR_OF_UNIQUE: the hypothesis about all t'     *)
  (* is used for the closure, or the interior, of s                         *)
  `!top:A topology. !s t.
        s SUBSET t /\ closed_in top t /\
        (s SUBSET top closure_of s /\ closed_in top (top closure_of s)
         ==> t SUBSET top closure_of s)
        ==> top closure_of s = t`;
  `!top:A topology. !s t.
        t SUBSET s /\ open_in top t /\
        (top interior_of s SUBSET s /\ open_in top (top interior_of s)
         ==> top interior_of s SUBSET t)
        ==> top interior_of s = t`;
  (* INTERIOR_OF_EQ_EMPTY *)
  `!top:A topology. !s.
        top interior_of s = {}
        ==> !t. open_in top t /\ t SUBSET s ==> t = {}`;
  `!top:A topology. !s.
        (open_in top (top interior_of s) /\ top interior_of s SUBSET s
         ==> top interior_of s = {})
        ==> top interior_of s = {}`;
  (* DENSE_INTERSECTS_OPEN *)
  `!top:A topology. !s.
        top closure_of s = topspace top
        ==> !t. open_in top t /\ ~(t = {}) ==> ~(s INTER t = {})`;
  `!top:A topology. !s.
        (open_in top (top interior_of (topspace top DIFF s)) /\
         ~(top interior_of (topspace top DIFF s) = {})
         ==> ~(s INTER top interior_of (topspace top DIFF s) = {}))
        ==> top closure_of s = topspace top`;
  (* a dense set missing s, if s has empty interior *)
  `!top:A topology. !s.
        (open_in top (top interior_of s) /\ top interior_of s SUBSET s
         ==> top interior_of s = {})
        ==> top closure_of (topspace top DIFF s) = topspace top /\
            (topspace top DIFF s) INTER s = {}`;
  (* an open set and a closed set whose difference is the frontier *)
  `!top:A topology. !s.
        open_in top (top interior_of s) /\ closed_in top (top closure_of s) /\
        top interior_of s SUBSET s /\
        s INTER topspace top SUBSET top closure_of s /\
        top closure_of s DIFF top interior_of s = top frontier_of s`;
  `!top:A topology. !s x.
        x IN top interior_of s ==> x IN s /\ x IN topspace top`];;

(* Goals proved from their assumptions by ASM_TOPDEC_TAC, after              *)
(* REPEAT STRIP_TAC.  Assumptions about other things do no harm.             *)

let topdec_search_examples =
 [
  `!top u s. closed_in (subtopology top u) s <=>
             ?t:A->bool. closed_in top t /\ s = t INTER u`;
  `!top u s. open_in (subtopology top u) s <=>
             ?t:A->bool. open_in top t /\ s = t INTER u`;
  `!top s t:A->bool.
        s SUBSET t /\ closed_in top t /\
        (!t'. s SUBSET t' /\ closed_in top t' ==> t SUBSET t')
        ==> top closure_of s = t`;
  `!top s t:A->bool.
        t SUBSET s /\ open_in top t /\
        (!t'. t' SUBSET s /\ open_in top t' ==> t' SUBSET t)
        ==> top interior_of s = t`;
  `!top s:A->bool.
        top interior_of s = {} <=>
        !t. open_in top t /\ t SUBSET s ==> t = {}`;
  `!top s:A->bool.
        top interior_of s = {} <=>
        !t. open_in top t /\ ~(t = {}) ==> ~(t DIFF s = {})`;
  `!top s:A->bool.
        top closure_of s = topspace top <=>
        !t. open_in top t /\ ~(t = {}) ==> ~(s INTER t = {})`;
  `!top u s:A->bool.
        closed_in (subtopology top u) s <=>
        s IN {u INTER t | closed_in top t}`;
  `!top u s:A->bool.
        open_in (subtopology top u) s <=> s IN {u INTER t | open_in top t}`;
  `!top s t x:A. x IN {y | y IN top interior_of s /\ y IN t} ==> x IN s`;
  `!top s:A->bool.
        (!t. open_in top t /\ t SUBSET s ==> t = {})
        ==> ?d. top closure_of d = topspace top /\ d INTER s = {}`;
  `!top s:A->bool.
        ?u v. open_in top u /\ closed_in top v /\ u SUBSET s /\
              s INTER topspace top SUBSET v /\ v DIFF u = top frontier_of s`;
  `!top s x:A. x IN top interior_of s ==> ?y. y IN s /\ y IN topspace top`];;

let topdec_search_fails =
  `!top:A topology. !s. ?t. open_in top t /\ s SUBSET t /\ t SUBSET s`;;

let topdec_asm_examples =
 [
  `!top s x:A. open_in top s ==> x IN s ==> x IN top interior_of s`;
  `!top top' s t u x:A n.
        open_in top s /\ open_in top' u /\ n > 0 /\ (!y. y IN t ==> y IN s) /\
        (!m. m < n ==> m + 1 <= n) /\ x IN t /\ ~(x IN u) /\
        x IN top' closure_of u
        ==> x IN top interior_of s`;
  `!top s t c x:A.
        connected_in top s /\ connected_in top t /\ x IN s /\ x IN t /\
        c = s UNION t
        ==> connected_in top c`;
  `!top s t1 t2 t3 t4 t5 x:A.
        open_in top t1 /\ closed_in top t2 /\ t1 SUBSET s /\
        s INTER t2 = {} /\ t3 SUBSET top closure_of s /\ open_in top t4 /\
        t4 INTER s = t1 /\ closed_in top t5 /\ t5 SUBSET t2 UNION t3 /\
        ~(t3 = {}) /\ x IN top interior_of s
        ==> x IN s`;
  `!top s t1 t2 t3 t4 t5 x:A.
        open_in top t1 /\ closed_in top t2 /\ t1 SUBSET s /\
        s INTER t2 = {} /\ t3 SUBSET top closure_of s /\ open_in top t4 /\
        t4 INTER s = t1 /\ closed_in top t5 /\ t5 SUBSET t2 UNION t3 /\
        ~(t3 = {}) /\ x IN t4 INTER s
        ==> x IN top interior_of s`;
  `!top s t u v x:A.
        connected_in top s /\ connected_in top t /\ x IN s /\ x IN t /\
        open_in top u /\ closed_in top v /\ u SUBSET v /\ s SUBSET u /\
        ~(t = {}) /\ t SUBSET top closure_of u
        ==> connected_in top (s UNION t)`];;

let topdec_outside_examples =
 [`!top:A topology. !a. a IN topspace top ==> a IN top closure_of {a}`;
  `!top:A topology. !s. ?t. open_in top t /\ t SUBSET s`;
  `!top top':A topology. !s.
        (!u. open_in top u ==> open_in top' u) /\ open_in top s
        ==> open_in top' s`;
  `connected_space euclideanreal`;
  (* A theorem, but p and q are points and propositions at once. *)
  `!p q:bool. !s:bool->bool. p /\ q /\ p IN s ==> q IN s`;
  (* Outside the language of the rule, but TOPDEC_SEARCH_TAC proves them. *)
  `!top:A topology. !s.
        (!t. open_in top t /\ t SUBSET s ==> t = {})
        ==> ?d. top closure_of d = topspace top /\ d INTER s = {}`;
  `!top:A topology. !s.
        ?u v. open_in top u /\ closed_in top v /\ u SUBSET s /\
              s INTER topspace top SUBSET v /\ v DIFF u = top frontier_of s`;
  `!top:A topology. !s x.
        x IN top interior_of s ==> ?y. y IN s /\ y IN topspace top`;
  `!top:A topology. !s t x.
        x IN {y | y IN top interior_of s /\ y IN t} ==> x IN s`];;

let topdec_limit_example =
  `!top:A topology. !s t.
        connected_in top s /\ connected_in top t /\ ~(s INTER t = {})
        ==> connected_in top (s UNION t)`;;

let topdec_not_valid = "TOPDEC_RULE: not valid in all topological spaces";;

let topdec_not_understood =
  "TOPDEC_RULE: not proved; some terms are not understood";;

let topdec_gave_up = "TOPDEC_RULE: gave up (limit on the search reached)";;

let topdec_test_examples () =
  let bad = ref 0 in
  do_list
    (fun tm ->
       try let th = TOPDEC_RULE tm in
           if aconv (concl th) tm && hyp th = [] then ()
           else (incr bad; print_string "WRONG THEOREM\n")
       with Failure m ->
         incr bad;
         print_string ("NOT PROVED (" ^ m ^ "): " ^ string_of_term tm ^ "\n"))
    (topdec_valid_examples @ topdec_valid_examples2 @
     topdec_witness_examples);
  do_list
    (fun tm ->
       try let th = prove(tm,REPEAT STRIP_TAC THEN ASM_TOPDEC_TAC) in
           if aconv (concl th) tm && hyp th = [] then ()
           else (incr bad; print_string "WRONG THEOREM\n")
       with Failure m ->
         incr bad;
         print_string ("NOT PROVED (" ^ m ^ "): " ^ string_of_term tm ^ "\n"))
    topdec_asm_examples;
  do_list
    (fun tm ->
       try let th = prove(tm,TOPDEC_SEARCH_TAC) in
           if aconv (concl th) tm && hyp th = [] then ()
           else (incr bad; print_string "WRONG THEOREM\n")
       with Failure m ->
         incr bad;
         print_string ("NOT FOUND (" ^ m ^ "): " ^ string_of_term tm ^ "\n"))
    topdec_search_examples;
  (if can prove (topdec_search_fails,TOPDEC_SEARCH_TAC)
   then (incr bad; print_string "SEARCH PROVED A FALSE STATEMENT\n")
   else ());
  topdec_show_countermodel := false;
  do_list
    (fun tm ->
       try ignore(TOPDEC_RULE tm); incr bad;
           print_string ("WRONGLY PROVED: " ^ string_of_term tm ^ "\n")
       with Failure m ->
         if m = topdec_not_valid then ()
         else (incr bad; print_string ("UNEXPECTED FAILURE: " ^ m ^ "\n")))
    (topdec_invalid_examples @ topdec_invalid_examples2);
  do_list
    (fun tm ->
       try ignore(TOPDEC_RULE tm); incr bad;
           print_string ("UNEXPECTEDLY PROVED: " ^ string_of_term tm ^ "\n")
       with Failure m ->
         if m = topdec_not_understood then ()
         else (incr bad; print_string ("UNEXPECTED FAILURE: " ^ m ^ "\n")))
    topdec_outside_examples;
  (* With a limit of one round, a goal that needs instances of           *)
  (* connectedness is given up; it is among the valid examples above.    *)
  Topdec.conn_max_rounds := 1;
  let res =
    (try ignore(TOPDEC_RULE topdec_limit_example); "proved"
     with Failure m -> m) in
  Topdec.conn_max_rounds := 0;
  if res = topdec_gave_up then ()
  else (incr bad; print_string ("LIMIT NOT APPLIED: " ^ res ^ "\n"));
  topdec_show_countermodel := true;
  let count l = string_of_int (length l) in
  report
   ("topdec_test_examples: " ^
    count (topdec_valid_examples @ topdec_valid_examples2 @
           topdec_witness_examples) ^ " valid, " ^
    count topdec_asm_examples ^ " with assumptions, " ^
    count topdec_search_examples ^ " by search, " ^
    count (topdec_invalid_examples @ topdec_invalid_examples2) ^
    " not valid, " ^
    count topdec_outside_examples ^ " outside the language, " ^
    string_of_int !bad ^ " problems");
  if !bad > 0 then failwith "topdec_test_examples" else ();;

(* ------------------------------------------------------------------------- *)
(* Theorems of Multivariate/metric.ml whose statements TOPDEC_RULE proves.   *)
(* ------------------------------------------------------------------------- *)

let topdec_library_basic =
 [
  "OPEN_IN_SUBSET",OPEN_IN_SUBSET; "OPEN_IN_EMPTY",OPEN_IN_EMPTY;
  "OPEN_IN_INTER",OPEN_IN_INTER; "OPEN_IN_UNION",OPEN_IN_UNION;
  "OPEN_IN_TOPSPACE",OPEN_IN_TOPSPACE; "CLOSED_IN_SUBSET",CLOSED_IN_SUBSET;
  "CLOSED_IN_EMPTY",CLOSED_IN_EMPTY; "CLOSED_IN_TOPSPACE",CLOSED_IN_TOPSPACE;
  "CLOSED_IN_UNION",CLOSED_IN_UNION; "CLOSED_IN_INTER",CLOSED_IN_INTER;
  "OPEN_IN_CLOSED_IN_EQ",OPEN_IN_CLOSED_IN_EQ;
  "OPEN_IN_CLOSED_IN",OPEN_IN_CLOSED_IN;
  "CLOPEN_IN_COMPLEMENT",CLOPEN_IN_COMPLEMENT; "OPEN_IN_DIFF",OPEN_IN_DIFF;
  "CLOSED_IN_DIFF",CLOSED_IN_DIFF; "CLOSURE_OF_RESTRICT",CLOSURE_OF_RESTRICT;
  "CLOSURE_OF_EMPTY",CLOSURE_OF_EMPTY;
  "CLOSURE_OF_TOPSPACE",CLOSURE_OF_TOPSPACE;
  "CLOSURE_OF_UNIV",CLOSURE_OF_UNIV;
  "CLOSURE_OF_SUBSET_TOPSPACE",CLOSURE_OF_SUBSET_TOPSPACE;
  "CLOSURE_OF_MONO",CLOSURE_OF_MONO; "CLOSURE_OF_UNION",CLOSURE_OF_UNION;
  "CLOSURE_OF_SUBSET",CLOSURE_OF_SUBSET;
  "CLOSURE_OF_SUBSET_INTER",CLOSURE_OF_SUBSET_INTER;
  "CLOSURE_OF_SUBSET_EQ",CLOSURE_OF_SUBSET_EQ; "CLOSURE_OF_EQ",CLOSURE_OF_EQ;
  "CLOSURE_OF_CLOSED_IN",CLOSURE_OF_CLOSED_IN;
  "CLOSED_IN_CLOSURE_OF",CLOSED_IN_CLOSURE_OF;
  "CLOSURE_OF_CLOSURE_OF",CLOSURE_OF_CLOSURE_OF;
  "CLOSURE_OF_MINIMAL",CLOSURE_OF_MINIMAL;
  "CLOSURE_OF_MINIMAL_EQ",CLOSURE_OF_MINIMAL_EQ;
  "CLOSURE_OF_EQ_EMPTY_GEN",CLOSURE_OF_EQ_EMPTY_GEN;
  "CLOSURE_OF_EQ_EMPTY",CLOSURE_OF_EQ_EMPTY;
  "OPEN_IN_INTER_CLOSURE_OF_SUBSET",OPEN_IN_INTER_CLOSURE_OF_SUBSET;
  "CLOSURE_OF_OPEN_IN_INTER_CLOSURE_OF",CLOSURE_OF_OPEN_IN_INTER_CLOSURE_OF;
  "OPEN_IN_INTER_CLOSURE_OF_EQ",OPEN_IN_INTER_CLOSURE_OF_EQ;
  "OPEN_IN_INTER_CLOSURE_OF_EQ_EMPTY",OPEN_IN_INTER_CLOSURE_OF_EQ_EMPTY;
  "CLOSURE_OF_OPEN_IN_INTER_SUPERSET",CLOSURE_OF_OPEN_IN_INTER_SUPERSET;
  "INTERIOR_OF_RESTRICT",INTERIOR_OF_RESTRICT;
  "INTERIOR_OF_EQ",INTERIOR_OF_EQ; "INTERIOR_OF_OPEN_IN",INTERIOR_OF_OPEN_IN;
  "INTERIOR_OF_EMPTY",INTERIOR_OF_EMPTY;
  "INTERIOR_OF_TOPSPACE",INTERIOR_OF_TOPSPACE;
  "OPEN_IN_INTERIOR_OF",OPEN_IN_INTERIOR_OF;
  "INTERIOR_OF_INTERIOR_OF",INTERIOR_OF_INTERIOR_OF;
  "INTERIOR_OF_SUBSET",INTERIOR_OF_SUBSET;
  "INTERIOR_OF_SUBSET_CLOSURE_OF",INTERIOR_OF_SUBSET_CLOSURE_OF;
  "SUBSET_INTERIOR_OF_EQ",SUBSET_INTERIOR_OF_EQ;
  "INTERIOR_OF_MONO",INTERIOR_OF_MONO;
  "INTERIOR_OF_MAXIMAL",INTERIOR_OF_MAXIMAL;
  "INTERIOR_OF_MAXIMAL_EQ",INTERIOR_OF_MAXIMAL_EQ;
  "INTERIOR_OF_SUBSET_TOPSPACE",INTERIOR_OF_SUBSET_TOPSPACE;
  "INTERIOR_OF_INTER",INTERIOR_OF_INTER;
  "UNION_INTERIOR_OF_SUBSET",UNION_INTERIOR_OF_SUBSET;
  "INTERIOR_OF_COMPLEMENT",INTERIOR_OF_COMPLEMENT;
  "INTERIOR_OF_CLOSURE_OF",INTERIOR_OF_CLOSURE_OF;
  "CLOSURE_OF_INTERIOR_OF",CLOSURE_OF_INTERIOR_OF;
  "CLOSURE_OF_COMPLEMENT",CLOSURE_OF_COMPLEMENT;
  "INTERIOR_OF_EQ_EMPTY_COMPLEMENT",INTERIOR_OF_EQ_EMPTY_COMPLEMENT;
  "CLOSURE_OF_EQ_UNIV",CLOSURE_OF_EQ_UNIV;
  "INTERIOR_OF_CLOSED_IN_UNION_EMPTY_INTERIOR_OF",
  INTERIOR_OF_CLOSED_IN_UNION_EMPTY_INTERIOR_OF;
  "INTERIOR_OF_UNION_EQ_EMPTY",INTERIOR_OF_UNION_EQ_EMPTY;
  "FRONTIER_OF_CLOSURES",FRONTIER_OF_CLOSURES;
  "INTERIOR_OF_UNION_FRONTIER_OF",INTERIOR_OF_UNION_FRONTIER_OF;
  "FRONTIER_OF_RESTRICT",FRONTIER_OF_RESTRICT;
  "CLOSED_IN_FRONTIER_OF",CLOSED_IN_FRONTIER_OF;
  "FRONTIER_OF_SUBSET_TOPSPACE",FRONTIER_OF_SUBSET_TOPSPACE;
  "CLOPEN_IN_EQ_FRONTIER_OF",CLOPEN_IN_EQ_FRONTIER_OF;
  "FRONTIER_OF_EQ_EMPTY",FRONTIER_OF_EQ_EMPTY;
  "FRONTIER_OF_OPEN_IN",FRONTIER_OF_OPEN_IN;
  "FRONTIER_OF_OPEN_IN_STRADDLE_INTER",FRONTIER_OF_OPEN_IN_STRADDLE_INTER;
  "FRONTIER_OF_SUBSET_CLOSED_IN",FRONTIER_OF_SUBSET_CLOSED_IN;
  "FRONTIER_OF_EMPTY",FRONTIER_OF_EMPTY;
  "FRONTIER_OF_TOPSPACE",FRONTIER_OF_TOPSPACE;
  "FRONTIER_OF_SUBSET_EQ",FRONTIER_OF_SUBSET_EQ;
  "FRONTIER_OF_COMPLEMENT",FRONTIER_OF_COMPLEMENT;
  "FRONTIER_OF_DISJOINT_EQ",FRONTIER_OF_DISJOINT_EQ;
  "FRONTIER_OF_DISJOINT_EQ_ALT",FRONTIER_OF_DISJOINT_EQ_ALT;
  "FRONTIER_OF_INTER",FRONTIER_OF_INTER;
  "FRONTIER_OF_INTER_SUBSET",FRONTIER_OF_INTER_SUBSET;
  "FRONTIER_OF_INTER_CLOSED_IN",FRONTIER_OF_INTER_CLOSED_IN;
  "FRONTIER_OF_UNION_SUBSET",FRONTIER_OF_UNION_SUBSET;
  "FRONTIER_OF_FRONTIER_OF_SUBSET",FRONTIER_OF_FRONTIER_OF_SUBSET;
  "INTERIOR_OF_CLOSURE_OF_IDEMP",INTERIOR_OF_CLOSURE_OF_IDEMP;
  "CLOSURE_OF_INTERIOR_OF_IDEMP",CLOSURE_OF_INTERIOR_OF_IDEMP;
  "INTERIOR_OF_FRONTIER_OF",INTERIOR_OF_FRONTIER_OF];;

let topdec_library_connected =
 [
  "CONNECTED_IN_SUBSET_TOPSPACE",CONNECTED_IN_SUBSET_TOPSPACE;
  "CONNECTED_IN_TOPSPACE",CONNECTED_IN_TOPSPACE;
  "CONNECTED_SPACE_SUBTOPOLOGY",CONNECTED_SPACE_SUBTOPOLOGY;
  "CONNECTED_IN_SUBTOPOLOGY",CONNECTED_IN_SUBTOPOLOGY;
  "CONNECTED_SPACE_FRONTIER_EQ_EMPTY",CONNECTED_SPACE_FRONTIER_EQ_EMPTY;
  "CONNECTED_IN_EMPTY",CONNECTED_IN_EMPTY;
  "CONNECTED_SPACE_TOPSPACE_EMPTY",CONNECTED_SPACE_TOPSPACE_EMPTY;
  "CONNECTED_IN_ABSOLUTE",CONNECTED_IN_ABSOLUTE;
  "CONNECTED_IN_UNION",CONNECTED_IN_UNION;
  "CONNECTED_IN_INTERMEDIATE_CLOSURE_OF",
  CONNECTED_IN_INTERMEDIATE_CLOSURE_OF;
  "CONNECTED_IN_CLOSURE_OF",CONNECTED_IN_CLOSURE_OF;
  "CONNECTED_IN_SUBSET_SEPARATED_UNION",CONNECTED_IN_SUBSET_SEPARATED_UNION;
  "CONNECTED_IN_NONSEPARATED_UNION",CONNECTED_IN_NONSEPARATED_UNION;
  "CONNECTED_IN_CLOPEN_CASES",CONNECTED_IN_CLOPEN_CASES;
  "CONNECTED_IN_INTER_FRONTIER_OF",CONNECTED_IN_INTER_FRONTIER_OF];;

let topdec_library_subtopology =
 [
  "OPEN_IN_SUBSET_TOPSPACE",OPEN_IN_SUBSET_TOPSPACE;
  "OPEN_INTER_OPEN_IN_SUBTOPOLOGY",OPEN_INTER_OPEN_IN_SUBTOPOLOGY;
  "OPEN_IN_SUBTOPOLOGY_INTER_OPEN",OPEN_IN_SUBTOPOLOGY_INTER_OPEN;
  "OPEN_IN_SUBSET_TRANS",OPEN_IN_SUBSET_TRANS;
  "OPEN_IN_OPEN_SUBTOPOLOGY",OPEN_IN_OPEN_SUBTOPOLOGY;
  "OPEN_IN_SUBTOPOLOGY_INTER_SUBSET",OPEN_IN_SUBTOPOLOGY_INTER_SUBSET;
  "OPEN_IN_SUBTOPOLOGY_INTER_OPEN_IN",OPEN_IN_SUBTOPOLOGY_INTER_OPEN_IN;
  "TOPSPACE_SUBTOPOLOGY",TOPSPACE_SUBTOPOLOGY;
  "TOPSPACE_SUBTOPOLOGY_SUBSET",TOPSPACE_SUBTOPOLOGY_SUBSET;
  "TOPSPACE_SUBTOPOLOGY_IS_SUBSET",TOPSPACE_SUBTOPOLOGY_IS_SUBSET;
  "OPEN_IN_TRANS",OPEN_IN_TRANS;
  "CLOSED_IN_SUBSET_TOPSPACE",CLOSED_IN_SUBSET_TOPSPACE;
  "CLOSED_INTER_CLOSED_IN_SUBTOPOLOGY",CLOSED_INTER_CLOSED_IN_SUBTOPOLOGY;
  "CLOSED_IN_SUBTOPOLOGY_INTER_CLOSED",CLOSED_IN_SUBTOPOLOGY_INTER_CLOSED;
  "CLOSED_IN_SUBSET_TRANS",CLOSED_IN_SUBSET_TRANS;
  "CLOSED_IN_CLOSED_SUBTOPOLOGY",CLOSED_IN_CLOSED_SUBTOPOLOGY;
  "CLOSED_IN_SUBTOPOLOGY_INTER_SUBSET",CLOSED_IN_SUBTOPOLOGY_INTER_SUBSET;
  "CLOSED_IN_SUBTOPOLOGY_INTER_CLOSED_IN",
  CLOSED_IN_SUBTOPOLOGY_INTER_CLOSED_IN;
  "CLOSED_IN_TRANS",CLOSED_IN_TRANS;
  "OPEN_IN_TOPSPACE_EMPTY",OPEN_IN_TOPSPACE_EMPTY;
  "CLOSED_IN_TOPSPACE_EMPTY",CLOSED_IN_TOPSPACE_EMPTY;
  "OPEN_IN_SUBTOPOLOGY_EMPTY",OPEN_IN_SUBTOPOLOGY_EMPTY;
  "CLOSED_IN_SUBTOPOLOGY_EMPTY",CLOSED_IN_SUBTOPOLOGY_EMPTY;
  "OPEN_IN_SUBTOPOLOGY_REFL",OPEN_IN_SUBTOPOLOGY_REFL;
  "CLOSED_IN_SUBTOPOLOGY_REFL",CLOSED_IN_SUBTOPOLOGY_REFL;
  "OPEN_IN_IMP_SUBSET",OPEN_IN_IMP_SUBSET;
  "CLOSED_IN_IMP_SUBSET",CLOSED_IN_IMP_SUBSET;
  "OPEN_IN_TRANS_FULL",OPEN_IN_TRANS_FULL;
  "CLOSED_IN_TRANS_FULL",CLOSED_IN_TRANS_FULL;
  "OPEN_IN_SUBTOPOLOGY_DIFF_CLOSED",OPEN_IN_SUBTOPOLOGY_DIFF_CLOSED;
  "CLOSED_IN_SUBTOPOLOGY_DIFF_OPEN",CLOSED_IN_SUBTOPOLOGY_DIFF_OPEN;
  "OPEN_IN_SUBTOPOLOGY_UNION",OPEN_IN_SUBTOPOLOGY_UNION;
  "CLOSED_IN_SUBTOPOLOGY_UNION",CLOSED_IN_SUBTOPOLOGY_UNION;
  "CLOSURE_OF_SUBTOPOLOGY",CLOSURE_OF_SUBTOPOLOGY;
  "CLOSURE_OF_SUBSET_SUBTOPOLOGY",CLOSURE_OF_SUBSET_SUBTOPOLOGY;
  "CLOSURE_OF_SUBTOPOLOGY_SUBSET",CLOSURE_OF_SUBTOPOLOGY_SUBSET;
  "CLOSURE_OF_SUBTOPOLOGY_MONO",CLOSURE_OF_SUBTOPOLOGY_MONO;
  "CLOSED_IN_INTER_CLOSURE_OF",CLOSED_IN_INTER_CLOSURE_OF;
  "CLOSURE_OF_OPEN_IN_SUBTOPOLOGY_INTER_CLOSURE_OF",
  CLOSURE_OF_OPEN_IN_SUBTOPOLOGY_INTER_CLOSURE_OF;
  "CLOSURE_OF_SUBTOPOLOGY_OPEN",CLOSURE_OF_SUBTOPOLOGY_OPEN;
  "INTERIOR_OF_SUBSET_SUBTOPOLOGY",INTERIOR_OF_SUBSET_SUBTOPOLOGY;
  "INTERIOR_OF_SUBTOPOLOGY_SUBSET",INTERIOR_OF_SUBTOPOLOGY_SUBSET;
  "INTERIOR_OF_SUBTOPOLOGY_SUBSETS",INTERIOR_OF_SUBTOPOLOGY_SUBSETS;
  "INTERIOR_OF_SUBTOPOLOGY_MONO",INTERIOR_OF_SUBTOPOLOGY_MONO;
  "INTERIOR_OF_SUBTOPOLOGY_OPEN",INTERIOR_OF_SUBTOPOLOGY_OPEN;
  "FRONTIER_OF_SUBSET_SUBTOPOLOGY",FRONTIER_OF_SUBSET_SUBTOPOLOGY;
  "FRONTIER_OF_SUBTOPOLOGY_SUBSET",FRONTIER_OF_SUBTOPOLOGY_SUBSET;
  "FRONTIER_OF_SUBTOPOLOGY_MONO",FRONTIER_OF_SUBTOPOLOGY_MONO;
  "FRONTIER_OF_SUBTOPOLOGY_OPEN",FRONTIER_OF_SUBTOPOLOGY_OPEN;
  "OPEN_IN_SUBSET_TOPSPACE_EQ",OPEN_IN_SUBSET_TOPSPACE_EQ];;

let topdec_library_separated =
 [
  "SEPARATED_IN_EMPTY",SEPARATED_IN_EMPTY;
  "SEPARATED_IN_REFL",SEPARATED_IN_REFL; "SEPARATED_IN_SYM",SEPARATED_IN_SYM;
  "SEPARATED_IN_IMP_DISJOINT",SEPARATED_IN_IMP_DISJOINT;
  "SEPARATED_IN_MONO",SEPARATED_IN_MONO;
  "SEPARATED_IN_OPEN_SETS",SEPARATED_IN_OPEN_SETS;
  "SEPARATED_IN_CLOSED_SETS",SEPARATED_IN_CLOSED_SETS;
  "SEPARATED_IN_COMPLEMENT",SEPARATED_IN_COMPLEMENT;
  "SEPARATED_IN_SUBTOPOLOGY",SEPARATED_IN_SUBTOPOLOGY;
  "SEPARATED_IN_UNION",SEPARATED_IN_UNION;
  "SEPARATED_IN_DIFFS",SEPARATED_IN_DIFFS;
  "SEPARATION_CLOSED_IN_UNION_GEN",SEPARATION_CLOSED_IN_UNION_GEN;
  "SEPARATION_OPEN_IN_UNION_GEN",SEPARATION_OPEN_IN_UNION_GEN;
  "SEPARATED_IN_FULL",SEPARATED_IN_FULL];;

(* The others that are proved, among all the theorems of metric.ml that      *)
(* mention these notions, including four definitions.                        *)

let topdec_library_more =
 [
  "FRONTIER_OF_FRONTIER_OF",FRONTIER_OF_FRONTIER_OF;
  "FRONTIER_OF_FRONTIER_OF_FRONTIER_OF",FRONTIER_OF_FRONTIER_OF_FRONTIER_OF;
  "INTERIOR_OF_FRONTIER_OF_EMPTY",INTERIOR_OF_FRONTIER_OF_EMPTY;
  "REGULAR_CLOSED_IN",REGULAR_CLOSED_IN;
  "REGULAR_CLOSURE_OF_IMP_THIN_FRONTIER_OF",
  REGULAR_CLOSURE_OF_IMP_THIN_FRONTIER_OF;
  "REGULAR_CLOSURE_OF_INTERIOR_OF",REGULAR_CLOSURE_OF_INTERIOR_OF;
  "REGULAR_INTERIOR_OF_CLOSURE_OF",REGULAR_INTERIOR_OF_CLOSURE_OF;
  "REGULAR_INTERIOR_OF_IMP_THIN_FRONTIER_OF",
  REGULAR_INTERIOR_OF_IMP_THIN_FRONTIER_OF;
  "REGULAR_OPEN_IN",REGULAR_OPEN_IN;
  "THIN_FRONTIER_OF_CIC",THIN_FRONTIER_OF_CIC;
  "THIN_FRONTIER_OF_ICI",THIN_FRONTIER_OF_ICI;
  "THIN_FRONTIER_OF_SUBSET",THIN_FRONTIER_OF_SUBSET; "closed_in",closed_in;
  "connected_in",connected_in; "frontier_of",frontier_of;
  "separated_in",separated_in];;

(* Those that TOPDEC_SEARCH_TAC proves in addition.                          *)

let topdec_library_search =
 [
  "CLOSED_IN_SUBTOPOLOGY",CLOSED_IN_SUBTOPOLOGY;
  "CLOSED_IN_SUBTOPOLOGY_ALT",CLOSED_IN_SUBTOPOLOGY_ALT;
  "OPEN_IN_SUBTOPOLOGY",OPEN_IN_SUBTOPOLOGY;
  "OPEN_IN_SUBTOPOLOGY_ALT",OPEN_IN_SUBTOPOLOGY_ALT;
  "CLOSURE_OF_UNIQUE",CLOSURE_OF_UNIQUE;
  "INTERIOR_OF_UNIQUE",INTERIOR_OF_UNIQUE;
  "INTERIOR_OF_EQ_EMPTY",INTERIOR_OF_EQ_EMPTY;
  "INTERIOR_OF_EQ_EMPTY_ALT",INTERIOR_OF_EQ_EMPTY_ALT;
  "DENSE_INTERSECTS_OPEN",DENSE_INTERSECTS_OPEN];;

(* Theorems from the same parts of the library that are outside the          *)
(* language (families of sets, singletons, finiteness, other topologies,     *)
(* maps, quantified hypotheses, ...).  The rule cannot prove them, but it    *)
(* must not report a theorem as "not valid".                                 *)

let topdec_library_outside =
 [
  "OPEN_IN_CLAUSES",OPEN_IN_CLAUSES; "OPEN_IN_UNIONS",OPEN_IN_UNIONS;
  "OPEN_IN_INTERS",OPEN_IN_INTERS; "OPEN_IN_SUBOPEN",OPEN_IN_SUBOPEN;
  "CLOSED_IN_INTERS",CLOSED_IN_INTERS; "FORALL_OPEN_IN",FORALL_OPEN_IN;
  "FORALL_CLOSED_IN",FORALL_CLOSED_IN; "EXISTS_OPEN_IN",EXISTS_OPEN_IN;
  "EXISTS_CLOSED_IN",EXISTS_CLOSED_IN;
  "TOPOLOGY_FINER_CLOSED_IN",TOPOLOGY_FINER_CLOSED_IN;
  "CLOSED_IN_UNIONS",CLOSED_IN_UNIONS; "TOPOLOGY_EQ_ALT",TOPOLOGY_EQ_ALT;
  "CARD_EQ_OPEN_CLOSED_IN_SETS",CARD_EQ_OPEN_CLOSED_IN_SETS;
  "IN_CLOSURE_OF",IN_CLOSURE_OF; "CLOSURE_OF",CLOSURE_OF;
  "CLOSURE_OF_ALT",CLOSURE_OF_ALT;
  "DERIVED_SET_OF_SUBSET_CLOSURE_OF",DERIVED_SET_OF_SUBSET_CLOSURE_OF;
  "CLOSURE_OF_UNIONS",CLOSURE_OF_UNIONS;
  "CLOSED_IN_CONTAINS_DERIVED_SET",CLOSED_IN_CONTAINS_DERIVED_SET;
  "DERIVED_SET_SUBSET_GEN",DERIVED_SET_SUBSET_GEN;
  "DERIVED_SET_SUBSET",DERIVED_SET_SUBSET;
  "CLOSED_IN_DERIVED_SET",CLOSED_IN_DERIVED_SET;
  "CLOSURE_OF_HULL",CLOSURE_OF_HULL; "CLOSURE_OF_UNIQUE",CLOSURE_OF_UNIQUE;
  "FORALL_IN_CLOSURE_OF_GEN",FORALL_IN_CLOSURE_OF_GEN;
  "FORALL_IN_CLOSURE_OF",FORALL_IN_CLOSURE_OF;
  "FORALL_IN_CLOSURE_OF_UNIV",FORALL_IN_CLOSURE_OF_UNIV;
  "DISCRETE_TOPOLOGY_CLOSURE_OF",DISCRETE_TOPOLOGY_CLOSURE_OF;
  "INTERIOR_OF_UNIQUE",INTERIOR_OF_UNIQUE;
  "INTERIOR_OF_INTERS_SUBSET",INTERIOR_OF_INTERS_SUBSET;
  "INTERIOR_OF_EQ_EMPTY",INTERIOR_OF_EQ_EMPTY;
  "INTERIOR_OF_EQ_EMPTY_ALT",INTERIOR_OF_EQ_EMPTY_ALT;
  "INTERIOR_OF_UNIONS_OPEN_IN_SUBSETS",INTERIOR_OF_UNIONS_OPEN_IN_SUBSETS;
  "DENSE_INTERSECTS_OPEN",DENSE_INTERSECTS_OPEN;
  "DISCRETE_TOPOLOGY_INTERIOR_OF",DISCRETE_TOPOLOGY_INTERIOR_OF;
  "FRONTIER_OF_UNIONS_SUBSET",FRONTIER_OF_UNIONS_SUBSET;
  "DISCRETE_TOPOLOGY_FRONTIER_OF",DISCRETE_TOPOLOGY_FRONTIER_OF;
  "CONNECTED_SPACE_EQ",CONNECTED_SPACE_EQ;
  "CONNECTED_SPACE_CLOSED_IN",CONNECTED_SPACE_CLOSED_IN;
  "CONNECTED_SPACE_CLOSED_IN_EQ",CONNECTED_SPACE_CLOSED_IN_EQ;
  "CONNECTED_SPACE_CLOPEN_IN",CONNECTED_SPACE_CLOPEN_IN;
  "CONNECTED_SPACE_EQ_FRONTIER_EQ_EMPTY",CONNECTED_SPACE_EQ_FRONTIER_EQ_EMPTY;
  "CONNECTED_IN",CONNECTED_IN; "CONNECTED_IN_CLOSED_IN",CONNECTED_IN_CLOSED_IN;
  "CONNECTED_IN_SING",CONNECTED_IN_SING;
  "CONNECTED_IN_UNIONS",CONNECTED_IN_UNIONS;
  "CONNECTED_SPACE_SUBCONNECTED",CONNECTED_SPACE_SUBCONNECTED;
  "CONNECTED_IN_EQ_NOT_SEPARATED",CONNECTED_IN_EQ_NOT_SEPARATED;
  "CONNECTED_IN_EQ_NOT_SEPARATED_SUBSET",CONNECTED_IN_EQ_NOT_SEPARATED_SUBSET;
  "CONNECTED_SPACE_EQ_NOT_SEPARATED",CONNECTED_SPACE_EQ_NOT_SEPARATED;
  "CONNECTED_SPACE_EQ_NOT_SEPARATED_SUBSET",
  CONNECTED_SPACE_EQ_NOT_SEPARATED_SUBSET;
  "CONNECTED_IN_UNIONS_STRONG",CONNECTED_IN_UNIONS_STRONG;
  "CONNECTED_IN_CHAIN",CONNECTED_IN_CHAIN;
  "CONNECTED_IN_CHAIN_GEN",CONNECTED_IN_CHAIN_GEN;
  "CONNECTED_IN_NEST",CONNECTED_IN_NEST;
  "CONNECTED_IN_NEST_GEN",CONNECTED_IN_NEST_GEN;
  "CONNECTED_IN_EQ_SUBSET_SEPARATED_UNION",
  CONNECTED_IN_EQ_SUBSET_SEPARATED_UNION;
  "CONNECTED_SPACE_CLOSURES",CONNECTED_SPACE_CLOSURES;
  "CONNECTED_IN_CONTINUOUS_MAP_IMAGE",CONNECTED_IN_CONTINUOUS_MAP_IMAGE;
  "HOMEOMORPHIC_CONNECTED_SPACE",HOMEOMORPHIC_CONNECTED_SPACE;
  "ISTOPOLOGY_SUBTOPOLOGY",ISTOPOLOGY_SUBTOPOLOGY;
  "ISTOPOLOGY_RELATIVE_TO",ISTOPOLOGY_RELATIVE_TO;
  "OPEN_IN_SUBTOPOLOGY",OPEN_IN_SUBTOPOLOGY;
  "TOPOLOGY_FINER_SUBTOPOLOGY",TOPOLOGY_FINER_SUBTOPOLOGY;
  "OPEN_IN_RELATIVE_TO",OPEN_IN_RELATIVE_TO;
  "OPEN_IN_SUBTOPOLOGY_ALT",OPEN_IN_SUBTOPOLOGY_ALT;
  "CLOSED_IN_SUBTOPOLOGY",CLOSED_IN_SUBTOPOLOGY;
  "CLOSED_IN_RELATIVE_TO",CLOSED_IN_RELATIVE_TO;
  "CLOSED_IN_SUBTOPOLOGY_ALT",CLOSED_IN_SUBTOPOLOGY_ALT;
  "SUBTOPOLOGY_SUBTOPOLOGY",SUBTOPOLOGY_SUBTOPOLOGY;
  "SUBTOPOLOGY_SUPERSET",SUBTOPOLOGY_SUPERSET;
  "SUBTOPOLOGY_TOPSPACE",SUBTOPOLOGY_TOPSPACE;
  "SUBTOPOLOGY_UNIV",SUBTOPOLOGY_UNIV;
  "SUBTOPOLOGY_RESTRICT",SUBTOPOLOGY_RESTRICT;
  "SUBTOPOLOGY_DISCRETE_TOPOLOGY",SUBTOPOLOGY_DISCRETE_TOPOLOGY;
  "DISCRETE_SPACE_SUBTOPOLOGY",DISCRETE_SPACE_SUBTOPOLOGY;
  "ISTOPOLOGY_BASE_ALT",ISTOPOLOGY_BASE_ALT;
  "ISTOPOLOGY_BASE_EQ",ISTOPOLOGY_BASE_EQ; "ISTOPOLOGY_BASE",ISTOPOLOGY_BASE;
  "MINIMAL_TOPOLOGY_BASE",MINIMAL_TOPOLOGY_BASE;
  "OPEN_IN_TOPOLOGY_BASE_UNIQUE",OPEN_IN_TOPOLOGY_BASE_UNIQUE;
  "TOPOLOGY_BASE_UNIQUE",TOPOLOGY_BASE_UNIQUE;
  "TOPOLOGY_BASES_EQ",TOPOLOGY_BASES_EQ;
  "ISTOPOLOGY_SUBBASE",ISTOPOLOGY_SUBBASE; "OPEN_IN_SUBBASE",OPEN_IN_SUBBASE;
  "TOPSPACE_SUBBASE",TOPSPACE_SUBBASE;
  "MINIMAL_TOPOLOGY_SUBBASE",MINIMAL_TOPOLOGY_SUBBASE;
  "ISTOPOLOGY_SUBBASE_UNIV",ISTOPOLOGY_SUBBASE_UNIV;
  "SEPARATED_IN_DISCRETE_TOPOLOGY",SEPARATED_IN_DISCRETE_TOPOLOGY;
  "SEPARATED_EQ_DISTINGUISHABLE",SEPARATED_EQ_DISTINGUISHABLE;
  "SEPARATED_IN_UNIONS",SEPARATED_IN_UNIONS;
  "HOMEOMORPHIC_MAP_SEPARATION",HOMEOMORPHIC_MAP_SEPARATION;
  "T1_SPACE_EXPANSIVE",T1_SPACE_EXPANSIVE; "T1_SPACE_ALT",T1_SPACE_ALT;
  "T1_SPACE_SEPARATED_IN",T1_SPACE_SEPARATED_IN;
  "T1_SPACE_DERIVED_SET_OF_SING",T1_SPACE_DERIVED_SET_OF_SING;
  "T1_SPACE_DERIVED_SET_OF_FINITE",T1_SPACE_DERIVED_SET_OF_FINITE;
  "T1_SPACE_CLOSED_IN_SING",T1_SPACE_CLOSED_IN_SING;
  "CLOSED_IN_T1_SING",CLOSED_IN_T1_SING;
  "T1_SPACE_CLOSED_IN_FINITE",T1_SPACE_CLOSED_IN_FINITE;
  "CLOSURE_OF_SING",CLOSURE_OF_SING; "SEPARATED_IN_SING",SEPARATED_IN_SING];;

let topdec_test_library () =
  let problems = ref 0 in
  let summary tests bad what =
    problems := !problems + bad;
    report (string_of_int (length tests) ^ " library theorems" ^ what ^
            string_of_int bad ^ " not as expected") in
  let run tests =
    let bad = ref 0 in
    do_list
      (fun (name,th) ->
         let tm = concl th in
         try let th' = TOPDEC_RULE tm in
             if aconv (concl th') tm && hyp th' = [] then ()
             else (incr bad; print_string ("WRONG THEOREM: " ^ name ^ "\n"))
         with Failure m ->
           incr bad; print_string ("NOT PROVED: " ^ name ^ "\n"))
      tests;
    summary tests !bad " proved, " in
  topdec_show_countermodel := false;
  run topdec_library_basic;
  run topdec_library_connected;
  run topdec_library_subtopology;
  run topdec_library_separated;
  run topdec_library_more;
  let bad = ref 0 in
  do_list
    (fun (name,th) ->
       if can prove (concl th,TOPDEC_SEARCH_TAC) then ()
       else (incr bad; print_string ("NOT FOUND: " ^ name ^ "\n")))
    topdec_library_search;
  summary topdec_library_search !bad " proved by search, ";
  let bad = ref 0 in
  do_list
    (fun (name,th) ->
       try ignore(TOPDEC_RULE (concl th)); incr bad;
           print_string ("NOW PROVED: " ^ name ^ "\n")
       with Failure m ->
         if m = topdec_not_understood then ()
         else (incr bad;
               print_string ("WRONG REPORT (" ^ m ^ "): " ^ name ^ "\n")))
    topdec_library_outside;
  summary topdec_library_outside !bad " reported as outside the language, ";
  topdec_show_countermodel := true;
  if !problems > 0 then failwith "topdec_test_library" else ();;

(* ------------------------------------------------------------------------- *)
(* Random goals.  Each is either proved, with the result checked, or         *)
(* reported as not valid (the counter-model is checked inside Topdec).       *)
(* The numbers come from a small linear congruential generator, so that      *)
(* the goals are the same whatever the version of OCaml.                     *)
(* ------------------------------------------------------------------------- *)

let topdec_test_random n seed =
  let state = ref seed in
  let random k =
    state := (!state * 69069 + 12345) land 536870911;
    (!state / 65536) mod k in
  let s = `s:A->bool` and t = `t:A->bool` in
  let bin tm a b = vsubst [a,`a:A->bool`; b,`b:A->bool`] tm
  and un tm a = vsubst [a,`a:A->bool`] tm in
  let rec rfm d =
    if d = 0 || random 5 = 0 then
      (match random 9 with
         0 -> `{}:A->bool`
       | 1 -> `(:A)`
       | 2 -> `topspace(top:A topology)`
       | k -> if k mod 2 = 0 then s else t)
    else
      (match random 8 with
         0 -> bin `(a:A->bool) UNION b` (rfm (d - 1)) (rfm (d - 1))
       | 1 -> bin `(a:A->bool) INTER b` (rfm (d - 1)) (rfm (d - 1))
       | 2 -> bin `(a:A->bool) DIFF b` (rfm (d - 1)) (rfm (d - 1))
       | 3 -> un `(top:A topology) interior_of a` (rfm (d - 1))
       | 4 -> un `(top:A topology) closure_of a` (rfm (d - 1))
       | 5 -> un `(top:A topology) frontier_of a` (rfm (d - 1))
       | 6 -> un `(top:A topology) interior_of a` (rfm (d - 1))
       | _ -> un `(top:A topology) closure_of a` (rfm (d - 1))) in
  let ratom () =
    if random 3 = 0 then
      (if random 6 = 0 then `connected_space (top:A topology)`
       else un `connected_in (top:A topology) a` (rfm 1)) else
    match random 10 with
      0 -> un `(a:A->bool) = {}` (rfm 2)
    | 1 -> bin `(a:A->bool) SUBSET b` (rfm 2) (rfm 2)
    | 2 -> bin `(a:A->bool) = b` (rfm 2) (rfm 2)
    | 3 -> un `open_in (top:A topology) a` (rfm 1)
    | 4 -> un `closed_in (top:A topology) a` (rfm 1)
    | 5 -> un `(x:A) IN a` (rfm 2)
    | 6 -> bin `DISJOINT (a:A->bool) b` (rfm 2) (rfm 2)
    | 7 -> un `(y:A) IN a` (rfm 2)
    | 8 -> bin `separated_in (top:A topology) a b` (rfm 1) (rfm 1)
    | _ ->
        (match random 7 with
           0 -> bin `open_in (subtopology (top:A topology) b) a`
                    (rfm 1) (rfm 1)
         | 1 -> bin `closed_in (subtopology (top:A topology) b) a`
                    (rfm 1) (rfm 1)
         | 2 -> bin `connected_in (subtopology (top:A topology) b) a`
                    (rfm 1) (rfm 1)
         | 3 -> bin `(subtopology (top:A topology) b) closure_of a SUBSET a`
                    (rfm 1) (rfm 1)
         | 4 -> bin `a SUBSET (subtopology (top:A topology) b) interior_of a`
                    (rfm 1) (rfm 1)
         | 5 -> bin `(subtopology (top:A topology) b) frontier_of a = {}`
                    (rfm 1) (rfm 1)
         | _ -> bin `(a:A->bool) SUBSET b` (rfm 3) (rfm 2)) in
  let rstmt () =
    match random 7 with
      0 -> ratom ()
    | 1 -> mk_imp(ratom (),ratom ())
    | 2 -> mk_imp(mk_conj(ratom (),ratom ()),ratom ())
    | 3 -> mk_imp(ratom (),mk_disj(ratom (),ratom ()))
    | 4 -> mk_iff(ratom (),ratom ())
    | 5 -> mk_imp(mk_conj(ratom (),mk_neg(ratom ())),ratom ())
    | _ -> mk_imp(mk_conj(ratom (),mk_conj(ratom (),ratom ())),
                  mk_conj(ratom (),ratom ())) in
  let proved = ref 0 and invalid = ref 0 and gaveup = ref 0
  and errors = ref 0 in
  topdec_show_countermodel := false;
  for i = 1 to n do
    let tm =
      list_mk_forall([`top:A topology`; s; t; `x:A`; `y:A`],rstmt ()) in
    (try let th = TOPDEC_RULE tm in
         if aconv (concl th) tm && hyp th = [] then incr proved
         else (incr errors;
               print_string ("WRONG THEOREM: " ^ string_of_term tm ^ "\n"))
     with Failure m ->
       if m = topdec_not_valid then incr invalid
       else if m = topdec_gave_up
       then incr gaveup
       else (incr errors;
             print_string ("ERROR " ^ m ^ " on " ^ string_of_term tm ^ "\n")))
  done;
  topdec_show_countermodel := true;
  report
   ("topdec_test_random: " ^ string_of_int n ^ " goals, " ^
    string_of_int !proved ^ " proved, " ^
    string_of_int !invalid ^ " not valid, " ^
    string_of_int !gaveup ^ " gave up, " ^
    string_of_int !errors ^ " errors");
  if !errors + !gaveup > 0 then failwith "topdec_test_random" else ();;

(* ------------------------------------------------------------------------- *)
(* Run the tests.                                                            *)
(* ------------------------------------------------------------------------- *)

time topdec_test_examples ();;

time topdec_test_library ();;

time (topdec_test_random 1000) 1;;
