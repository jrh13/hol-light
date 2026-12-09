(* ========================================================================= *)
(*                          HOL LIGHT unit tests                             *)
(* ========================================================================= *)

let assert_conv conv tm tm' =
  let asl,etm = dest_thm(conv tm) in
  assert (asl = [] && is_eq etm && lhs etm = tm && rhs etm = tm');;

(* ------------------------------------------------------------------------- *)
(* Test verbose descriptive names for quantifiers/logical consts.            *)
(* ------------------------------------------------------------------------- *)

assert (`T` = `true`);;
assert (`F` = `false`);;
assert (`!(x:A). P x` = `forall (x:A). P x`);;
assert (`?(x:A). P x` = `exists (x:A). P x`);;
assert (`?!(x:A). P x` = `existsunique (x:A). P x`);;

(* ------------------------------------------------------------------------- *)
(* Test COMPUTE_CONVs.                                                       *)
(* ------------------------------------------------------------------------- *)

assert (rhs (concl (NUM_COMPUTE_CONV `if x then 1 + 2 else 3 + 4`))
              = `if x then 1 + 2 else 3 + 4`);;
assert (rhs (concl (NUM_COMPUTE_CONV `if true then 1 + 2 else 3 + 4`))
              = `3`);;
assert (rhs (concl (NUM_COMPUTE_CONV `\x. x + (1 + 2)`))
        = `\x. x + (1 + 2)`);;
assert (rhs (concl (NUM_COMPUTE_CONV `(\x. x + (1 + 2)) (3 + 4)`))
        = `10`);;
(* Arguments are reduced when the fn is a constant. *)
assert (rhs (concl (NUM_COMPUTE_CONV `(unknown_fn:num->num) (1+2)`))
        = `(unknown_fn:num->num) 3`);;

(* ------------------------------------------------------------------------- *)
(* Test list-specific evaluation conversions.                                *)
(* ------------------------------------------------------------------------- *)

assert_conv LIST_OF_SEQ_CONV
 `list_of_seq (\i. f(i + 17):B) 3` `[f (0 + 17):B; f (1 + 17); f (2 + 17)]`;;

assert_conv EL_CONV `EL 1 [0;1;2;3;4]` `1`;;

assert_conv LENGTH_CONV `LENGTH[1;2;3;4;5]` `5`;;

assert_conv REVERSE_CONV `REVERSE[a:X;b;c;d]` `[d:X;c;b;a]`;;

(* ------------------------------------------------------------------------- *)
(* Test basic_compset.                                                       *)
(* ------------------------------------------------------------------------- *)

let _ =
  let open Compute in
  let cs = basic_compset() in
  let cv = CBV_CONV cs in
  let wcv = WEAK_CBV_CONV cs in begin

  (* Generalized abstraction *)
  assert (rhs (concl (wcv `(\((x,y),(z,w)). x + y + z + w) ((1,2),(3,4))`)) =
          `1 + 2 + 3 + 4`);
  assert (rhs (concl (cv `(\((x,y),(z,w)). x + y + z + w) ((1,2),(3,4))`)) =
          `1 + 2 + 3 + 4`);

  (* Abstraction body is not reduced if WEAK_CBV is used *)
  assert (rhs (concl (wcv
          `(\((x,y),(z,w)):(num#num)#(num#num). true /\ true)`)) =
        `(\((x,y),(z,w)):(num#num)#(num#num). true /\ true)`);
  assert (rhs (concl (cv
          `(\((x,y),(z,w)):(num#num)#(num#num). true /\ true)`)) =
          `(\((x,y),(z,w)):(num#num)#(num#num). true)`);

  (* Match *)
  assert (
    rhs (concl (wcv `match [1;2;3;4;5] with [] -> [] | CONS x (CONS y z) -> z`)) =
    `[3; 4; 5]`);
  assert (
    rhs (concl (cv `match [1;2;3;4;5] with [] -> [] | CONS x (CONS y z) -> z`)) =
    `[3; 4; 5]`);

  (* Let *)
  assert (rhs (concl (wcv `let x = 1 in x + 2`)) = `1 + 2`);
  assert (rhs (concl (cv `let x = 1 in x + 2`)) = `1 + 2`);
  end;;


(* ------------------------------------------------------------------------- *)
(* Test benign redefinition when polymorphic type is involved.               *)
(* ------------------------------------------------------------------------- *)

let _ = define `(h_benign:A list -> num) [] = 0 /\
                h_benign (CONS _ t) = 1 + h_benign t`;;
let _ = define `(h_benign:A list -> num) [] = 0 /\
                h_benign (CONS _ t) = 1 + h_benign t`;;


(* ------------------------------------------------------------------------- *)
(* Test benign redefinition of an inductive datatype.                        *)
(* ------------------------------------------------------------------------- *)

let _ = new_inductive_definition
  `(forall s. steps (step:S->S->bool) 0 (s:S) (s:S)) /\
   (forall s s'' n. (exists s'. step s s' /\ steps step n s' s'')
      ==> steps step (n+1) s s'')`;;
let _ = new_inductive_definition
  `(forall s. steps (step:S->S->bool) 0 (s:S) (s:S)) /\
   (forall s s'' n. (exists s'. step s s' /\ steps step n s' s'')
      ==> steps step (n+1) s s'')`;;

(* ------------------------------------------------------------------------- *)
(* Test benign redefinition of a coinductive definition.                     *)
(* ------------------------------------------------------------------------- *)

let _ = new_coinductive_definition
  `forall s s'. step s s' /\ diverges (step:S->S->bool) s'
                ==> diverges step s`;;
let _ = new_coinductive_definition
  `forall s s'. step s s' /\ diverges (step:S->S->bool) s'
                ==> diverges step s`;;


(* ------------------------------------------------------------------------- *)
(* Test the 'er' command of the subgoal package.                             *)
(* Each test case has a proof in the THEN form, followed by g-e(er) form.    *)
(* ------------------------------------------------------------------------- *)

(* case 1: 'er' has to rotate 1 subgoal *)
prove(`x + 1 = 1 + x /\ 1 + 1 = 2`,
    CONJ_TAC THENL [
        ALL_TAC;
        ARITH_TAC
    ] THEN REWRITE_TAC[ADD_SYM]);;
g `x + 1 = 1 + x /\ 1 + 1 = 2`;;
e(CONJ_TAC);;
	er(ALL_TAC);; (* rotates 1 subgoal *)
	e(ARITH_TAC);;
e(REWRITE_TAC[ADD_SYM]);;
top_thm();;

(* case 2: 'er' has to rotate 2 subgoals *)
prove(`(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2`,
    CONJ_TAC THENL [
        CONJ_TAC;
        ARITH_TAC
    ] THEN REWRITE_TAC[ADD_AC]);;
g `(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2`;;
e(CONJ_TAC);;
	er(CONJ_TAC);; (* rotates 2 subgoals *)
	e(ARITH_TAC);;
e(REWRITE_TAC[ADD_AC]);;
e(REWRITE_TAC[ADD_AC]);;
top_thm();;

(* case 2': 'er' has to rotate 2 subgoals. There is b(). *)
prove(`(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2`,
    CONJ_TAC THENL [
        CONJ_TAC;
        ARITH_TAC
    ] THEN REWRITE_TAC[ADD_AC]);;
g `(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2`;;
e(CONJ_TAC);;
	er(CONJ_TAC);; (* rotates 2 subgoals *)
	b();;
	er(CONJ_TAC);; (* rotates 2 subgoals *)
	e(ARITH_TAC);;
e(REWRITE_TAC[ADD_AC]);;
e(REWRITE_TAC[ADD_AC]);;
top_thm();;

(* case 3: 'er' has to rotate 0 subgoal *)
prove(`x + 1 = 1 + x /\ 1 + 1 = 2`,
    CONJ_TAC THENL [
        ARITH_TAC;
        ARITH_TAC
    ]);;
g `x + 1 = 1 + x /\ 1 + 1 = 2`;;
e(CONJ_TAC);;
	er(ARITH_TAC);; (* does not rotate since ARITH_TAC discharges the subgoal *)
	e(ARITH_TAC);;
top_thm();;


(* ------------------------------------------------------------------------- *)
(* Test functions in lib.                                                    *)
(* ------------------------------------------------------------------------- *)

assert (find_index ((=) 10) [0;10;20] = Some 1);;
assert (find_index ((=) 99) [0;10;20] = None);;
assert (index 10 [0;10;20] = 1);;
assert (not (can (index 99) [0;10;20]));;


(* ------------------------------------------------------------------------- *)
(* Test bignum.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Z.pow (Z.of_int 0) 0 is 1.
   Num.power_num (Num.num_of_int 0) (Num.num_of_int 0) is also 1. *)
assert (power_num (num 0) (num 0) = num 1);;
assert (pow (num 0) 0 = num 1);;

assert (power_num (num 2) (num 3) = num 8);;
assert (power_num (num 1 // num 2) (num 3) = (num 1 // num 8));;
assert (power_num (num 1 // num 2) (num 4) = (num 1 // num 16));;
assert (power_num (num 1 // num 2) (num (-3)) = num 8);;
assert (power_num (num 1 // num 2) (num (-4)) = num 16);;
assert (power_num (num 1 // num 2) (num 0) = num 1);;
assert (pow (num 2) 3 = num 8);;
assert (pow (num 1 // num 2) 3 = (num 1 // num 8));;
assert (pow (num 1 // num 2) 4 = (num 1 // num 16));;
assert (pow (num 1 // num 2) (-3) = num 8);;
assert (pow (num 1 // num 2) (-4) = num 16);;
assert (pow (num 1 // num 2) 0 = num 1);;

(* ------------------------------------------------------------------------- *)
(* Test UNIFY_REFL_TAC.                                                      *)
(* ------------------------------------------------------------------------- *)

let UNIFY_REFL_TAC_TEST = prove(`?x. 1 = x`, META_EXISTS_TAC THEN UNIFY_REFL_TAC);;
let UNIFY_REFL_TAC_TEST2 = prove(`?f. y + z = f y z`,
                META_EXISTS_TAC THEN UNIFY_REFL_TAC);;
let UNIFY_REFL_TAC_TEST3 = prove(`?f. y + 1 = f y 0`,
                META_EXISTS_TAC THEN UNIFY_REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Test ITAUT_TAC with metavariables of the goal from META_EXISTS_TAC inside *)
(* THEN, that it returns no metavariables of its own, and that the results   *)
(* of ITAUT_TAC and UNIFY_REFL_TAC do not depend on earlier calls of genvar. *)
(* ------------------------------------------------------------------------- *)

let _ =
  let tm1 = `?x:A. (P x ==> P x) /\ ((!y:B. Q y) ==> Q b)`
  and tm2 = `?x:A. (P x ==> P x) /\ (Q x ==> Q x)`
  and tm3 = `(!x:A. P x) ==> P a /\ P b`
  and tm4 = `y + 1 = (f:num->num->num) y 0` in
  let tac = META_EXISTS_TAC THEN CONJ_TAC THEN ITAUT_TAC in
  assert (concl(prove(tm1,tac)) = tm1 && concl(prove(tm2,tac)) = tm2);
  let (mvs,_),gls,_ = ITAUT_TAC([],tm3) in
  assert (mvs = [] && gls = []);
  let inst() = let (_,i),_,_ = UNIFY_REFL_TAC([],tm4) in i in
  let i1 = inst() in
  ignore(genvar `:num`);
  assert (inst() = i1);;


(* ------------------------------------------------------------------------- *)
(* Test instantiation of variables in the conditions of conditional rewrites *)
(* that are not determined by the LHS (find_witnesses and satisfy_prover).   *)
(* ------------------------------------------------------------------------- *)

let simp_test conv thl tm =
  let th = conv thl tm in
  assert (lhs(concl th) = tm && subset (hyp th) (itlist (union o hyp) thl []));
  rhs(concl th);;

let _ =
  let rule = ASSUME `!s:B x:A. P s x ==> f x = x`
  and rrule = ASSUME `!s:B x:A. P s x ==> (f:A->A) x = g s x`
  and fact = ASSUME `(P:B->A->bool) c q` and tm = `(f:A->A) q` in
  (* A variable only in the condition, or also in the RHS *)
  assert (simp_test SIMP_CONV [rule; fact] tm = `q:A`);
  assert (simp_test PURE_SIMP_CONV [rule; fact] tm = `q:A`);
  assert (simp_test ONCE_SIMP_CONV [rule; fact] tm = `q:A`);
  assert (simp_test SIMP_CONV [rrule; fact] tm = `(g:B->A->A) c q`);
  (* No suitable fact, including one at a different type: no change *)
  assert (simp_test SIMP_CONV [rule] tm = tm);
  assert (simp_test SIMP_CONV [rule; ASSUME `(P:B->A->bool) c z`] tm = tm);
  assert (simp_test SIMP_CONV [rule; ASSUME `(P:B->bool->bool) c T`] tm = tm);
  (* Plain rewriting is unaffected *)
  assert (rhs(concl(REWRITE_CONV [rule; fact] tm)) = tm);;

let _ =
  let rule = ASSUME `!s:B x:A. P s x /\ Q s x ==> f x = x`
  and tm = `(f:A->A) q` in
  (* Backtrack over facts until all the conjuncts agree on the witness *)
  assert (simp_test SIMP_CONV
           [rule; ASSUME `(P:B->A->bool) c q`; ASSUME `(P:B->A->bool) d q`;
            ASSUME `(Q:B->A->bool) d q`] tm = `q:A`);
  assert (simp_test SIMP_CONV
           [rule; ASSUME `(P:B->A->bool) c q`; ASSUME `(Q:B->A->bool) d q`]
           tm = tm);
  (* Separate existential and RHS variables solved together *)
  let rule' = ASSUME `!s:B t:C x:A. P s x /\ R t x ==> (f:A->A) x = g s x` in
  assert (simp_test SIMP_CONV
           [rule'; ASSUME `(P:B->A->bool) c q`; ASSUME `(R:C->A->bool) d q`]
           tm = `(g:B->A->A) c q`);;

let _ =
  let rule = ASSUME `!s:B x:A. P s x ==> f x = x` in
  (* Facts from the context, e.g. an antecedent or the assumptions *)
  assert (simp_test SIMP_CONV [rule]
           `(P:B->A->bool) c q ==> (f:A->A) q = q` = `T`);
  ignore(prove(`(!s:B x:A. P s x ==> f x = x) /\ P c q ==> f q = q`,
               STRIP_TAC THEN ASM_SIMP_TAC[]));;

let _ =
  (* An instance with the LHS inside the RHS is not used, avoiding a loop *)
  let rule = ASSUME `!s:A x:A. P s x ==> (f:A->A) x = g s x` in
  assert (simp_test SIMP_CONV [rule; ASSUME `(P:A->A->bool) (f q) q`]
           `(f:A->A) q` = `(f:A->A) q`);
  (* Instantiated permutative rewrites must decrease in the term ordering *)
  let rule = ASSUME `!x:A y:A. R x y ==> (f:A->A) x = f y`
  and facts = [ASSUME `(R:A->A->bool) a b`; ASSUME `(R:A->A->bool) b a`] in
  let check tm = let tm' = simp_test SIMP_CONV (rule::facts) tm in
                 assert (tm' = tm || term_order tm tm') in
  check `(f:A->A) a`; check `(f:A->A) b`;;

(* ------------------------------------------------------------------------- *)
(* Test MESON on unapplied and partially applied equalities when there is a  *)
(* variable in head position (ASM_FOL_TAC used to fail on these).            *)
(* ------------------------------------------------------------------------- *)

let _ = MESON[] `ALL2 (=) (l:num list) m /\ (!f:num->bool. f 1) ==> ALL2 (=) l m`;;

let _ = MESON[] `(!g:num->num->bool. P g ==> Q (g 1)) /\ P (=) ==> Q ((=) 1)`;;

(* ------------------------------------------------------------------------- *)
(* Test that the variables made by MESON avoid variables of the goal named   *)
(* like them, free or bound, and that its equality axioms work when the      *)
(* goal has variables named like theirs (x, y, x0, y0, ...).                 *)
(* ------------------------------------------------------------------------- *)

let _ =
  let v1 = mk_var("_v1",`:num`) and v2 = mk_var("_v2",`:num`) in
  let tm1 = subst [v1,`a:num`; v2,`b:num`]
             `(!x. P x a ==> Q x b) /\ P b a ==> Q b b`
  and tm2 = mk_imp(mk_forall(v1,mk_imp(mk_comb(`P:num->bool`,v1),
                                       mk_comb(`Q:num->bool`,v1))),
                   `P (a:num) ==> Q a`) in
  assert (concl(MESON[] tm1) = tm1 && concl(MESON[] tm2) = tm2);
  ignore(MESON[] `x0 = y0 /\ x = y /\ P (f (x0:num) (x:bool)) ==> P (f y0 y)`);
  ignore(MESON[] `(!x y. R x (y:num)) ==> R (x0:num) (y0:num)`);;

(* ------------------------------------------------------------------------- *)
(* Test that the variables abstracted over by NUM_SIMPLIFY_CONV avoid the    *)
(* variables of the term named like them, free or bound, so that the term   *)
(* is unchanged on the left of the result.                                   *)
(* ------------------------------------------------------------------------- *)

let _ =
  let v1 = mk_var("_v1",`:num`) and v2 = mk_var("_v2",`:num`) in
  let tm = mk_conj
    (subst [v1,`a:num`; v2,`b:num`] `PRE a + (b - a) + a DIV 3 = b`,
     mk_forall(v1,mk_eq(v1,mk_binop `(+):num->num->num` v1 `0`))) in
  assert (lhs(concl(NUM_SIMPLIFY_CONV tm)) = tm);;

(* ------------------------------------------------------------------------- *)
(* Test REAL_ARITH's elimination of abs, max and min on a term with a        *)
(* variable named like the one it abstracts over.                            *)
(* ------------------------------------------------------------------------- *)

let _ =
  let tm = subst [mk_var("_v1",`:real`),`z:real`]
                 `abs(z - x) >= &0 /\ max z x >= z /\ min z x <= x` in
  assert (concl(REAL_ARITH tm) = tm);;

(* ------------------------------------------------------------------------- *)
(* Test that the linear arithmetic procedures split into cases only where a  *)
(* refutation uses the assumption of a case (each of these disequations, and *)
(* each of these atoms with abs and max, used to double the time or more),   *)
(* and that abs, max and min are still eliminated where that is needed:      *)
(* nested, in several atoms, under a quantifier and over the integers.       *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ok rule tm = concl(rule tm) = tm in
  let cases ty mk =
    let vars s = map (fun i -> mk_var(s^string_of_int i,ty)) (1--30) in
    list_mk_conj(map2 mk (vars "a") (vars "b")) in
  assert (ok ARITH_RULE
   (mk_imp(cases `:num` (fun a b -> mk_neg(mk_eq(a,b))),
           `x < y /\ y < z ==> x + 1 < z`)));
  assert (ok INT_ARITH
   (mk_imp(cases `:int` (fun a b -> mk_neg(mk_eq(a,b))),
           `x:int < y /\ y < z ==> x + &1 < z`)));
  assert (ok REAL_ARITH
   (mk_imp(cases `:real` (fun a b ->
             subst [a,`a:real`; b,`b:real`] `abs(a - b) >= max a b`),
           `x:real < y /\ y < z ==> x < z`)));
  assert (ok REAL_ARITH
   `abs(x - y) < e /\ abs(y - z) < e ==> abs(x - z) < &2 * e`);
  assert (ok REAL_ARITH
   `abs(max x y - max z w) <= max (abs(x - z)) (abs(y - w))`);
  assert (ok REAL_ARITH
   `&0 <= abs x /\ (abs x = &0 <=> x = &0) /\ min x y <= max x y`);
  assert (ok REAL_ARITH `(?x. y < x /\ x < &0) ==> y < &0`);
  assert (ok INT_ARITH
   `abs(x - y) <= &1 /\ abs(y - z) <= &1 ==> abs(x - z:int) <= &2`);
  assert (not(can REAL_ARITH `abs x < &1 ==> x < &0`));;

(* ------------------------------------------------------------------------- *)
(* Test the linear arithmetic procedures on goals where an existential       *)
(* quantifier under a universal one is Skolemized after the atoms have been  *)
(* normalized, and the refutation of a case uses those atoms: the Skolem     *)
(* term has another place in the order of a polynomial than the variable     *)
(* had. (The last goal failed before the refutations were made into one      *)
(* linear combination as well.)                                              *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ok rule tm = concl(rule tm) = tm in
  assert (ok REAL_ARITH
   `(!i:real. ?d. i = d + &1 /\ i <= &0 /\ &0 <= d \/ x < y)
    ==> x:real < y`);
  assert (ok INT_ARITH
   `(!i:int. ?d. i = d + &1 /\ i <= &0 /\ &0 <= d \/ x < y)
    ==> x:int < y`);
  assert (ok ARITH_RULE
   `(!i. 1 <= i ==> &0 < (f:num->real) (i - 1))
    ==> 1 <= i ==> ~(i = j) ==> 1 <= i /\ ~(i = j)`);
  assert (ok ARITH_RULE
   `z + z < x - 1 ==> (!j. ?i. ~ ~(y >= z - j))
    ==> z + z < x - 1 \/ z + 2 >= z - 2`);;

(* ------------------------------------------------------------------------- *)
(* Test ARITH_RULE and INTEGER_RULE on goals with variables named like the   *)
(* ones they make, and existential variables named like free variables.      *)
(* ------------------------------------------------------------------------- *)

let _ =
  let tm1 = subst [mk_var("_v1",`:num`),`a:num`] `PRE a <= a /\ a - b <= a`
  and tm2 = subst [mk_var("_v1",`:int`),`a:int`]
                  `!x:int. a divides x ==> a divides (x * y)` in
  assert (concl(ARITH_RULE tm1) = tm1 && concl(INTEGER_RULE tm2) = tm2);;

(* ------------------------------------------------------------------------- *)
(* Test the ring procedures: equations alone (rational coefficients, a free  *)
(* variable of another type and a quantifier inside), a field, disequations  *)
(* that are needed and one that is not, the semiring of natural numbers,     *)
(* and cofactors that must come out as integers.                             *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ok rule tm = concl(rule tm) = tm in
  assert (ok REAL_RING
   `!x y z:real. x / &2 + y = &3 /\ x - y / &3 = z ==> &7 * x = &6 * z + &6`);
  assert (ok REAL_RING
   `&3 * x + &5 * y = &1 /\ &7 * x - &2 * y = &4 ==> &41 * x = &22`);
  assert (ok REAL_RING
   `(f:A->real) a * x = y /\ f a = &2 ==> !z. z * y = &2 * x * z`);
  assert (ok REAL_FIELD
   `~(x = y) ==> (x pow 2 - y pow 2) / (x - y) = x + y`);
  assert (ok INT_RING `!x y z:int. x * y = x * z /\ ~(x = &0) ==> y = z`);
  assert (ok INT_RING
   `!x y:int. x pow 2 = y /\ x * y = &8 ==> x pow 6 = &64 /\ y pow 3 = &64`);
  assert (ok INT_RING
   `!x y:int. x + y = &1 /\ x - y = &1 /\ ~(x = &2) ==> y pow 2 = x - &1`);
  assert (ok NUM_RING `!x y:num. ~(x * y = 1 + x /\ y = 1)`);
  assert (ok NUM_RING `!m n:num. m * n = 0 /\ ~(m = 0) ==> n EXP 3 = 0`);
  assert (ok NUMBER_RULE `(p == 2) (mod p) <=> p divides 2 EXP 1`);
  assert (ok INTEGER_RULE
   `!a b n:int. coprime(a,n) /\ (a * b == a) (mod n) ==> (b == &1) (mod n)`);;

(* ------------------------------------------------------------------------- *)
(* Test the conversions for rational constants: on integer constants, where  *)
(* the conversions for those do the work, on other constants, and on terms   *)
(* that are not constants, where they must still fail.                       *)
(* ------------------------------------------------------------------------- *)

let _ =
  let check conv tm res = assert (rand(concl(conv tm)) = res) in
  check REAL_RAT_ADD_CONV `-- &7 + &3` `-- &4`;
  check REAL_RAT_ADD_CONV `&1 / &2 + &1 / &2` `&1`;
  check REAL_RAT_ADD_CONV `&3 + -- &1 / &2` `&5 / &2`;
  check REAL_RAT_SUB_CONV `&2 - &5` `-- &3`;
  check REAL_RAT_SUB_CONV `#1.5 - &1` `&1 / &2`;
  check REAL_RAT_MUL_CONV `-- &6 * &7` `-- &42`;
  check REAL_RAT_MUL_CONV `&0 * -- &7` `&0`;
  check REAL_RAT_MUL_CONV `&2 / &3 * &3` `&2`;
  check REAL_RAT_LE_CONV `-- &2 <= -- &3` `F`;
  check REAL_RAT_LT_CONV `-- &0 < &1 / &2` `T`;
  check REAL_RAT_EQ_CONV `&4 / &2 = &2` `T`;
  check REAL_RAT_EQ_CONV `&3 = -- &3` `F`;
  check REAL_RAT_GE_CONV `&3 >= &3` `T`;
  check REAL_RAT_GT_CONV `&2 > &5 / &2` `F`;
  check REAL_RAT_REDUCE_CONV `&2 * (&3 + &4) - &1 / &2 <= &27 / &2` `T`;
  assert (not(can REAL_RAT_MUL_CONV `&0 * &n`));
  assert (not(can REAL_RAT_LE_CONV `-- &m <= &n`));;

(* ------------------------------------------------------------------------- *)
(* Test that a failure message of the arithmetic rules shows the term when   *)
(* it is small, and not when it is big.                                      *)
(* ------------------------------------------------------------------------- *)

let _ =
  let starts s rule tm =
    try ignore(rule tm); false
    with Failure m ->
      String.length m >= String.length s &&
      String.sub m 0 (String.length s) = s in
  let big =
    list_mk_conj(map (fun i -> mk_eq(mk_var("x"^string_of_int i,`:num`),`0`))
                     (1--40)) in
  assert (string_of_small_term `x + 1` = "`x + 1`");
  assert (string_of_small_term big = "`...`");
  assert (starts "ARITH_RULE `1 = 0`: " ARITH_RULE `1 = 0`);
  assert (starts "ARITH_RULE `...`: " ARITH_RULE (mk_imp(big,`1 = 0`)));
  assert (starts "INT_ARITH `x < y`: " INT_ARITH `x:int < y`);
  assert (starts "REAL_ARITH `x < y`: " REAL_ARITH `x:real < y`);
  assert (starts "TAUT `p ==> q`: " TAUT `p ==> q`);;

(* ------------------------------------------------------------------------- *)
(* Test that X_CHOOSE_TAC rejects a variable that is free in the hypotheses  *)
(* of an assumption, whose use would make the justification fail.           *)
(* ------------------------------------------------------------------------- *)

let _ =
  let th = ADD_ASSUM `x = 0` TRUTH in
  let gl = (["",th],`T`) and xth = ASSUME `?x. x = 1` in
  (try ignore(X_CHOOSE_TAC `x:num` xth gl); assert false
   with Failure _ -> () | Assert_failure _ as e -> raise e);
  ignore(TAC_PROOF(gl,X_CHOOSE_TAC `y:num` xth THEN ACCEPT_TAC th));;

(* ------------------------------------------------------------------------- *)
(* Test that the simplifier keeps simplifying where a congruence rule may    *)
(* apply: the range of a sum after its body, and a term that becomes an     *)
(* implication.                                                              *)
(* ------------------------------------------------------------------------- *)

let _ =
  let simp thl tm = rhs(concl(SIMP_CONV thl tm)) in
  assert (simp [ADD_CLAUSES] `nsum(0..n+0) (\i. i + 0)` = `nsum(0..n) (\i. i)`);
  assert (simp [ADD_CLAUSES] `nsum(0..n+0) (\i. if i <= n then 1 else 0)` =
          `nsum(0..n) (\i. 1)`);
  assert (simp [] `(if T then (==>) else (\/)) p (p /\ r)` = `p ==> r`);;

(* ------------------------------------------------------------------------- *)
(* Test that the simplifier keeps facts about free variables off bound       *)
(* variables of the same names, also under many such binders (each used to   *)
(* double the time) and under a congruence rule with a bound variable.       *)
(* ------------------------------------------------------------------------- *)

let _ =
  let vs = map (fun i -> mk_var("x"^string_of_int i,`:num`)) (1--30) in
  let fty = itlist (fun _ ty -> mk_fun_ty `:num` ty) vs `:num` in
  let f = mk_var("f",fty) and g = mk_var("g",fty) in
  let facts = map (fun v -> ASSUME(mk_eq(v,`0`))) vs in
  let eqn l r = list_mk_forall(vs,mk_eq(l,r)) in
  let tm = eqn (mk_comb(mk_comb(`(+):num->num->num`,list_mk_comb(f,vs)),`0`))
               (list_mk_comb(g,vs)) in
  let th = SIMP_CONV (ADD_CLAUSES::facts) tm in
  assert (rhs(concl th) = eqn (list_mk_comb(f,vs)) (list_mk_comb(g,vs)));
  let th' = SIMP_CONV [ADD_CLAUSES; ASSUME `i = 5`] `nsum(0..n) (\i. i + 0)` in
  assert (aconv (rhs(concl th')) `nsum(0..n) (\i. i)`);;

(* ------------------------------------------------------------------------- *)
(* Test that rewriting keeps facts about free variables off bound variables  *)
(* of the same names under many such binders (each used to double the time), *)
(* with each kind of depth conversion, and that a fact that does apply under *)
(* a binder of a variable free in it has the bound variable renamed.         *)
(* ------------------------------------------------------------------------- *)

let _ =
  let vs = map (fun i -> mk_var("x"^string_of_int i,`:num`)) (1--30) in
  let ps = map (fun v -> mk_comb(`P:num->bool`,v)) vs in
  let tm = list_mk_forall(vs,mk_conj(list_mk_conj ps,`Q(0 + 0):bool`)) in
  let ths = ADD_CLAUSES::map ASSUME ps in
  let res = list_mk_forall(vs,mk_conj(list_mk_conj ps,`Q 0:bool`)) in
  List.iter (fun conv ->
    assert (rhs(concl(GEN_REWRITE_CONV conv ths tm)) = res))
   [ONCE_DEPTH_CONV; DEPTH_CONV; REDEPTH_CONV; TOP_DEPTH_CONV; TOP_SWEEP_CONV];
  let th = REWRITE_CONV [ASSUME `(f:num->num) a = g(x:num)`; ASSUME `P(x:num):bool`]
                        `!x:num. P x /\ R (f(a:num):num) x` in
  assert (rhs(concl th) = `!x':num. P x' /\ R ((g:num->num) x) x'`);;

(* ------------------------------------------------------------------------- *)
(* Test ASM_ARITH_TAC and ASM_REAL_ARITH_TAC with many irrelevant            *)
(* assumptions, and with assumptions that only the fallback to all of them   *)
(* can use.                                                                  *)
(* ------------------------------------------------------------------------- *)

let _ =
  let asm tms = map (fun t -> "",ASSUME t) tms in
  let ys = map (fun i -> mk_eq(mk_var("y"^string_of_int i,`:num`),
                               mk_small_numeral i)) (1--40) in
  ignore(TAC_PROOF((asm(`x < 2`::ys),`x + 1 <= 2`),ASM_ARITH_TAC));
  ignore(TAC_PROOF((asm[`x < 2 /\ P(x:num)`],`x < 3`),ASM_ARITH_TAC));
  ignore(TAC_PROOF((asm[`F`; `y = 1`],`x < 3`),ASM_ARITH_TAC));
  ignore(TAC_PROOF((asm[`&0 < x`; `y = &1`],`&0 <= x / &2`),ASM_REAL_ARITH_TAC));
  ignore(TAC_PROOF((asm[`&0 < x`; `y = &1`],`&0 <= x + y`),ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* Test genvar_index and genvars: the variables avoid every variable named   *)
(* like them in the terms, free or bound, whatever its type, never have the  *)
(* names of genvar, and the results depend only on the arguments, whatever  *)
(* was called before.                                                        *)
(* ------------------------------------------------------------------------- *)

let _ =
  let v s ty = mk_var(s,ty) in
  let tm1 = mk_abs(v "_v3" `:num`,mk_eq(v "_v1" `:num`,v "x" `:num`))
  and tm2 = mk_eq(v "_v10" `:bool`,v "_v007" `:bool`)
  and tm3 = mk_eq(v "_v12'" `:bool`,mk_eq(v "_v" `:bool`,v "_20" `:bool`)) in
  let tys = [`:num`; `:bool`; `:num`] in
  let call1() = genvar_index [tm1;tm2;tm3],genvars [tm1;tm2;tm3] tys
  and call2() = genvar_index [tm1],genvars [tm3] tys in
  let r1 = (11,[v "_v11" `:num`; v "_v12" `:bool`; v "_v13" `:num`])
  and r2 = (4,[v "_v1" `:num`; v "_v2" `:bool`; v "_v3" `:num`]) in
  assert (genvar_index [] = 1 && genvars [tm1] [] = []);
  assert (genvar_index [`0`; v "_v0" `:num`] = 1 &&
          genvars [`0`] [`:num`] = [v "_v1" `:num`]);
  assert (call1() = r1);
  assert (call2() = r2);
  ignore(map genvar tys);
  assert (call2() = r2 && call1() = r1 && call2() = r2);
  let g1 = genvar `:num` in
  let gvs = genvars [g1] [`:num`; `:num`] in
  let g2 = genvar `:num` in
  assert (gvs = [v "_v1" `:num`; v "_v2" `:num`] &&
          not(mem g1 gvs) && not(mem g2 gvs));
  let asl = ["",ASSUME(mk_eq(v "_v5" `:num`,v "_v2" `:num`));
             "",ADD_ASSUM (mk_eq(v "_v7" `:bool`,`T`)) (ASSUME `x = 1`)] in
  assert (genvar_index_goal ([],tm3) = 1 &&
          genvar_index_goal (asl,tm1) = 8 &&
          genvar_index_goal (tl asl,tm2) = 11);;

(* ------------------------------------------------------------------------- *)
(* Test that ABS_CONV and the simplifier rename a bound variable that is     *)
(* free in a fact of the context apart from the context, even when the       *)
(* context has a variable named like the first choice.                       *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ths = [ASSUME `x = 1`; ASSUME `_v1 = 2`; ADD_CLAUSES] in
  assert (rhs(concl(REWRITE_CONV ths `\x. x + 0`)) = `\x:num. x`);
  assert (rhs(concl(SIMP_CONV ths `\x. x + 0`)) = `\x:num. x`);;

(* ------------------------------------------------------------------------- *)
(* Test that new_definition keeps the user's variables in the underlying     *)
(* definition.                                                               *)
(* ------------------------------------------------------------------------- *)

let _ =
  let _ = new_definition `genvar_test_def (f:num->num) (x,y) = f x + y` in
  assert (concl(hd(definitions())) =
          `genvar_test_def = \(f:num->num) (p:num#num). f (FST p) + SND p`);;

(* ------------------------------------------------------------------------- *)
(* Test that GEN_BETA_CONV gives the term itself as the left-hand side.      *)
(* ------------------------------------------------------------------------- *)

let _ =
  let tm = `(\(x,y). x + y) (1,2)` in
  assert (lhs(concl(GEN_BETA_CONV tm)) = tm);;

(* ------------------------------------------------------------------------- *)
(* Test that the parser names its bound variables repeatably and that        *)
(* alpha-equivalent set comprehensions are identical.                        *)
(* ------------------------------------------------------------------------- *)

let _ =
  assert (rand `P {x | x < 2}:bool` = `{x | x < 2}`);
  assert (parse_term "{x | ?y. y IN {z | z < x}}" =
          parse_term "{x | ?y. y IN {z | z < x}}");;

(* ------------------------------------------------------------------------- *)
(* Test that higher-order matching instantiates a function variable to the   *)
(* operator of the term when its arguments are those of the term only up to  *)
(* alpha-conversion (it used to give an eta-expansion of the operator): by   *)
(* term_match itself, and in MATCH_MP_TAC, where PART_MATCH renames the      *)
(* bound variable of the outer of two nested set comprehensions.             *)
(* ------------------------------------------------------------------------- *)

let _ =
  let _,ins,_ = term_match [] `(f:(num->num)->bool) (\x. x)`
                              `(g:(num->num)->bool) (\y. y)` in
  assert (ins = [`g:(num->num)->bool`,`f:(num->num)->bool`]);
  let th = prove
   (`!(f:A->num->num) (v:num->num) s t.
        (Q:(A->num->num)->bool) f /\
        {x | x IN t /\ !j. j IN s ==> f x (v j) = v j} = {}
        ==> {x | x IN t /\ !j. j IN s ==> f x (v j) = v j} = {}`,
    SIMP_TAC[]) in
  let _,gls,_ = MATCH_MP_TAC
   (ISPECL [`f:A->num->num`; `(+) (CARD {i:num | i < n})`] th)
   ([],`{x | x IN t /\
            !j. j IN {i:num | i < n}
                ==> (f:A->num->num) x (CARD {i:num | i < n} + j) =
                    CARD {i:num | i < n} + j} = {}`) in
  assert (lhand(snd(hd gls)) = `(Q:(A->num->num)->bool) f`);;

(* ------------------------------------------------------------------------- *)
(* Test that FIND_ASSUM and IMP_TRANS take terms that agree only up to       *)
(* alpha-conversion as the same, as UNDISCH_TAC and MP do.                   *)
(* ------------------------------------------------------------------------- *)

let _ =
  ignore(prove
   (`(!x:num. P x) ==> (!z:num. P z)`,
    DISCH_TAC THEN FIND_ASSUM MATCH_ACCEPT_TAC `!y:num. P y`));
  assert (concl(IMP_TRANS (ASSUME `p ==> !x:num. q x`)
                          (ASSUME `(!y:num. q y) ==> r`)) = `p ==> r`);;

(* ------------------------------------------------------------------------- *)
(* Test alpha_share and ALPHA_SHARE_CONV: alpha-equivalent abstractions are  *)
(* made identical, nested ones and ones under different binders too, across  *)
(* the terms of a list, and a term with nothing to replace is returned as    *)
(* the same object.                                                          *)
(* ------------------------------------------------------------------------- *)

let _ =
  let tm = `f (\x. x + 1) (\u v. u + v) + g (\y. y + 1) (\w z. w + z):num` in
  let tm' = hd(alpha_share [tm]) in
  assert (tm' =
          `f (\x. x + 1) (\u v. u + v) + g (\x. x + 1) (\u v. u + v):num`);
  assert (concl(ALPHA_SHARE_CONV tm) = mk_eq(tm,tm'));
  assert (hd(alpha_share [tm']) == tm');
  assert (hd(alpha_share
           [`!a. {x | x < a} = {y | y < a} /\ (?a. {z | z < a} = s)`]) =
          `!a. {x | x < a} = {x | x < a} /\ (?a. {x | x < a} = s)`);
  assert (alpha_share [`\x:num. x`; `(\y:num. y) = (\z. z)`] =
          [`\x:num. x`; `(\x:num. x) = (\x. x)`]);;

let _ =
  let t = funpow 15 (fun p -> mk_conj(p,p)) `(P:(num->num)->bool) (\y. y)` in
  let t' = last(alpha_share [`(P:(num->num)->bool) (\x. x)`; t]) in
  let l,r = dest_conj t' in
  assert (l == r && t' != t && aconv t' t);
  assert (last(alpha_share [`\x u:num. (x:num)`; `\y v:num. (y:num)`;
                            `\w:num. (y:num)`]) = `\v:num. (y:num)`);;

(* Most nodes in these chains have the same shallow hash. Visit a second  *)
(* chain to exercise misses in a populated memo, with and without binders. *)
let _ =
  let check step x y =
    let chain = funpow 8000 step in
    let a = chain x and b = chain y in
    match alpha_share [a;b;a] with
      [u;v;w] -> assert (u == a && v == b && w == u)
    | _ -> assert false in
  let f = `f:num->num` and p = `p:bool` in
  check (fun t -> mk_comb(f,t)) `x:num` `y:num`;
  check (fun t -> mk_conj(p,t)) `(P:(num->num)->bool) (\x. x)`
                               `(P:(num->num)->bool) (\x. x + 1)`;;

(* ------------------------------------------------------------------------- *)
(* Test that the arithmetic and ring procedures and the normalizers take     *)
(* terms that are alpha-equivalent as the same atom: in one inequality and   *)
(* in two, under a quantifier, after a beta-reduction, with abs, with div    *)
(* and mod, as a variable of a polynomial, as the argument of an inverse,    *)
(* and in the ideal procedures.                                              *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ok rule tm = concl(rule tm) = tm in
  assert (ok REAL_ARITH `sum (1..n) (\i. &i) + a = a + sum (1..n) (\j. &j)`);
  assert (ok REAL_ARITH
   `sum (1..n) (\i. f i) <= b ==> sum (1..n) (\j. f j) <= b + &1`);
  assert (ok REAL_ARITH
   `!a. abs(sum (1..n) (\i. f i) - a) <= abs(a - sum (1..n) (\j. f j))`);
  assert (ok REAL_ARITH
   `(\x. sum (1..n) (\i. f i x)) a <= sum (1..n) (\j. f j a)`);
  assert (ok INT_ARITH
   `(f:(num->int)->int) (\i. &i) + a = a + f (\j. &j)`);
  assert (ok ARITH_RULE
   `CARD {x | x < 2} < 42 ==> CARD {y | y < 2} <= 66`);
  assert (rand(concl(REAL_POLY_CONV
            `sum (1..n) (\i. f i) * sum (1..n) (\j. f j)`)) =
          `sum (1..n) (\i. f i) pow 2`);
  assert (rand(concl(NUM_NORMALIZE_CONV
            `CARD {x | x < n} + CARD {y | y < n}`)) =
          `2 * CARD {x | x < n}`);
  assert (ok REAL_RING
   `sum (1..n) (\i. f i) = x ==> sum (1..n) (\j. f j) pow 2 = x pow 2`);
  assert (ok INT_RING
   `(f:(num->int)->int) (\i. &i) = x ==> f (\j. &j) pow 2 = x pow 2`);
  assert (ok NUM_RING
   `CARD {x | x < n} = a ==> CARD {y | y < n} * a = a EXP 2`);
  assert (ok REAL_FIELD
   `~(sum (1..n) (\i. f i) = &0)
    ==> sum (1..n) (\j. f j) / sum (1..n) (\k. f k) = &1`);
  assert (real_ideal_cofactors [`sum (1..n) (\i. f i) - x`]
                               `sum (1..n) (\j. f j) - x` = [`&1`]);
  assert (ok INTEGER_RULE
   `(f:(num->int)->int) (\i. &i) divides a ==> f (\j. &j) divides a * b`);
  assert (ok NUMBER_RULE
   `CARD {x | x < n} divides a ==> CARD {y | y < n} divides a * b`);;

let _ =
  let a = `(f:(num->num)->real) (\x. x)`
  and b = `(f:(num->num)->real) (\y. y)` in
  let check conv tm expected =
    assert_conv conv tm expected;
    assert_conv REAL_POLY_CONV tm expected in
  check REAL_POLY_ADD_CONV (mk_binop `(+):real->real->real` a b)
        `&2 * (f:(num->num)->real) (\x. x)`;
  let add = mk_binop `(+):real->real->real`
  and mul = mk_binop `( * ):real->real->real` in
  check REAL_POLY_ADD_CONV (add (mul `&2:real` a) b) (mul `&3:real` a);
  check REAL_POLY_ADD_CONV (add a (mul `&3:real` b)) (mul `&4:real` a);
  check REAL_POLY_ADD_CONV (add (mul `&2:real` a) (mul `&3:real` b))
        (mul `&5:real` a);
  check REAL_POLY_MUL_CONV (mk_binop `( * ):real->real->real` a b)
        `(f:(num->num)->real) (\x. x) pow 2`;
  check REAL_POLY_SUB_CONV (mk_binop `(-):real->real->real` a b) `&0:real`;
  let norm = rhs o concl o REAL_POLY_CONV in
  let l = `sum (1..n) (\i. f i) + sum (1..n) (\j. g j)`
  and r = `sum (1..n) (\k. f k) + sum (1..n) (\j. g j)` in
  assert (aconv (norm l) (norm r));
  let t = mk_binop `(-):real->real->real` (norm l) (norm r) in
  check REAL_POLY_SUB_CONV t `&0:real`;
  let _,_,sub,_,_,poly =
    SEMIRING_NORMALIZERS_CONV REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES
     (is_ratconst,REAL_RAT_ADD_CONV,REAL_RAT_MUL_CONV,REAL_RAT_POW_CONV) (<) in
  let norm = rhs o concl o poly in
  assert (aconv (norm l) (norm r));
  assert_conv sub (mk_binop `(-):real->real->real` (norm l) (norm r)) `&0:real`;
  assert_conv sub
   `f (\x:num. _b + x) - f (\y:num. _b + y):real` `&0:real`;
  assert (norm `f (\x:num. _b + x) - f (\y:num. y + y):real` <> `&0:real`);;

(* ------------------------------------------------------------------------- *)
(* Test that AC proves an equation whose sides agree up to alpha-conversion  *)
(* where the order of terms would put the alpha-equivalent parts in          *)
(* different places, that CONJ_ACI_RULE and DISJ_ACI_RULE do so when the     *)
(* sides have the same conjuncts or disjuncts up to alpha-conversion, and    *)
(* that NUM_CANCEL_CONV cancels summands that are alpha-equivalent.          *)
(* ------------------------------------------------------------------------- *)

let _ =
  let ok rule tm = concl(rule tm) = tm in
  assert (ok (AC REAL_ADD_AC)
   `sum (1..n) (\i. f i) + sum (1..n) (\j. g j) + c =
    c + sum (1..n) (\j. g j) + sum (1..n) (\k. f k)`);
  assert (ok (AC CONJ_ACI)
   `(!i:num. P i) /\ (!j:num. Q j) /\ c <=>
    c /\ (!j:num. Q j) /\ (!k:num. P k)`);
  (* Rewriting with a hypothesis can rename a binder even on the first try. *)
  let eq = `c:num = x` in
  let tm = `((\x:num. c + x),(\u:num. u)) = ((\y:num. x + y),(\v:num. v))` in
  assert (dest_thm(AC (ASSUME eq) tm) = ([eq],tm));
  assert (ok CONJ_ACI_RULE `(!x:num. P x) /\ q <=> q /\ (!y:num. P y)`);
  assert (ok DISJ_ACI_RULE `(!x:num. P x) \/ q <=> q \/ (!y:num. P y)`);
  let tm = `CARD {x | x < n} + a = b + CARD {y | y < n}` in
  assert (concl(NUM_CANCEL_CONV tm) = mk_eq(tm,`a:num = b`));;

(* ------------------------------------------------------------------------- *)
(* Test that the simplifier renames a bound variable apart from the contexts *)
(* of the congruence rules in force as well as from the body: binders named  *)
(* like a free variable of a fact, each over an antecedent about its         *)
(* variable, and a rewrite whose condition has such a binder and is proved   *)
(* inside itself (the clash of the renamed variables made this call loop).   *)
(* ------------------------------------------------------------------------- *)

let _ =
  let fact = ASSUME `(y:A) IN W` in
  let nest tm =
    funpow 6 (fun t -> mk_forall(`y:A`,mk_imp(`(y:A) IN W`,t))) tm in
  let th = SIMP_CONV [fact] (nest `(P:A->bool) y /\ T`) in
  assert (rhs(concl th) = nest `(P:A->bool) y`);
  let rule = ASSUME
   `!x:A. x IN W /\ (!y. y IN W ==> (Bp:A->A->B) x y = z) ==> x = e` in
  let th' = SIMP_CONV [fact; rule]
                      `if (y:A) IN W then (c:B) else (h:A->B) ARB` in
  assert (rhs(concl th') = `c:B`);;

(* ------------------------------------------------------------------------- *)
(* Test that the simplifier gives up a pass with a renamed bound variable at *)
(* the first step that uses a fact about a free variable of that name (as a  *)
(* goal has after ABS_TAC or GEN_TAC under one of the parser's hidden        *)
(* binders) and makes it again apart from that fact: with facts about _v1    *)
(* and _v2, and with a fact about _v1 in the example of the test before,     *)
(* where the pass with _v1 did not end.                                      *)
(* ------------------------------------------------------------------------- *)

let _ =
  let fact = ASSUME `(y:A) IN W` in
  let th = SIMP_CONV [fact; ASSUME `(_v1:A) IN W`; ASSUME `(_v2:A) IN W`]
                     `!y:A. y IN W ==> P y /\ T` in
  assert (rhs(concl th) = `!y:A. y IN W ==> P y`);
  let rule = ASSUME
   `!x:A. x IN W /\ (!y. y IN W ==> (Bp:A->A->B) x y = z) ==> x = e` in
  let th' = SIMP_CONV [fact; ASSUME `(_v1:A) IN W`; rule]
                      `if (y:A) IN W then (c:B) else (h:A->B) ARB` in
  assert (rhs(concl th') = `c:B`);;

let _ =
  let facts = map ASSUME
    [`(y:A) IN W`; `(_v1:A) IN W`; `(_v2:A) IN W`; `(_v3:A) IN W`;
     `q /\ (_v9:A) IN W`] in
  let t = `!y:A. y IN W /\ q` and u = `!y:A. y IN W` in
  assert (rhs(concl(SIMP_CONV facts t)) = u);
  ignore(TAC_PROOF((map (fun th -> "",th) facts,mk_iff(t,u)),ASM_SIMP_TAC []));;

(* ------------------------------------------------------------------------- *)
(* Test pa_j preprocessor.                                                   *)
(* ------------------------------------------------------------------------- *)

unset_jrh_lexer;;

(* Pfunction_cases must be supported *)
let test_fn = function
  | Unix.ADDR_UNIX _ -> ()
  | Unix.ADDR_INET _ -> ();;

set_jrh_lexer;;

(* ------------------------------------------------------------------------- *)
(* Test check_axioms.                                                        *)
(* ------------------------------------------------------------------------- *)

new_axiom `k = 1`;;
try
  check_axioms (); (* check_axioms must raise Failure *)
  assert false;
with Failure _ -> () | Assert_failure _ as e -> raise e;;
