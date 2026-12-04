(* ========================================================================= *)
(* Tests and examples for the SAT and SMT rules of "sat.ml" and "smt.ml".    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* SAT_RULE proves exactly the term given, with no hypotheses, or fails.     *)
(* ------------------------------------------------------------------------- *)

let sat_test tm =
  let th = SAT_RULE tm in
  if concl th = tm && hyp th = [] then th
  else failwith "sat_test: wrong theorem";;

sat_test `(p ==> q) <=> (~q ==> ~p)`;;
sat_test `(x < 2 ==> P x) \/ ~P x \/ x < 2`;;
sat_test `(if p then q else r) <=> (p /\ q) \/ (~p /\ r)`;;
sat_test `~(~(a <=> b) <=> F) <=> ~(~(b <=> a) <=> F)`;;
sat_test `T /\ (p \/ ~p) /\ ~F`;;
if can SAT_RULE `p ==> q` || can SAT_RULE `p /\ F`
then failwith "sat_test: unexpected success" else ();;

(* Atoms that differ only in the names of bound variables are one atom *)

sat_test `(!x:A. P x) ==> (!y:A. P y)`;;
sat_test `(\x:A. x) = f /\ q \/ r ==> r \/ q /\ (\y:A. y) = f`;;

prove
 (`p /\ (p ==> q) /\ (q ==> r) ==> r`,
  SAT_TAC);;

prove
 (`p /\ (p ==> q) ==> (q ==> r) ==> r`,
  REPEAT STRIP_TAC THEN ASM_SAT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Check that SMT proves exactly the term given, using at most the           *)
(* hypotheses of the theorems given; or that it fails where it should.       *)
(* ------------------------------------------------------------------------- *)

let smt_test ths tm =
  let th = time (SMT ths) tm in
  if concl th = tm && subset (hyp th) (unions(map hyp ths)) then th
  else failwith "smt_test: wrong theorem";;

let smt_test_fails ths tm =
  if can (SMT ths) tm then failwith "smt_test_fails: unexpected success"
  else ();;

(* ------------------------------------------------------------------------- *)
(* Propositional logic, where SMT is just a SAT solver.                      *)
(* ------------------------------------------------------------------------- *)

smt_test [] `p \/ ~p`;;
smt_test [] `(p ==> q) <=> (~q ==> ~p)`;;
smt_test [] `((p <=> q) <=> r) <=> (p <=> (q <=> r))`;;
smt_test [] `(if p then q else r) <=> (p ==> q) /\ (~p ==> r)`;;
smt_test [] `p /\ (q ==> r) ==> s <=> (~p \/ q \/ s) /\ (~p \/ ~r \/ s)`;;
smt_test [] `(p <=> T) <=> p`;;
smt_test [] `~ ~ ~p <=> ~p`;;
smt_test [] `T`;;
smt_test [] `F ==> p`;;
smt_test_fails [] `p ==> q`;;
smt_test_fails [] `F`;;

(* A chain of equivalences, exponential for TAUT *)

smt_test []
 (let x i = mk_var("x" ^ string_of_int i,bool_ty) in
  let rec chain l =
    match l with [a] -> a | a::r -> mk_iff(a,chain r) | [] -> failwith "" in
  mk_iff(chain (map x (1--30)),chain (map x (rev (1--30)))));;

(* The pigeonhole principle: 6 pigeons do not fit in 5 holes *)

smt_test []
 (let p i j = mk_var("p_" ^ string_of_int i ^ "_" ^ string_of_int j,bool_ty) in
  mk_imp(list_mk_conj (map (fun i -> list_mk_disj (map (p i) (1--5))) (1--6)),
         list_mk_disj (flat (map (fun j ->
           flat (map (fun i ->
             map (fun i' -> mk_conj(p i j,p i' j)) ((i + 1)--6)) (1--5)))
          (1--5)))));;

(* Truth values inside formulas *)

smt_test [] `~(~(a <=> b) <=> F) <=> ~(~(b <=> a) <=> F)`;;
smt_test [] `(if p then F else q) <=> ~(p \/ ~(q /\ T))`;;

(* Two 16-bit ripple-carry adders, with the arguments in the other order
   in one of them, give the same sum bits *)

smt_test []
 (let a i = mk_var("a" ^ string_of_int i,bool_ty)
  and b i = mk_var("b" ^ string_of_int i,bool_ty) in
  let xor p q = mk_neg(mk_iff(p,q)) in
  let rec sums x y i c =
    if i = 16 then [] else
    xor (xor (x i) (y i)) c ::
    sums x y (i + 1) (mk_disj(mk_conj(x i,y i),mk_conj(c,xor (x i) (y i)))) in
  list_mk_conj (map2 (curry mk_iff) (sums a b 0 `F`) (sums b a 0 `F`)));;

(* ------------------------------------------------------------------------- *)
(* Equality and uninterpreted functions.                                     *)
(* ------------------------------------------------------------------------- *)

smt_test [] `(f(f(f(f(f(x:A))))) = x) /\ (f(f(f(x))) = x) ==> (f(x) = x)`;;
smt_test [] `(f a = (a:A)) ==> (f(f a) = a)`;;
smt_test []
 `((a:A) = f a) /\ ((g b (f a)) = (f (f a))) /\ ((g a b) = (f (g b a)))
  ==> (g a b = a)`;;
smt_test [] `((u:A) = v) ==> (P u <=> P v)`;;
smt_test []
 `(((a:A) = b) \/ (c = d)) /\ ((a = c) \/ (b = d)) ==> (a = d) \/ (b = c)`;;
smt_test []
 `(f(f(f(f(a:A)))) = a) /\ (f(f(f(f(f(f(a)))))) = a) /\
  something(irrelevant:B) /\
  (f(f(f(f(b)))) = f(f(f(f(f(f(f(f(f(f(c))))))))))) /\
  ~(otherthing) /\ ~(f(a) = a) /\ ~(f(b) = b) /\
  P(f(f(f(a)))) ==> P(f(a))`;;
smt_test [] `(if p then (x:A) = y else x = z) /\ y = z ==> f x = (f z:B)`;;
smt_test [] `f (\x:num. x + 1) = 0 ==> f (\y. y + 1) = 0`;;
smt_test [] `(x <=> y) ==> [x /\ y; y] = [y; x \/ y]`;;
smt_test [ASSUME `(a:A) = b`; ASSUME `(b:A) = c`] `(f:A->B) a = f c`;;
smt_test [] `(f:bool->A) (p <=> q) = f (q <=> p)`;;
smt_test [] `(f:bool->A) (~p) = a /\ f (p ==> F) = b ==> a = b`;;
smt_test [] `(f:bool->A) ((x:B) = y) = f (y = x)`;;
smt_test_fails [] `(f:A->A) x = f y ==> x = y`;;

(* ------------------------------------------------------------------------- *)
(* Linear arithmetic.                                                        *)
(* ------------------------------------------------------------------------- *)

smt_test [] `x:real <= y /\ y <= z ==> x <= z`;;
smt_test [] `x:real < y \/ x = y \/ y < x`;;
smt_test [] `&0 < x ==> &0 < x / &2`;;
smt_test [] `abs(x - y) < e /\ abs(y - z) < e ==> abs(x - z) < &2 * e`;;
smt_test [] `max x y >= x /\ min x y <= y:real`;;
smt_test [] `abs(--x - --y) = abs(x - y:real)`;;
smt_test [] `x:num < 2 /\ ~(x = 0) ==> x = 1`;;
smt_test [] `x - y <= x:num`;;
smt_test [] `y <= x ==> x - y + y = x:num`;;
smt_test [] `x * y + 1 > 0:num`;;
smt_test [] `2 <= p ==> k * (if p <= 1 then 0 else 1) = k:num`;;
smt_test [] `m DIV 2 <= m /\ m MOD 3 < 3 /\ PRE m <= m`;;
smt_test [] `m DIV 0 = 0 /\ m MOD 0 = m`;;
smt_test [] `EVEN n \/ ODD n`;;
smt_test [] `MAX m n >= m /\ MIN m n <= m`;;
smt_test [] `&2 * x:int < &5 ==> x <= &2`;;
smt_test [] `abs(x:int) >= &0 /\ x rem &5 < &5`;;
smt_test [] `(let x = 2 in x + x) = 4:num`;;
smt_test [] `SUC a * b = b + a * b`;;
smt_test [] `(2 * n + 1) DIV 2 = n`;;

(* Refutations by equations alone, with fractions and decimals, and with
   strict and other inequalities together *)

smt_test [] `~(x:real = x + &1) /\ ~(x + &1 = x)`;;
smt_test [] `x / &2 + y / &3 <= &1 /\ x >= &2 ==> y < &1`;;
smt_test [] `x = #1.5 /\ #0.1 * y <= x ==> f(&2 * x) = f(&3):A /\ y <= &15`;;
smt_test [] `~(&2 * x < &3 /\ &3 * x >= &5)`;;
smt_test [] `&3 * x > &1 /\ &2 * x < &3 ==> x = &1:int`;;

(* Facts about integers that need a case split on the value of a variable *)

smt_test [] `~(2 * x = 3)`;;
smt_test [] `&3 * (x:int) + &2 * y = &1 ==> x < &0 \/ y < &0`;;
smt_test [] `~(&3 * (x:int) <= &2 /\ &1 <= &3 * x)`;;

(* A long chain of strict inequalities *)

smt_test []
 (let x i = mk_var("x" ^ string_of_int i,`:real`) in
  let lt = mk_binop `(<):real->real->bool` in
  mk_imp(list_mk_conj (map (fun i -> lt (x i) (x (i + 1))) (0--49)),
         lt (x 0) (x 50)));;

smt_test_fails [] `x:real <= y ==> x < y`;;
smt_test_fails [] `x:num < 2 ==> x = 1`;;

(* ------------------------------------------------------------------------- *)
(* Combinations of theories.                                                 *)
(* ------------------------------------------------------------------------- *)

smt_test [] `x:real <= y /\ y <= x ==> f x = (f y:A)`;;
smt_test [] `m <= n /\ n <= m ==> (f:num->num) m = f n`;;
smt_test [] `f(x:num) <= 5 /\ x = y ==> f y < 6`;;
smt_test [] `(f:real->A) = g /\ x <= y /\ y <= x ==> f x = g y`;;
smt_test [] `(h:A->real->B) a = h b /\ x <= y /\ y <= x ==> h a x = h b y`;;

(* The example of Nelson and Oppen *)

smt_test [] `x:real <= y /\ y <= x + &0 /\ P(h x - h y:real) ==> P(&0)`;;

(* Equalities applied inside products, which are otherwise atomic *)

smt_test [] `a + b = x ==> x * c = a * c + b * c`;;
smt_test [] `(x:real) = y * z /\ y = &2 ==> x * w = &2 * w * z`;;
smt_test [] `n = 2 * m /\ m = k + 1 ==> n * j = 2 * k * j + 2 * j`;;
smt_test [] `(a:int) = b ==> g(a * c * d) = g(d * b * c):int`;;
smt_test [] `x:real = f(y:A) /\ f y = z + &1 ==> x * w = w * z + w`;;
smt_test []
 `~(p = 0) /\ (!m n. ~(m = 0) ==> (m * n) DIV m = n)
  ==> (p * d * r) DIV p * p = p * d * r`;;

(* A term of type num with no integer value where a case split on its
   subterm f 1 settles things, but one on the term itself does not *)

smt_test []
 `(1 * 2) * y * x = 2 /\ (y + 1) - f 1 = f 1 + 1 * y /\
  f z + z * y = 2 /\ 1 * y - (z + 0) = z ==> x < f 1`;;

(* Here z must be -1/2, but y or f (g x z) has no integer value either *)

smt_test []
 `z - (&1 + y) = f (g x z:A) /\ &1 - z - (&2 + z) = x - x
  ==> x - x < &1 + y:int`;;

(* Pairs, lists and other recursive types *)

smt_test [] `(a:A,b:B) = (c,d) ==> a = c /\ b = d`;;
smt_test [] `(p:A#B) = (FST p,SND p)`;;
smt_test [] `(p:num#num) = (1,2) ==> FST p < SND p`;;
smt_test [] `CONS (h:A) t = CONS h' t' ==> h = h' /\ t = t'`;;
smt_test [] `l = CONS (h:A) t ==> HD l = h /\ TL l = t /\ ~NULL l`;;
smt_test [] `SOME (x:A) = SOME y ==> x = y`;;
smt_test [] `~(SOME (x:A) = NONE) /\ ~(INL (a:A) = INR (b:B))`;;

(* Examples from the "decision" library of hol90 by Richard Boulton *)

smt_test [] `((m <= n) /\ ~(m = n)) ==> (SUC m) <= n`;;
smt_test []
 `((p + 3) <= n)
  ==> (!m. (if m EXP 2 = 0 then n - 1 else n - 2) > p:num)`;;
smt_test []
 `~((x:num) <= y /\ y <= x + HD [0;x] /\ P(h(x) - h(y):num) /\ ~P(0))`;;
smt_test []
 `((HD x = HD y) /\ (TL x = TL y) /\ ~(NULL x) /\ ~(NULL y)) ==>
  (f(x) = (f:(A)list -> B)(y))`;;
smt_test []
 `(n:num > k) /\ (SND p1 <= k + HD l) /\ (p1 = ([0;1;2],m)) /\ (l = [1;2])
  ==> (FST (if m <= n then p1 else p2) = CONS 0 l)`;;
smt_test []
 `!t. (if SUC t = 0 then F else inp (SUC t - SUC 0)) /\ inp (SUC t) <=>
      inp t /\ inp (SUC t)`;;

(* A "diamond": case splits linked by transitivity *)

smt_test []
 (let v s i = mk_var(s ^ string_of_int i,`:A`) in
  let step i =
    mk_disj(mk_conj(mk_eq(v "x" i,v "y" i),mk_eq(v "y" i,v "x" (i + 1))),
            mk_conj(mk_eq(v "x" i,v "z" i),mk_eq(v "z" i,v "x" (i + 1)))) in
  mk_imp(list_mk_conj (map step (0--29)),mk_eq(v "x" 0,v "x" 30)));;

(* ------------------------------------------------------------------------- *)
(* Quantifiers. In the first group the variables range over types with       *)
(* just the terms present in the problem, which are all tried.               *)
(* ------------------------------------------------------------------------- *)

smt_test [] `(!i:A. x i < 10) ==> (!i:A. x i + 1 <= 12:num)`;;
smt_test [] `(!x:A. P x ==> Q x) /\ P a ==> Q a`;;
smt_test [] `(!x:A y. R x y ==> R y x) /\ R a b ==> R b a`;;
smt_test []
 `(!x:A y z. R x y /\ R y z ==> R x z) /\ R a b /\ R b c /\ R c d ==> R a d`;;
smt_test [] `(?x:A. !y:B. R x y) ==> !y. ?x. R x y`;;
smt_test []
 `(!i:A j. ~(i = j) ==> x i + x j <= &10) /\ ~(a = b)
  ==> (x a:real) + x b <= &10`;;
smt_test [] `(!i:A. &0 <= x i) /\ (!i. x i <= y i) ==> !i. &0 <= (y i:real)`;;
smt_test [] `~(!x:A. P x) <=> ?x. ~P x`;;
smt_test [] `?x:A. P x ==> !y. P y`;;

(* Preservation of an invariant of a system of processes, in the style of
   Fontaine and Gribomont: the type P of processes has only the terms here *)

smt_test []
 `(!i:P j. pc i = 2 /\ pc j = 2 ==> i = j) /\ (!i. pc i = 2 ==> flag i) /\
  pc p = 1 /\ (!j. ~(j = p) ==> ~flag j) /\
  (!k. pc' k = if k = p then 2 else pc k:num) /\
  (!k. flag' k <=> k = p \/ flag k)
  ==> (!i j. pc' i = 2 /\ pc' j = 2 ==> i = j) /\
      (!i. pc' i = 2 ==> flag' i)`;;
smt_test [] `(!b. P b) <=> P T /\ P F`;;
smt_test [] `(?!x:A. P x) /\ P a /\ P b ==> a = b`;;

(* Here instances are found by matching *)

smt_test [] `(!i:num. x i < 10) ==> (!i:num. x i + 1 <= 12:num)`;;
smt_test [] `(!x:A. f(f x) = x) ==> f(f(f a)) = f a`;;
smt_test [] `(!n:num. f n <= f(n + 1)) ==> f 0 <= f 3:num`;;
smt_test [] `(!x:A. ?y:A. R x y) ==> ?z. R a z`;;
smt_test [] `(!x y:num. x <= y ==> f x <= f y:num) ==> f 2 <= f (2 + n)`;;

(* Theorems supplied are instantiated in the same way *)

smt_test [LE_EXISTS] `?n'':num. n' + n'' = n \/ n'' + n = n'`;;
smt_test
 [NUMBER_RULE `!x:num. x divides x`;
  NUMBER_RULE `!d a x:num. d divides a ==> d divides x * a`]
 `(!p. 1 <= p /\ p <= n ==> p divides FACT n)
  ==> (!p. 1 <= p /\ (p = SUC n \/ p <= n) ==> p divides SUC n * FACT n)`;;
smt_test [APPEND; LENGTH] `LENGTH (APPEND [a:A; b] [c]) = 3`;;

(* The one-point rule: where a hypothesis equates a quantified variable to a
   term, the term is put for it. Membership of an image unfolds to such a
   formula, and the terms f a wanted for its variable need not occur *)

smt_test [IN_IMAGE] `~(s = {}) ==> ~(IMAGE (f:A->B) s = {})`;;
smt_test [IN_IMAGE] `IMAGE (f:A->B) (s UNION t) = IMAGE f s UNION IMAGE f t`;;
smt_test []
 `(!y:B. (?x:A. y = f x /\ P x) ==> Q y) /\ (!y. Q y ==> R y) /\ P a
  ==> R (f a)`;;

(* Inductions: the predicate of the scheme is given the body of the formula
   that is to be proved *)

smt_test [num_INDUCTION] `f 0 = 0 /\ (!n. f (SUC n) = f n) ==> !n. f n = 0`;;
smt_test [FINITE_INDUCT_STRONG]
 `(P:(A->bool)->bool) {} /\ (!x s. P s ==> P (x INSERT s))
  ==> !s. FINITE s ==> P s`;;

(* One with type variables alone is used at each type that fits *)

smt_test [FINITE_EMPTY]
 `!s:A->bool t:B->bool. ~FINITE s /\ ~FINITE t ==> ~(s = {}) /\ ~(t = {})`;;

(* Theorems whose patterns match nothing in the goal: the last resort *)

smt_test [FINITE_SUBSET; SUBSET_UNIV]
 `FINITE (UNIV:A->bool) ==> !s:A->bool. FINITE s`;;
smt_test [REAL_INV_INV; REAL_INV_1] `!x. inv x = &1 <=> x = &1`;;
smt_test [] `?q r. m + a * (q + q) = m + a * r:num`;;
smt_test [] `(y:A) = (@x. P x) /\ (?x. P x) ==> P y`;;
smt_test [HAS_SIZE_POWERSET; HAS_SIZE]
 `!s:A->bool. FINITE s ==> FINITE {t | t SUBSET s}`;;
smt_test [] `!(f:A->B) s. ?g. !x. x IN s ==> ?y. y IN s /\ g y = f x`;;

(* Instances that need simplifying where an abstraction or a numeral is put
   for a variable *)

smt_test [] `(!f:num->num. f 2 = 5 ==> R f) ==> R (\x. 2 * x + 1)`;;
smt_test [] `(!s:num->bool. P s ==> 3 IN s) /\ P {x | x < n} ==> 2 < n`;;

(* Instances with terms that only unification finds *)

smt_test [] `(!a:A. P (\i:B. a) ==> Q a) /\ (!a:B->A. P a) ==> !b. Q b`;;

(* Skolem functions: the witnesses for instances of a formula are given by
   a function, which is itself the value needed for a variable; and a
   function that is a witness can be used likewise *)

smt_test [] `(!x:A. ?y:B. R x y) ==> ?f. !x. R x (f x)`;;
smt_test [] `!f:A->B. (!y. ?x. f x = y) <=> (?g. !y. f (g y) = y)`;;
smt_test [] `(!x:A. P x <=> ?y:B. R x y) ==> ?f. !x. P x ==> R x (f x)`;;
smt_test [] `(!n. ?m. n < m /\ P m) ==> ?f. !n:num. n < f n /\ P (f n)`;;
smt_test [] `(!x:A. ?y:B. R x y) /\ a = b ==> ?u v. R a u /\ R b v /\ u = v`;;
smt_test [DEPENDENT_CHOICE_FIXED] (concl DEPENDENT_CHOICE);;

(* Theorems that the arithmetic solver could prove itself are used all the
   same: they show which terms matter, here (a + b) - a and SUC a, and
   EXP_ADD is used from right to left *)

smt_test [REAL_ARITH `!x y:real. (x + y) - x = y`]
 `(!x y:real. P x /\ P y ==> P (x - y)) /\ P a /\ P (a + b) ==> P b`;;
smt_test [LT]
 `(!x:num. x IN t ==> x <= a) /\ (!x. ?y. y IN t /\ l (f y:A) (f x))
  ==> ?i j. i < j /\ l (f i) (f j:A)`;;
smt_test [EXP_ADD]
 `(!m n. a EXP m = a EXP n ==> m = n) /\ a EXP i * a EXP j = a EXP k
  ==> k = i + j`;;
smt_test [MULT_SYM; MULT_ASSOC] `(p * d) * r = r * p * d`;;

smt_test [LT; MOD_EQ_SELF; MOD_LT_EQ]
 `!P n. (?a. a < n /\ P a) <=> ~(n = 0) /\ (?a. P (a MOD n))`;;
smt_test [INT_DIVISION; INT_REM_MOD_SELF]
 `!a n:int. ~(n = &0) ==> ?x. &0 <= x /\ x < abs n /\ (x == a) (mod n)`;;
smt_test_fails [] `(!x:A. P x ==> Q x) ==> !x. Q x`;;

(* ------------------------------------------------------------------------- *)
(* Functions given by abstractions.                                          *)
(* ------------------------------------------------------------------------- *)

smt_test [] `f = (\x. x + 1) ==> f 2 = 3`;;
smt_test [] `(!x. f x = g x) ==> (\y. f y) = (\y:A. g y:B)`;;
smt_test [] `(\(x:A,y:B). f x y) (a,b) = (f a b:C)`;;
smt_test [] `(\(x,y). x + y) (1,2) = 3`;;
smt_test [] `g = (\x:num. x) ==> MAP g l = MAP (\x. x) l`;;
smt_test []
 `(!R:A->A->bool. proper R = (\x y. R x y /\ ~(x = y))) /\ proper l a b
  ==> l a b /\ ~(a = b)`;;

(* Abstractions are looked up with standard names put for their bound
   variables. A free variable that has such a name must not be taken for a
   bound one: here that would make a constant function and the identity
   the same term *)

let smt_test_name = vsubst [mk_var("%0",`:A`),`a:A`];;

smt_test []
 (smt_test_name
   `(\v:A. a:A) = (\v. v) ==> P (\v:A. a:A) ==> (P:(A->A)->bool) (\v. v)`);;
smt_test_fails []
 (smt_test_name `P (\v:A. a:A) ==> (P:(A->A)->bool) (\v. v)`);;

(* ------------------------------------------------------------------------- *)
(* Sets, by instantiating the lemmas about membership.                       *)
(* ------------------------------------------------------------------------- *)

smt_test [] `(s:A->bool) SUBSET t ==> s UNION u SUBSET t UNION u`;;
smt_test [] `(s:A->bool) UNION (t INTER u) = (s UNION t) INTER (s UNION u)`;;
smt_test [] `{a:A,b} SUBSET {b,c,a} /\ {a,b} = {b,a,a}`;;
smt_test [] `(x:num) IN {y | y > 2} ==> x IN {y | y > 1}`;;
smt_test [] `(a:A) IN s ==> a INSERT (s DELETE a) = s`;;

(* ------------------------------------------------------------------------- *)
(* GEN_SMT takes the limit on the clauses added during the search as an      *)
(* argument: one instance is needed here.                                    *)
(* ------------------------------------------------------------------------- *)

GEN_SMT 1 [] `(!x:A. P x ==> Q x) /\ P a ==> Q a`;;
if can (GEN_SMT 0 []) `(!x:A. P x ==> Q x) /\ P a ==> Q a`
then failwith "GEN_SMT: unexpected success" else ();;

(* The limit is on the clauses from every source: one is needed from the
   arithmetic solver in the first of these and one from congruence in the
   second, but none in the third *)

GEN_SMT 1 [] `x:real <= y /\ y <= z ==> x <= z`;;
GEN_SMT 1 [] `x:A = y ==> (f:A->B) x = f y`;;
GEN_SMT 0 [] `p /\ (p ==> q) ==> q`;;
if can (GEN_SMT 0 []) `x:real <= y /\ y <= z ==> x <= z` ||
   can (GEN_SMT 0 []) `x:A = y ==> (f:A->B) x = f y`
then failwith "GEN_SMT: unexpected success" else ();;

(* ------------------------------------------------------------------------- *)
(* SET_TAC and SET_RULE give the formula that their rewriting produces to    *)
(* GEN_SMT 300 before MESON, so that arithmetic can be used in it.           *)
(* ------------------------------------------------------------------------- *)

SET_RULE `{x | x < 3} SUBSET {x:num | x < 5}`;;
SET_RULE `!n. {i | i < n} UNION {i | n <= i} = (:num)`;;
SET_RULE `IMAGE (\x. x + 1) {1,2} = {2,3}`;;
SET_RULE `{x:real | &0 < x /\ x < &1} INTER {x | &2 < x} = {}`;;

(* One that SMT gives up, and so is left to MESON as before *)

prove
 (`~(?a:real. (:real) = {a})`,
  SET_TAC[REAL_ARITH `~(&1 = &0)`]);;

(* ------------------------------------------------------------------------- *)
(* Adding a theory solver. Given the literals that currently hold, a solver  *)
(* returns theorems refuting some of them (or nothing). Here an existing     *)
(* rule is simply tried on the literals that involve divisibility.           *)
(* ------------------------------------------------------------------------- *)

let SMT_DIVIDES (rep:term->term) lits =
  let divides t = is_const t && fst(dest_const t) = "num_divides" in
  let lits' = filter (can (find_term divides)) lits in
  if lits' = [] then [] else
  try [UNDISCH_ALL(NUMBER_RULE(itlist (curry mk_imp) lits' `F`))]
  with Failure _ -> [];;

smt_theories := (!smt_theories) @ ["divides",SMT_DIVIDES];;

smt_test []
 `(a:num) divides b /\ (b divides c \/ b = c) /\ x < y
  ==> a divides c /\ x <= y`;;

smt_theories := filter (fun (name,_) -> name <> "divides") (!smt_theories);;

(* ------------------------------------------------------------------------- *)
(* The tactics.                                                              *)
(* ------------------------------------------------------------------------- *)

prove
 (`!f:num->num. (!n. f n <= f(n + 1)) ==> !n. f n <= f(n + 2)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN ASM_SMT_TAC[]);;

prove
 (`!s:A->bool x y. x IN s /\ ~(y IN s) ==> ~(x = y)`,
  SMT_TAC[]);;
