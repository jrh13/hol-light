(* ========================================================================= *)
(* The x448 function, and curve448 over extensions of the prime field.       *)
(* ========================================================================= *)

needs "EC/curve448.ml";;
needs "EC/xzprojective.ml";;
needs "EC/quadext.ml";;

(* ------------------------------------------------------------------------- *)
(* The generalization of curve448 to any field.                              *)
(* ------------------------------------------------------------------------- *)

let curve448x = define
 `curve448x (f:A ring) = (f,ring_of_num f A_448,ring_of_num f 1)`;;

let curve448x_curve448 = prove
 (`curve448x (integer_mod_ring p_448) = curve448`,
  REWRITE_TAC[curve448; curve448x; PAIR_EQ; p_448; A_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nonsingularity, in particular over extensions of curve448 prime field.    *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_NONSINGULAR_CURVE448X_GEN = prove
 (`!f:A ring.
        field f /\
        ~(ring_char f divides 1527363642)
        ==> montgomery_nonsingular(curve448x f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[montgomery_nonsingular; curve448x] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; INTEGRAL_DOMAIN_RULE
   `ring_pow f x 2 = ring_of_num f 4 <=>
    x = ring_of_num f 2 \/ x = ring_neg f (ring_of_num f 2)`] THEN
  REWRITE_TAC[GSYM RING_OF_INT_NEG; GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[RING_OF_INT_EQ; RING_OF_INT_EQ_0] THEN REWRITE_TAC[INT_CONG] THEN
  REWRITE_TAC[A_448] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN POP_ASSUM MP_TAC THEN
  POP_ASSUM(MP_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
        MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SPEC_TAC(`ring_char (f:A ring)`,`p:num`) THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MESON[PRIME_1] `prime p ==> ~(p = 1)`] THEN
  REWRITE_TAC[ARITH_RULE `1527363642 = 2 * 3 * 7 * 1861 * 19541`;
              ARITH_RULE `156324 = 2 EXP 2 * 3 * 7 * 1861`;
              ARITH_RULE `156328 = 2 EXP 3 * 19541`] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN CONV_TAC TAUT);;

let MONTGOMERY_NONSINGULAR_CURVE448X = prove
 (`!f:A ring.
        field f /\ ring_char f = p_448
        ==> montgomery_nonsingular(curve448x f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MONTGOMERY_NONSINGULAR_CURVE448X_GEN THEN
  ASM_REWRITE_TAC[p_448] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* We don't have strong nonsingularity in general but we do have this        *)
(* analogous property for an X coordinate belonging to the prime (sub)field. *)
(* ------------------------------------------------------------------------- *)

let SPECIALLY_NONSINGULAR_CURVE448X = prove
 (`!f X y:A.
        field f /\ ring_char f = p_448 /\
        montgomery_curve (curve448x f) (SOME(ring_of_num f X,y))
        ==> (y = ring_0 f <=> ring_of_num f X = ring_0 f)`,
  let lemma = prove
   (`!f:A ring.
          field f /\
          A IN ring_carrier f /\
          x IN ring_carrier f /\
          y IN ring_carrier f /\
          ~(ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) x) A) 2 =
            ring_sub f (ring_pow f A 2) (ring_of_num f 4))
          ==> ring_mul f (ring_1 f) (ring_pow f y 2) =
              ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f A (ring_pow f x 2)) x)
          ==> (y = ring_0 f <=> x = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[montgomery_curve; curve448x; RING_OF_NUM_1] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_CLAUSES] THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ; A_448; p_448] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(z EXP 2 == a) (mod p) ==> ?x:num. (x EXP 2 == a) (mod p)`)) THEN
  SIMP_TAC[EULER_CRITERION; REWRITE_RULE[p_448] PRIME_P448] THEN
  CONV_TAC(DEPTH_CONV
   (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group over the general field.                     *)
(* ------------------------------------------------------------------------- *)

let curve448x_group = define
 `curve448x_group (f:A ring) = montgomery_group(curve448x f)`;;

let CURVE448X_CURVE448_GROUP = prove
 (`curve448x_group (integer_mod_ring p_448) = curve448_group`,
  REWRITE_TAC[curve448_group; curve448x_group; curve448x] THEN
  REWRITE_TAC[p_448; A_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC[]);;

let CURVE448X_GROUP_GEN = prove
 (`!f:A ring.
        field f /\ ~(ring_char f divides 1527363642)
        ==> group_carrier (curve448x_group f) =
              montgomery_curve (curve448x f) /\
            group_id (curve448x_group f) =
              NONE /\
            group_inv (curve448x_group f) =
              montgomery_neg (curve448x f) /\
            group_mul (curve448x_group f) =
              montgomery_add (curve448x f)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[curve448x_group; curve448x] THEN
  MATCH_MP_TAC MONTGOMERY_GROUP THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[GSYM curve448x] THEN
  ASM_SIMP_TAC[MONTGOMERY_NONSINGULAR_CURVE448X_GEN] THEN
  POP_ASSUM MP_TAC THEN SIMP_TAC[CONTRAPOS_THM] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let CURVE448X_GROUP = prove
 (`!f:A ring.
        field f /\ ring_char f = p_448
        ==> group_carrier (curve448x_group f) =
              montgomery_curve (curve448x f) /\
            group_id (curve448x_group f) =
              NONE /\
            group_inv (curve448x_group f) =
              montgomery_neg (curve448x f) /\
            group_mul (curve448x_group f) =
              montgomery_add (curve448x f)`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CURVE448X_GROUP_GEN THEN
  ASM_REWRITE_TAC[p_448] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let GROUP_POW_CURVE448X_TORSION = prove
 (`!(f:A ring) n.
        field f /\ ring_char f = p_448
        ==> group_pow (curve448x_group f) (SOME(ring_0 f,ring_0 f)) n =
            if EVEN n then NONE else SOME(ring_0 f,ring_0 f)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[group_pow; EVEN; CURVE448X_GROUP; COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[montgomery_add; curve448x]);;

(* ------------------------------------------------------------------------- *)
(* Construction of a quadratic extension (Z/p_448)/sqrt(7), so that every    *)
(* element of the prime field Z/p_448 becomes a square (7 is the least       *)
(* nonsquare modulo p_448). This is a field of characteristic p_448 where    *)
(* all u-coordinates in the prime field, including those of points of the    *)
(* quadratic twist of curve448, are u-coordinates of points on curve448.     *)
(* ------------------------------------------------------------------------- *)

let sqintmod448_field = new_definition
 `sqintmod448_field = quadratic_extension (integer_mod_ring p_448) 7`;;

let FIELD_SQINTMOD448_FIELD = prove
 (`field sqintmod448_field`,
  REWRITE_TAC[sqintmod448_field] THEN
  MATCH_MP_TAC FIELD_QUADRATIC_EXTENSION THEN
  REWRITE_TAC[TAUT `p ==> ~q <=> ~(p /\ q)`; GSYM NOT_EXISTS_THM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_ROOT_EXISTS] THEN
  REWRITE_TAC[el 9 (CONJUNCTS INTEGER_MOD_RING_CLAUSES)] THEN
  REWRITE_TAC[INT_OF_NUM_REM; INTEGER_MOD_RING_ROOT_EXISTS] THEN
  SIMP_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448; EULER_CRITERION] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SIMP_TAC[p_448; MOD_LT; ARITH_LE; ARITH_LT] THEN
  CONV_TAC(DEPTH_CONV
   (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RING_CHAR_SQINTMOD448_FIELD = prove
 (`ring_char sqintmod448_field = p_448`,
  REWRITE_TAC[sqintmod448_field; RING_CHAR_QUADRATIC_EXTENSION] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CHAR]);;

let SQUARE_ROOTS_SQINTMOD448_FIELD = prove
 (`!n. ?x. x IN ring_carrier sqintmod448_field /\
           ring_pow sqintmod448_field x 2 = ring_of_num sqintmod448_field n`,
  let lemma = prove
   (`!a. ?x. (x EXP 2 == a) (mod p_448) \/ (x EXP 2 == 7 * a) (mod p_448)`,
    SIMP_TAC[EXISTS_OR_THM; EULER_CRITERION;
             PRIME_P448; PRIME_DIVPROD_EQ] THEN
    GEN_TAC THEN
    MP_TAC(SPECL [`p_448`; `1`; `a EXP ((p_448 - 1) DIV 2)`]
      CONG_SQUARE_1_PRIME_POWER) THEN
    MP_TAC(ONCE_REWRITE_RULE[COPRIME_SYM]
     (SPECL [`a:num`; `p_448`] FERMAT_LITTLE_PRIME)) THEN
    MP_TAC(SPECL [`p_448`; `a:num`] PRIME_COPRIME_EQ) THEN
    REWRITE_TAC[PRIME_P448] THEN
    ASM_CASES_TAC `p_448 divides a` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[EXP_1; EXP_EXP] THEN DISCH_TAC THEN
    ANTS_TAC THENL [REWRITE_TAC[p_448; ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(p_448 - 1) DIV 2 * 2 = p_448 - 1` SUBST1_TAC THENL
     [REWRITE_TAC[p_448] THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(TAUT `(q ==> q') ==> p \/ q ==> p \/ r \/ q'`) THEN
    REWRITE_TAC[MULT_EXP; CONG] THEN ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[p_448] THEN
    CONV_TAC(DEPTH_CONV
     (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `p /\ q <=> ~(p ==> ~q)`] THEN
  SIMP_TAC[RING_POW_2] THEN REWRITE_TAC[NOT_IMP] THEN
  REWRITE_TAC[sqintmod448_field; QUADRATIC_EXTENSION] THEN
  REWRITE_TAC[RING_OF_NUM_QUADRATIC_EXTENSION; EXISTS_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC(MESON[]
   `!p. (?x y. P (&x rem p) (&y rem p)) ==> (?x y. P x y)`) THEN
  EXISTS_TAC `&p_448:int` THEN REWRITE_TAC[INT_LT_REM_EQ; PAIR_EQ] THEN
  SIMP_TAC[INT_ARITH `~(&p:int < &0)`; INT_POS; INT_REM_POS_EQ] THEN
  REWRITE_TAC[INT_ARITH `&p:int = &0 \/ &0:int < &p`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  MP_TAC(SPEC `n:num` lemma) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`m:num`; `0`];
    MAP_EVERY EXISTS_TAC [`0`; `m * inverse_mod p_448 7`]] THEN
  REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; MOD_0] THEN
  ASM_REWRITE_TAC[GSYM EXP_2; GSYM CONG] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `(m EXP 2 == t * n) (mod p) /\ (t * i == 1) (mod p)
    ==> (t * (m * i) EXP 2 == n) (mod p)`) THEN
  ASM_REWRITE_TAC[INVERSE_MOD_RMUL_EQ] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC COPRIME_CONV);;

(* ------------------------------------------------------------------------- *)
(* An explicitly computational definition of the pure x448 function as       *)
(* "purex448_def" and then an equivalent "purex448" giving it as a function  *)
(* of the u (or x) coordinate alone, the analog for curve448 of Bernstein's  *)
(* Theorem 2.1 for curve25519 in the curve25519 paper. The "pure" means it   *)
(* does not prenormalize n and q, although it does automatically/implicitly  *)
(* reduce the q input modulo p_448.                                          *)
(* ------------------------------------------------------------------------- *)

let x448_ladderstep = define
 `x448_ladderstep b P (P0,P1) =
        if b then (montgomery_xzdiffadd curve448 P P1 P0,
                   montgomery_xzdouble curve448 P1)
        else (montgomery_xzdouble curve448 P0,
              montgomery_xzdiffadd curve448 P P1 P0)`;;

let x448_ladder = define
 `x448_ladder n P =
    if n = 0 then ((&1,&0),P)
    else x448_ladderstep (n MOD 2 = 1) P (x448_ladder (n DIV 2) P)`;;

let purex448_def = define
 `purex448(n,q) =
        if q MOD p_448 = 0 then 0 else
        let (X,Z) = FST(x448_ladder n (&q,&1)) in
        let x = num_of_int(X rem &p_448)
        and z = num_of_int(Z rem &p_448) in
        if z = 0 then 0 else
        (x * inverse_mod p_448 z) MOD p_448`;;

let PUREX448_LADDER = prove
 (`!(f:A ring) x y n.
        field f /\ ring_char f = p_448 /\
        SOME(ring_of_num f x,y) IN group_carrier (curve448x_group f) /\
        ~(ring_of_num f x = ring_0 f)
        ==> let (X,Z),(X',Z') = x448_ladder n (&x,&1) in
            montgomery_xz f (group_pow (curve448x_group f)
                                       (SOME(ring_of_num f x,y)) n)
                            (ring_of_int f X,ring_of_int f Z) /\
            montgomery_xz f (group_pow (curve448x_group f)
                                       (SOME(ring_of_num f x,y)) (n+1))
                            (ring_of_int f X',ring_of_int f Z')`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[x448_ladder] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[group_pow; GROUP_POW_1; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[CURVE448X_GROUP] THEN
    CONV_TAC let_CONV THEN REWRITE_TAC[montgomery_xz] THEN
    REWRITE_TAC[RING_OF_INT] THEN
    REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_DIV_1; RING_OF_INT] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM];
    FIRST_X_ASSUM(MP_TAC o SPEC `n DIV 2`)] THEN
  ASM_REWRITE_TAC[ARITH_RULE `n DIV 2 < n <=> ~(n = 0)`] THEN
  ABBREV_TAC `P = x448_ladder (n DIV 2) (&x,&1)` THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`P:(int#int)#(int#int)`,`P:(int#int)#(int#int)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xn:int`; `Zn:int`; `Xm:int`; `Zm:int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
  ABBREV_TAC `m = n DIV 2` THEN
  ABBREV_TAC `b = n MOD 2` THEN
  SUBGOAL_THEN `n = 2 * m + b` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "b"] THEN ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
   `montgomery_xz (f:A ring)
                  (SOME (ring_of_num f x,y)) (ring_of_num f x,ring_1 f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[montgomery_xz] THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_OF_NUM; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
   `n MOD 2 = b ==> b = 1 \/ b = 0`)) THEN
  REWRITE_TAC[ARITH_EQ; x448_ladderstep] THEN LET_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_of_num f A_448:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `(ring_of_num f x:A,ring_1 f)`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDIFFADD_GROUP);
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f A_448:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m + 1`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`]
        MONTGOMERY_XZDOUBLE_GROUP) THEN
    REWRITE_TAC[ARITH_RULE `2 * (m + 1) = (2 * m + 1) + 1`];
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f A_448:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDOUBLE_GROUP) THEN
    REWRITE_TAC[ADD_CLAUSES];
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f A_448:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `(ring_of_num f x:A,ring_1 f)`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDIFFADD_GROUP) THEN
    REWRITE_TAC[ADD_CLAUSES]] THEN
  ASM_REWRITE_TAC[GSYM curve448x; GSYM curve448x_group] THEN
  ASM_SIMP_TAC[MONTGOMERY_NONSINGULAR_CURVE448X] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_OF_NUM; FIELD_NONTRIVIAL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PAIR_EQ]) THEN
  REWRITE_TAC[montgomery_xzdiffadd; montgomery_xzdouble;
              curve448; curve448x] THEN
  REWRITE_TAC[PAIR_EQ; GSYM curve448; curve448x] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[]);;

let PUREX448_BOUND = prove
 (`!n q. purex448(n,q) < p_448`,
  REPEAT GEN_TAC THEN REWRITE_TAC[purex448_def] THEN LET_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ_LT; p_448] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PUREX448 = prove
 (`!(f:A ring) n q Q.
        field f /\ ring_char f = p_448 /\
        Q IN group_carrier(curve448x_group f) /\
        montgomery_xmap f Q = ring_of_num f q
        ==> montgomery_xmap f (group_pow (curve448x_group f) Q n) =
            ring_of_num f (purex448(n,q))`,
  MAP_EVERY X_GEN_TAC [`f:A ring`; `n:num`; `q:num`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [SIMP_TAC[GSYM CURVE448X_GROUP; GROUP_POW_ID; IMP_CONJ] THEN
    SIMP_TAC[CURVE448X_GROUP; purex448_def; montgomery_xmap] THEN
    REPLICATE_TAC 3 DISCH_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`]] THEN
  ASM_CASES_TAC `ring_of_num f q:A = ring_0 f` THENL
   [ASM_REWRITE_TAC[montgomery_xmap] THEN STRIP_TAC THEN
    UNDISCH_THEN `x:A = ring_0 f` SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `0`; `y:A`]
       SPECIALLY_NONSINGULAR_CURVE448X) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[CURVE448X_GROUP; IN]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `n:num`]
        GROUP_POW_CURVE448X_TORSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_OF_NUM_EQ_0]) THEN
    ASM_SIMP_TAC[DIVIDES_MOD; purex448_def; RING_OF_NUM_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[montgomery_xmap];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [montgomery_xmap]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_OF_NUM_EQ_0]) THEN
  ASM_SIMP_TAC[DIVIDES_MOD; purex448_def; RING_OF_NUM_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`; `y:A`; `n:num`]
        PUREX448_LADDER) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0] THEN
  ABBREV_TAC `P = x448_ladder n (&q,&1)` THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`P:(int#int)#(int#int)`,`P:(int#int)#(int#int)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xn:int`; `Zn:int`; `Xm:int`; `Zm:int`] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`group_pow (curve448x_group f) (SOME (ring_of_num f q,y:A)) n`,
           `Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[montgomery_xz; montgomery_xmap] THEN
  SUBGOAL_THEN
   `&(num_of_int(Xn rem &p_448)) = Xn rem &p_448 /\
    &(num_of_int(Zn rem &p_448)) = Zn rem &p_448`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REWRITE_TAC[INT_REM_POS_EQ; p_448; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_0; GSYM INT_REM_EQ_0; RING_OF_NUM_0] THEN
  GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `f:A ring` RING_OF_NUM_MOD) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ring_div; RING_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  MP_TAC(ISPEC `f:A ring` RING_OF_INT_REM) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_LINV_UNIQUE THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT] THEN
  ASM_REWRITE_TAC[RING_OF_INT_CLAUSES; RING_OF_INT_EQ] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC
   `&(inverse_mod p_448 (num_of_int (Zn rem &p_448))) *
    &(num_of_int (Zn rem &p_448)):int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_LMUL THEN
    ASM_REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL];
    REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    REWRITE_TAC[INVERSE_MOD_LMUL_EQ]] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448] THEN
  ASM_REWRITE_TAC[num_divides; GSYM INT_REM_EQ_0; INT_REM_REM]);;

let PUREX448_UNIQUE = prove
 (`!n q s. purex448(n,q) = s <=>
           s < p_448 /\
           !Q. Q IN group_carrier(curve448x_group sqintmod448_field) /\
               montgomery_xmap sqintmod448_field Q =
               ring_of_num sqintmod448_field q
               ==> montgomery_xmap sqintmod448_field
                     (group_pow (curve448x_group sqintmod448_field) Q n) =
                   ring_of_num sqintmod448_field s`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[PUREX448_BOUND] THEN
    SIMP_TAC[PUREX448; FIELD_SQINTMOD448_FIELD; RING_CHAR_SQINTMOD448_FIELD];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num sqintmod448_field s =
    ring_of_num sqintmod448_field (purex448(n,q))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_OF_NUM_EQ; PUREX448_BOUND; MOD_LT; CONG;
                 RING_CHAR_SQINTMOD448_FIELD]] THEN
  SUBGOAL_THEN
   `?Q. Q IN group_carrier (curve448x_group sqintmod448_field) /\
        montgomery_xmap sqintmod448_field Q =
        ring_of_num sqintmod448_field q`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:((int#int)#(int#int))option`) THEN
    MP_TAC(ISPECL [`sqintmod448_field`; `n:num`; `q:num`;
                   `Q:((int#int)#(int#int))option`] PUREX448) THEN
    ASM_SIMP_TAC[FIELD_SQINTMOD448_FIELD; RING_CHAR_SQINTMOD448_FIELD]] THEN
  ASM_SIMP_TAC[FIELD_SQINTMOD448_FIELD; RING_CHAR_SQINTMOD448_FIELD;
               CURVE448X_GROUP] THEN
  REWRITE_TAC[IN] THEN REWRITE_TAC[EXISTS_OPTION_THM] THEN
  REWRITE_TAC[montgomery_curve; curve448x] THEN
  ASM_CASES_TAC
   `ring_of_num sqintmod448_field q = ring_0 sqintmod448_field` THEN
  ASM_REWRITE_TAC[montgomery_xmap] THEN ONCE_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  REWRITE_TAC[montgomery_curve] THEN
  EXISTS_TAC `ring_of_num sqintmod448_field q` THEN
  ASM_REWRITE_TAC[montgomery_xmap; RING_OF_NUM] THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q <=> ~(p ==> ~q)`] THEN
  SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID; RING_POW] THEN
  REWRITE_TAC[NOT_IMP; GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[SQUARE_ROOTS_SQINTMOD448_FIELD]);;

let purex448 = prove
 (`!n q. purex448(n,q) =
         @s. s < p_448 /\
             !Q. Q IN group_carrier(curve448x_group sqintmod448_field) /\
                 montgomery_xmap sqintmod448_field Q =
                 ring_of_num sqintmod448_field q
                 ==> montgomery_xmap sqintmod448_field
                       (group_pow (curve448x_group sqintmod448_field) Q n) =
                     ring_of_num sqintmod448_field s`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[GSYM PUREX448_UNIQUE] THEN MESON_TAC[]);;

let PUREX448_MOD = prove
 (`!n q. purex448(n,q MOD p_448) = purex448(n,q)`,
  REWRITE_TAC[purex448; GSYM RING_CHAR_SQINTMOD448_FIELD; RING_OF_NUM_MOD]);;

let PUREX448_UNIQUE_IMP = prove
 (`!n q s. s < p_448 /\
           (!(f:(int#int)ring) Q.
                field f /\ ring_char f = p_448 /\
                Q IN group_carrier(curve448x_group f) /\
                montgomery_xmap f Q = ring_of_num f q
                ==> montgomery_xmap f (group_pow (curve448x_group f) Q n) =
                    ring_of_num f s)
           ==> purex448(n,q) = s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PUREX448_UNIQUE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FIELD_SQINTMOD448_FIELD; RING_CHAR_SQINTMOD448_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The final version "rfcx448" includes the prenormalization of n and q as   *)
(* in https://www.rfc-editor.org/rfc/rfc7748, i.e. decodeScalar448 (clear    *)
(* the two low bits and set bit 447 of the 56-byte scalar) and the decoding  *)
(* of the 56-byte u-coordinate, which unlike X25519 does not mask any bits   *)
(* and only implicitly reduces the number modulo p_448.                      *)
(* ------------------------------------------------------------------------- *)

let rfcx448 = define
 `rfcx448(n,q) =
    purex448(2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4),
             q MOD 2 EXP 448)`;;

let RFCX448_PUREX448 = prove
 (`!n q. n IN {2 EXP 447 + 4 * i | i < 2 EXP 445} /\ q < 2 EXP 448
         ==> rfcx448(n,q) = purex448(n,q)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rfcx448] THEN
  AP_TERM_TAC THEN BINOP_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `a + 4 * i = 1 * a + 4 * i`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[SUB_0] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Unlike x25519 on its standard basepoint, the overall function can give    *)
(* zero on the standard basepoint u = 5, for exactly one clamped scalar,     *)
(* namely 4 * n_448, which lies between 2^447 and 2^448.                     *)
(* ------------------------------------------------------------------------- *)

let PUREX448_BASE_EQ_0 = prove
 (`!m. purex448(m,5) = 0 <=> n_448 divides m`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_448`; `m:num`; `5`; `C_448`]
    PUREX448) THEN
  REWRITE_TAC[CURVE448X_CURVE448_GROUP;
              GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448; INTEGER_MOD_RING_CHAR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[montgomery_xmap; C_448; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM]] THEN
  SIMP_TAC[MOD_LT; PUREX448_BOUND] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:int. x = &0`) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&A_448:int`; `&1:int`;
    `group_pow curve448_group C_448 m`]
   MONTGOMERY_XMAP_EQ_0) THEN
  REWRITE_TAC[GSYM curve448_group] THEN
  SIMP_TAC[GROUP_POW; GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
  REWRITE_TAC[REWRITE_RULE[curve448] MONTGOMERY_NONSINGULAR_CURVE448] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(group_pow curve448_group C_448 m = SOME(&0,&0))`
   (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow curve448_group (group_pow curve448_group C_448 m) n_448 = NONE`
    MP_TAC THENL
     [SIMP_TAC[GROUP_POW_POW; GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      SIMP_TAC[GSYM GROUP_POW_POW; GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
      REWRITE_TAC[GSYM GROUP_ELEMENT_ORDER_CURVE448_C448] THEN
      SIMP_TAC[GROUP_POW_ELEMENT_ORDER;
               GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
      REWRITE_TAC[GROUP_POW_ID; CURVE448_GROUP];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`integer_mod_ring p_448`; `&A_448:int`; `&1:int`;
                   `NONE:(int#int)option`; `n_448`]
     GROUP_POW_MONTGOMERY_TORSION) THEN
    REWRITE_TAC[GSYM curve448_group; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[REWRITE_RULE[curve448] MONTGOMERY_NONSINGULAR_CURVE448] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
      REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
      REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[option_DISTINCT];
    SIMP_TAC[GSYM(el 1 (CONJUNCTS CURVE448_GROUP)); GROUP_POW_EQ_ID;
             GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
    REWRITE_TAC[GROUP_ELEMENT_ORDER_CURVE448_C448]]);;

let RFCX448_BASE_EQ_0 = prove
 (`!n. rfcx448(n,5) = 0 <=>
       2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4) = 4 * n_448`,
  GEN_TAC THEN REWRITE_TAC[rfcx448] THEN
  SUBGOAL_THEN `5 MOD 2 EXP 448 = 5` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[PUREX448_BASE_EQ_0]] THEN
  SUBGOAL_THEN `n MOD 4 = n MOD 2 EXP 447 MOD 2 EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_EXP_MIN] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ARITH_RULE `n MOD 2 EXP 447 < 2 EXP 447`) THEN
  SPEC_TAC(`n MOD 2 EXP 447`,`n:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE
   `2 EXP 447 + n - n MOD 2 EXP 2 = 4 * (2 EXP 445 + n DIV 4)`] THEN
  ABBREV_TAC `k = 2 EXP 445 + n DIV 4` THEN
  SUBGOAL_THEN `2 EXP 445 <= k /\ k < 2 EXP 446` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL; ARITH_EQ] THEN
  MP_TAC(SPECL [`n_448`; `4`; `k:num`] (NUMBER_RULE
   `!n a k. coprime(n,a) ==> (n divides a * k <=> n divides k)`)) THEN
  ANTS_TAC THENL [REWRITE_TAC[n_448] THEN CONV_TAC COPRIME_CONV;
                  DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_REFL]] THEN
  REWRITE_TAC[divides; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (ARITH_RULE `j = 0 \/ j = 1 \/ 2 <= j`) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[n_448] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Inputs u = 0, 1 and -1 are the u coordinates of points of order dividing  *)
(* 4 (on curve448 itself or over the quadratic extension, i.e. on the twist) *)
(* so give zero for any scalar that is a multiple of 4, as all clamped ones  *)
(* are. This is the all-zero output case discussed in the RFC.               *)
(* ------------------------------------------------------------------------- *)

let PUREX448_LOW_ORDER = prove
 (`!n q. 4 divides n /\
         (q MOD p_448 = 0 \/ q MOD p_448 = 1 \/ q MOD p_448 = p_448 - 1)
         ==> purex448(n,q) = 0`,
  let lemma = prove
   (`!f (a:A) b x y.
          field f /\ ~(ring_char f = 2) /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          montgomery_nonsingular(f,a,b) /\
          montgomery_curve(f,a,b) (SOME(x,y)) /\
          ring_pow f x 2 = ring_1 f
          ==> montgomery_add(f,a,b) (SOME(x,y)) (SOME(x,y)) =
              SOME(ring_0 f,ring_0 f)`,
    REWRITE_TAC[FIELD_CHAR_NOT2; montgomery_nonsingular; montgomery_curve] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[montgomery_add; LET_DEF; LET_END_DEF] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC PUREX448_UNIQUE_IMP THEN
  CONJ_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:(int#int)ring`; `Q:((int#int)#(int#int))option`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
  SUBGOAL_THEN
   `group_pow (curve448x_group f) Q 4 = NONE:((int#int)#(int#int))option`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GSYM CURVE448X_GROUP; GROUP_POW_ID] THEN
    ASM_SIMP_TAC[CURVE448X_GROUP; montgomery_xmap; RING_OF_NUM_0]] THEN
  SUBGOAL_THEN
   `group_pow (curve448x_group f) Q 2 = NONE \/
    group_pow (curve448x_group f) Q 2 =
    SOME(ring_0 f,ring_0 (f:(int#int)ring))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ARITH_RULE `4 = 2 * 2`] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_CURVE448X_TORSION; ARITH_EVEN] THEN
    ASM_SIMP_TAC[GSYM CURVE448X_GROUP; GROUP_POW_ID]] THEN
  UNDISCH_TAC `Q IN group_carrier (curve448x_group (f:(int#int)ring))` THEN
  UNDISCH_TAC `montgomery_xmap f Q = ring_of_num (f:(int#int)ring) q` THEN
  ONCE_REWRITE_TAC[GSYM RING_OF_NUM_MOD] THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`Q:((int#int)#(int#int))option`,
           `Q:((int#int)#(int#int))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; montgomery_xmap] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM CURVE448X_GROUP; GROUP_POW_ID]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[montgomery_xmap] THEN
  MAP_EVERY X_GEN_TAC [`x:int#int`; `y:int#int`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `montgomery_curve (curve448x f)
                 (SOME (ring_of_num (f:(int#int)ring) (q MOD p_448),y))`
  MP_TAC THENL [ASM_MESON_TAC[CURVE448X_GROUP; IN]; ALL_TAC] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
    check (is_disj o concl)) THEN
  DISCH_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`f:(int#int)ring`; `0`; `y:int#int`]
      SPECIALLY_NONSINGULAR_CURVE448X) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_CURVE448X_TORSION; ARITH_EVEN];
    ALL_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN ASM_SIMP_TAC[GROUP_POW_2; CURVE448X_GROUP] THEN
  REWRITE_TAC[curve448x] THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[RING_OF_NUM; GSYM curve448x] THEN
  ASM_SIMP_TAC[MONTGOMERY_NONSINGULAR_CURVE448X] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]) THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[p_448; CONG] THEN CONV_TAC NUM_REDUCE_CONV);;

let RFCX448_LOW_ORDER = prove
 (`!n q. (q MOD 2 EXP 448) MOD p_448 IN {0, 1, p_448 - 1}
         ==> rfcx448(n,q) = 0`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; rfcx448] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC PUREX448_LOW_ORDER THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `n MOD 4 = n MOD 2 EXP 447 MOD 2 EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_EXP_MIN] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ARITH_RULE `n MOD 2 EXP 447 < 2 EXP 447`) THEN
  SPEC_TAC(`n MOD 2 EXP 447`,`n:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE
   `2 EXP 447 + n - n MOD 2 EXP 2 = 4 * (2 EXP 445 + n DIV 4)`] THEN
  CONV_TAC NUMBER_RULE);;
