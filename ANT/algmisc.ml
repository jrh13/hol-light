(* ========================================================================= *)
(* Generic lemmas used by the algebraic number theory files ANT/, each of    *)
(* which would naturally belong to a core file of HOL Light or to            *)
(* Multivariate/misc.ml (named in its comment): an upper bound for an        *)
(* integer function on a finite set (UPPER_BOUND_FINITE_SET_INT), the        *)
(* integer segment {k | 0 <= k < n} has n elements (HAS_SIZE_INT_SEG_LT),    *)
(* the integer part of an n-th root (NUM_ROOT_FLOOR), the bridge from        *)
(* integer to num divisibility through num_of_int(abs d)                     *)
(* (INT_DIVIDES_NUM_OF_INT_ABS, NUM_OF_INT_ABS_POW; used for the squarefree  *)
(* integers of ANT/quadratic.ml), FORALL_LT_2, the integer powers x zpow n   *)
(* of a real x > 1 as a strictly increasing function of n                    *)
(* (REAL_ZPOW_MONO_LE_EQ, REAL_ZPOW_MONO_LT_EQ, REAL_ZPOW_INJ,               *)
(* REAL_ZPOW_EQ_1_LT, and REAL_ZPOW_LE_1_EQ with its three companions for    *)
(* the comparisons with 1), and finite images through a map that factors     *)
(* another one (FINITE_IMAGE_FACTOR). The general lemmas of the same kind    *)
(* that have homes in library files are there: integer and real sums and     *)
(* products as ring sums and the other ring lemmas in Library/ringtheory.ml, *)
(* isum and iproduct facts in Library/isum.ml and Library/products.ml, the   *)
(* integer forms of the squarefree lemmas in Library/pocklington.ml.         *)
(*                                                                           *)
(* Supplements at the end of the file: lemmas with homes in core files: for  *)
(* sets.ml, images of a set under two maps with the same fibres have the     *)
(* same size (HAS_SIZE_IMAGE_SAME_FIBRES, CARD_IMAGE_EQ_FIBRES), the size of *)
(* a set of dependent pairs (CARD_PRODUCT_DEPENDENT_LE), and finitely many   *)
(* properties that each hold eventually hold eventually together             *)
(* (FINITE_EVENTUALLY_FORALL); for arith.ml, a * n + b <= p EXP n for large  *)
(* n and 2 * n <= p EXP n when 2 <= p (EXP_DOMINATES_LINEAR, TWICE_LE_EXP);  *)
(* for real.ml, REAL_MAX_LMUL_POS; for lists.ml, LIST_OF_SEQ_EQ_ON and       *)
(* SET_OF_LIST_LIST_OF_SEQ; for int.ml, EVEN_INT_DIVIDES_2.                  *)
(*                                                                           *)
(* Further supplements after these: for int.ml, the integer powers of a real *)
(* 0 < x < 1 as a strictly decreasing function of the exponent               *)
(* (REAL_ZPOW_MONO_INV, REAL_ZPOW_MONO_INV_LE_EQ, REAL_ZPOW_MONO_INV_LT_EQ), *)
(* injectivity in the exponent for every positive base other than 1          *)
(* (REAL_ZPOW_INJ_GEN, with REAL_ZPOW_EQ_1 and, for natural powers,          *)
(* REAL_POW_INJ) and the archimedean property of the integer powers          *)
(* (REAL_ARCH_ZPOW, REAL_ARCH_ZPOW_INV); for real.ml, REAL_LE_LMUL_ABS; for  *)
(* sets.ml, a section of a fixed point free involution                       *)
(* (INVOLUTION_SECTION_NOFIXPOINTS); for iterate.ml, ITERATE_DOUBLETON,      *)
(* SUM_DELTA_GEN and SUM_BOUNDED_TAIL; for Multivariate/misc.ml,             *)
(* LOWER_BOUND_FINITE_SET_REAL_POS.                                          *)
(*                                                                           *)
(* Further supplements at the end of the file: for iterate.ml, a sum of      *)
(* natural numbers f x >= 1 is 2 exactly when it has one term, equal to 2,   *)
(* or two terms, both equal to 1 (NSUM_EQ_2).                                *)
(*                                                                           *)
(* Uses: the core of HOL Light only. The needs lines of                      *)
(* Library/ringtheory.ml and Library/products.ml serve the files that load   *)
(* this one (ANT/zlattice.ml uses IPRODUCT_ABS_BOUND of Library/products.ml  *)
(* through them).                                                            *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/products.ml";;

(* ------------------------------------------------------------------------- *)
(* An upper bound for an integer function on a finite set.                   *)
(* ------------------------------------------------------------------------- *)

(* Multivariate/misc.ml, next to UPPER_BOUND_FINITE_SET_REAL.                *)
let UPPER_BOUND_FINITE_SET_INT = prove
 (`!f:A->int s. FINITE s ==> ?a. !x. x IN s ==> f x <= a`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `t:A->bool`] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int` o CONJUNCT1) THEN
  EXISTS_TAC `max ((f:A->int) b) a` THEN CONJ_TAC THENL
   [INT_ARITH_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integers and natural numbers.                                             *)
(* ------------------------------------------------------------------------- *)

(* iterate.ml, after FINITE_INT_SEG.                                         *)
let HAS_SIZE_INT_SEG_LT = prove
 (`!n. {k:int | &0 <= k /\ k < &n} HAS_SIZE n`,
  GEN_TAC THEN
  SUBGOAL_THEN `{k:int | &0 <= k /\ k < &n} = IMAGE int_of_num {m | m < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `k:int` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int k` THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT];
      STRIP_TAC THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT; INT_OF_NUM_EQ] THEN MESON_TAC[]]);;

(* arith.ml (the integer part of the n-th root of N, from num_MAX).          *)
let NUM_ROOT_FLOOR = prove
 (`!n N. ~(n = 0) ==> ?t. t EXP n <= N /\ N < (t + 1) EXP n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\t. t EXP n <= N` num_MAX) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[EXP_ZERO; LE_0];
      EXISTS_TAC `N:num` THEN X_GEN_TAC `t:num` THEN
      MATCH_MP_TAC(ARITH_RULE `t:num <= u ==> u <= N ==> t <= N`) THEN
      MP_TAC(SPECL [`t:num`; `1`; `n:num`] LE_EXP) THEN
      REWRITE_TAC[EXP_1] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `t + 1`)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* int.ml, after INT_DIVIDES_ABS; with NUM_OF_INT_ABS_POW the                *)
(* bridge from integer divisibility to num divisibility used for             *)
(* squarefree integers, squarefree(num_of_int(abs d)).                       *)
let INT_DIVIDES_NUM_OF_INT_ABS = prove
 (`!d n:int. d divides n <=> num_of_int(abs d) divides num_of_int(abs n)`,
  SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_ABS]);;

let NUM_OF_INT_ABS_POW = prove
 (`!x:int n. num_of_int(abs x pow n) = num_of_int(abs x) EXP n`,
  SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS; INT_POW_LE;
           GSYM INT_OF_NUM_POW]);;

(* arith.ml (cf. FORALL_LT_MOD_THM).                                         *)
let FORALL_LT_2 = prove
 (`!P. (!i. i < 2 ==> P i) <=> P 0 /\ P 1`,
  MESON_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`;
            ARITH_RULE `0 < 2 /\ 1 < 2`]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of a real base greater than 1 are strictly increasing in   *)
(* the exponent.                                                             *)
(* ------------------------------------------------------------------------- *)

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_MONO_LE_EQ = prove
 (`!x m n. &1 < x ==> (x zpow m <= x zpow n <=> m <= n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE; INT_NOT_LE] THEN
    ASM_SIMP_TAC[REAL_ZPOW_MONO_LT];
    ASM_SIMP_TAC[REAL_ZPOW_MONO; REAL_LT_IMP_LE]]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_MONO_LT_EQ = prove
 (`!x m n. &1 < x ==> (x zpow m < x zpow n <=> m < n)`,
  SIMP_TAC[GSYM REAL_NOT_LE; GSYM INT_NOT_LE; REAL_ZPOW_MONO_LE_EQ]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_INJ = prove
 (`!x m n. &1 < x ==> (x zpow m = x zpow n <=> m = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; GSYM INT_LE_ANTISYM] THEN
  ASM_SIMP_TAC[REAL_ZPOW_MONO_LE_EQ]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_EQ_1_LT = prove
 (`!x n. &1 < x ==> (x zpow n = &1 <=> n = &0)`,
  MESON_TAC[REAL_ZPOW_INJ; REAL_ZPOW_0]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_LE_1_EQ = prove
 (`!x n. &1 < x ==> (&1 <= x zpow n <=> &0 <= n)`,
  MESON_TAC[REAL_ZPOW_MONO_LE_EQ; REAL_ZPOW_0]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_LT_1_EQ = prove
 (`!x n. &1 < x ==> (&1 < x zpow n <=> &0 < n)`,
  MESON_TAC[REAL_ZPOW_MONO_LT_EQ; REAL_ZPOW_0]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_1_LE_EQ = prove
 (`!x n. &1 < x ==> (x zpow n <= &1 <=> n <= &0)`,
  MESON_TAC[REAL_ZPOW_MONO_LE_EQ; REAL_ZPOW_0]);;

(* int.ml, after REAL_ZPOW_MONO_LT.                                          *)
let REAL_ZPOW_1_LT_EQ = prove
 (`!x n. &1 < x ==> (x zpow n < &1 <=> n < &0)`,
  MESON_TAC[REAL_ZPOW_MONO_LT_EQ; REAL_ZPOW_0]);;

(* ------------------------------------------------------------------------- *)
(* The image of a set under f is finite if its image is finite under a map   *)
(* through which f factors on the set.                                       *)
(* ------------------------------------------------------------------------- *)

(* sets.ml, after FINITE_IMAGE_INJ_GENERAL.                                  *)
let FINITE_IMAGE_FACTOR = prove
 (`!(f:A->B) (r:A->C) s.
        FINITE(IMAGE r s) /\
        (!x y. x IN s /\ y IN s /\ r x = r y ==> f x = f y)
        ==> FINITE(IMAGE f s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) s =
    IMAGE (\z. f(@x. x IN s /\ (r:A->C) x = z)) (IMAGE r s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:A->B) x = h x) ==> IMAGE f s = IMAGE h s`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?y:A. y IN s /\ (r:A->C) y = r x` MP_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[FINITE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas with homes in core files: for sets.ml, images of a set under two   *)
(* maps with the same fibres have the same size (HAS_SIZE_IMAGE_SAME_FIBRES, *)
(* CARD_IMAGE_EQ_FIBRES), the size of a set of dependent pairs               *)
(* (CARD_PRODUCT_DEPENDENT_LE), and finitely many properties that each hold  *)
(* eventually hold eventually together (FINITE_EVENTUALLY_FORALL); for       *)
(* arith.ml, a * n + b <= p EXP n for large n and 2 * n <= p EXP n when 2 <= *)
(* p (EXP_DOMINATES_LINEAR, TWICE_LE_EXP); for real.ml, REAL_MAX_LMUL_POS;   *)
(* for lists.ml, LIST_OF_SEQ_EQ_ON and SET_OF_LIST_LIST_OF_SEQ; for int.ml,  *)
(* EVEN_INT_DIVIDES_2.                                                       *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_IMAGE_SAME_FIBRES = prove
 (`!(f:A->B) (g:A->C) s n.
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y)) /\
        IMAGE g s HAS_SIZE n
        ==> IMAGE f s HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN s ==> (@y. y IN s /\ (g:A->C) y = g x) IN s /\
                     g (@y. y IN s /\ g y = g x) = g x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) s =
    IMAGE (\z. f (@x. x IN s /\ (g:A->C) x = z)) (IMAGE g s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ASM_MESON_TAC[]);;

let CARD_PRODUCT_DEPENDENT_LE = prove
 (`!s:A->bool t:A->B->bool m n.
        FINITE s /\ CARD s <= m /\
        (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n)
        ==> FINITE {(x,y) | x IN s /\ y IN t x} /\
            CARD {(x,y) | x IN s /\ y IN t x} <= m * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(,):A->B->A#B`; `s:A->bool`; `t:A->B->bool`]
      FINITE_PRODUCT_DEPENDENT) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{(x,y) | x IN s /\ y IN t x} =
                UNIONS {IMAGE (\y. (x:A,y:B)) (t x) | x IN s}`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM;
                IN_IMAGE; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(s:A->bool) * n` THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
  MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD((t:A->B->bool) x)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE]);;

let CARD_IMAGE_EQ_FIBRES = prove
 (`!(f:A->B) (g:A->C) s.
     FINITE(IMAGE g s) /\
     (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
     ==> CARD(IMAGE f s) = CARD(IMAGE g s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s =
                IMAGE (\z. f(@x. x IN s /\ (g:A->C) x = z)) (IMAGE g s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s =
        IMAGE g s`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y. y IN s /\ (g:A->C) y = g x` (MP_TAC o SELECT_RULE) THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?z. z IN s /\ (g:A->C) z = g x` (MP_TAC o SELECT_RULE) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?z. z IN s /\ (g:A->C) z = g y` (MP_TAC o SELECT_RULE) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let FINITE_EVENTUALLY_FORALL = prove
 (`!(P:K->num->bool) k.
        FINITE k /\ (!i. i IN k ==> ?n. !m. n <= m ==> P i m)
        ==> ?n. !m. n <= m ==> !i. i IN k ==> P i m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `nn:K->num`) THEN
  MP_TAC(ISPEC `IMAGE (nn:K->num) k` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[LE_TRANS]);;

let EXP_DOMINATES_LINEAR = prove
 (`!p a b. 2 <= p ==> ?N1. !N. N1 <= N ==> a * N + b <= p EXP N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. (k + 4) * (k + 4) <= 2 EXP (k + 4)` ASSUME_TAC THENL
   [INDUCT_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `SUC k + 4 = SUC(k + 4)`] THEN REWRITE_TAC[EXP] THEN
    TRANS_TAC LE_TRANS `2 * (k + 4) * (k + 4)` THEN CONJ_TAC THENL
     [ARITH_TAC;
      UNDISCH_TAC `(k + 4) * (k + 4) <= 2 EXP (k + 4)` THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `a + b + 4` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  TRANS_TAC LE_TRANS `2 EXP N` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[EXP_MONO_LE]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N - 4`) THEN
  SUBGOAL_THEN `N - 4 + 4 = N` SUBST1_TAC THENL
   [UNDISCH_TAC `a + b + 4 <= N` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `(x:num) <= y ==> y <= z ==> x <= z`) THEN
  TRANS_TAC LE_TRANS `(a + b) * (N:num)` THEN CONJ_TAC THENL
   [REWRITE_TAC[RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(b:num) = b * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN UNDISCH_TAC `a + b + 4 <= N` THEN
    ARITH_TAC;
    REWRITE_TAC[LE_MULT_RCANCEL] THEN UNDISCH_TAC `a + b + 4 <= N` THEN
    ARITH_TAC]);;

let TWICE_LE_EXP = prove
 (`!p n. 2 <= p ==> 2 * n <= p EXP n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[EXP; MULT_CLAUSES; LE_0] THEN
  SUBGOAL_THEN `2 * p EXP n <= p * p EXP n` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `2 <= p` THEN ASM_REWRITE_TAC[EXP] THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let REAL_MAX_LMUL_POS = prove
 (`!(c:real) (u:real) (v:real). &0 <= c ==> max (c * u) (c * v) = c * max u v`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `(u:real) <= v \/ v <= u`)
    THENL
   [SUBGOAL_THEN `max (u:real) v = v /\ c * u <= c * v` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `max (u:real) v = u /\ c * v <= c * u` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

let LIST_OF_SEQ_EQ_ON = prove
 (`!(f:num->A) g n.
        (!i. i < n ==> f i = g i) ==> list_of_seq f n = list_of_seq g n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[list_of_seq] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let SET_OF_LIST_LIST_OF_SEQ = prove
 (`!(f:num->A) n. set_of_list (list_of_seq f n) = {f i | i | i < n}`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; SET_OF_LIST_APPEND; set_of_list] THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
              LT] THEN
  MESON_TAC[]);;

let EVEN_INT_DIVIDES_2 = prove
 (`!n. EVEN n <=> (&2:int) divides &n`,
  GEN_TAC THEN REWRITE_TAC[EVEN_EXISTS; int_divides] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    EXISTS_TAC `&m:int` THEN REWRITE_TAC[INT_OF_NUM_MUL];
    DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
    EXISTS_TAC `num_of_int x` THEN
    SUBGOAL_THEN `&0 <= x:int` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* Further lemmas with homes in core files or in Multivariate/misc.ml (named *)
(* in the comments): the integer powers of a real base below 1, the          *)
(* archimedean property of integer powers, a bound with abs, a section of an *)
(* involution, iterate over a set of two elements, SUM_DELTA with a term     *)
(* that depends on the index, small tails of bounded sums, a positive lower  *)
(* bound on a finite set.                                                    *)
(* ------------------------------------------------------------------------- *)

(* int.ml, after REAL_ZPOW_MONO_LT: the companion of REAL_ZPOW_MONO for a    *)
(* base at most 1 (cf. REAL_POW_MONO_INV of real.ml).                        *)
let REAL_ZPOW_MONO_INV = prove
 (`!x m n. &0 < x /\ x <= &1 /\ n <= m ==> x zpow m <= x zpow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inv(x:real)`; `--(m:int)`; `--(n:int)`] REAL_ZPOW_MONO) THEN
  ASM_SIMP_TAC[REAL_INV_1_LE; INT_LE_NEG2] THEN
  REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]);;

(* int.ml, after REAL_ZPOW_MONO_LT: for a base between 0 and 1 the integer   *)
(* powers are strictly decreasing in the exponent.                           *)
let REAL_ZPOW_MONO_INV_LE_EQ = prove
 (`!x m n. &0 < x /\ x < &1 ==> (x zpow m <= x zpow n <=> n <= m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inv(x:real)`; `--(m:int)`; `--(n:int)`]
    REAL_ZPOW_MONO_LE_EQ) THEN
  ASM_SIMP_TAC[REAL_INV_1_LT; INT_LE_NEG2] THEN
  REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]);;

let REAL_ZPOW_MONO_INV_LT_EQ = prove
 (`!x m n. &0 < x /\ x < &1 ==> (x zpow m < x zpow n <=> n < m)`,
  SIMP_TAC[GSYM REAL_NOT_LE; GSYM INT_NOT_LE; REAL_ZPOW_MONO_INV_LE_EQ]);;

(* int.ml, after REAL_ZPOW_MONO_LT: the integer powers of a positive real    *)
(* other than 1 are pairwise different (cf. RPOW_INJ of                      *)
(* Multivariate/transcendentals.ml).                                         *)
let REAL_ZPOW_INJ_GEN = prove
 (`!x m n. &0 < x ==> (x zpow m = x zpow n <=> x = &1 \/ m = n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(x:real) = &1` THEN
  ASM_REWRITE_TAC[REAL_ZPOW_ONE] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
   `~((x:real) = &1) ==> x < &1 \/ &1 < x`)) THEN
  ASM_SIMP_TAC[REAL_ZPOW_INJ] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN INT_ARITH_TAC);;

(* int.ml, after REAL_ZPOW_INJ_GEN: the integer powers that are 1.           *)
let REAL_ZPOW_EQ_1 = prove
 (`!x n. &0 < x ==> (x zpow n = &1 <=> x = &1 \/ n = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `n:int`; `&0:int`] REAL_ZPOW_INJ_GEN) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0]);;

(* int.ml, after REAL_ZPOW_INJ_GEN: the natural powers of a positive real    *)
(* other than 1 are pairwise different.                                      *)
let REAL_POW_INJ = prove
 (`!(x:real) m n. &0 < x ==> (x pow m = x pow n <=> x = &1 \/ m = n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `&m:int`; `&n:int`] REAL_ZPOW_INJ_GEN) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NUM; INT_OF_NUM_EQ]);;

(* int.ml, after REAL_ZPOW_MONO_LT: the integer powers of a positive real    *)
(* other than 1 are unbounded above and come arbitrarily close to 0 (cf.     *)
(* REAL_ARCH_POW and REAL_ARCH_POW_INV of real.ml).                          *)
let REAL_ARCH_ZPOW = prove
 (`!x y. &0 < x /\ ~(x = &1) ==> ?n. y < x zpow n`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
   `~((x:real) = &1) ==> x < &1 \/ &1 < x`)) THENL
   [MP_TAC(ISPECL [`inv(x:real)`; `y:real`] REAL_ARCH_POW) THEN
    ASM_SIMP_TAC[REAL_INV_1_LT] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `--(&k:int)` THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_POW];
    MP_TAC(ISPECL [`x:real`; `y:real`] REAL_ARCH_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `&k:int` THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NUM]]);;

let REAL_ARCH_ZPOW_INV = prove
 (`!x y. ~(x = &1) /\ &0 < y ==> ?n. x zpow n < y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
   `~((x:real) = &1) ==> x < &1 \/ &1 < x`)) THENL
   [MP_TAC(ISPECL [`x:real`; `y:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `&k:int` THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NUM];
    MP_TAC(ISPECL [`inv(x:real)`; `y:real`] REAL_ARCH_POW_INV) THEN
    ASM_SIMP_TAC[REAL_INV_LT_1] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `--(&k:int)` THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_POW]]);;

(* real.ml, after REAL_LE_LMUL: the bound abs x * z for the product of x     *)
(* and a factor between 0 and z.                                             *)
let REAL_LE_LMUL_ABS = prove
 (`!(x:real) y z. &0 <= y /\ y <= z ==> x * y <= abs x * z`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs(x:real) * y` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_RMUL; REAL_ABS_POS; REAL_ABS_LE]);;

(* sets.ml, after INVOLUTION_EVEN_NOFIXPOINTS: a fixed point free involution *)
(* of a set has a section, a subset that contains exactly one of x and f x   *)
(* (no finiteness; f x need not be in the set).                              *)
let INVOLUTION_SECTION_NOFIXPOINTS = prove
 (`!(f:A->A) s.
        (!x. x IN s ==> ~(f x = x) /\ f(f x) = x)
        ==> ?t. t SUBSET s /\ !x. x IN s ==> (f x IN t <=> ~(x IN t))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{x:A | x IN s /\ (f x IN s ==> (@y. y = x \/ y = f x) = x)}` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(@y:A. y = f x \/ y = x) = (@y. y = x \/ y = f x)`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `\y:A. y = x \/ y = f x` SELECT_AX) THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* iterate.ml, after ITERATE_SING: an iterated operation over a set of two   *)
(* elements.                                                                 *)
let ITERATE_DOUBLETON = prove
 (`!op. monoidal op
        ==> !(f:A->B) a b.
                iterate op {a,b} f = if a = b then f a else op (f a) (f b)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INSERT_INSERT; ITERATE_SING];
    ASM_SIMP_TAC[ITERATE_CLAUSES; FINITE_SING; IN_SING; ITERATE_SING]]);;

(* iterate.ml, after SUM_DELTA: the term at the point may depend on the      *)
(* index (cf. ISUM_DELTA_GEN of Library/isum.ml).                            *)
let SUM_DELTA_GEN = prove
 (`!s (f:A->real) a.
        sum s (\x. if x = a then f x else &0) = if a IN s then f a else &0`,
  REWRITE_TAC[sum; GSYM NEUTRAL_REAL_ADD] THEN
  SIMP_TAC[ITERATE_DELTA; MONOIDAL_REAL_ADD]);;

(* iterate.ml: if the sums of f over the finite subsets of s are bounded     *)
(* above, then for every e > 0 the sums over the finite subsets of s that    *)
(* avoid a suitable finite subset are below e.                               *)
let SUM_BOUNDED_TAIL = prove
 (`!(s:A->bool) (f:A->real) b.
        (!t. FINITE t /\ t SUBSET s ==> sum t f <= b)
        ==> !e. &0 < e
                ==> ?t. FINITE t /\ t SUBSET s /\
                        !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                            ==> sum u f < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `{sum t (f:A->real) | FINITE t /\ t SUBSET s}` SUP) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET];
      EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `l = sup {sum t (f:A->real) | FINITE t /\ t SUBSET s}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `(l:real) - e`)) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(l:real) <= l - e <=> ~(&0 < e)`] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(t:A->bool) UNION u`) THEN
  ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET; SUM_UNION] THEN
  ASM_REAL_ARITH_TAC);;

(* Multivariate/misc.ml, next to LOWER_BOUND_FINITE_SET_REAL: a positive     *)
(* real function on a finite set has a positive lower bound.                 *)
let LOWER_BOUND_FINITE_SET_REAL_POS = prove
 (`!(f:A->real) s.
        FINITE s /\ (!x. x IN s ==> &0 < f x)
        ==> ?a. &0 < a /\ !x. x IN s ==> a <= f x`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1:real` THEN REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `t:A->bool`] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC(CONJUNCT1 th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min ((f:A->real) b) a` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A lemma with its home in the core file iterate.ml: a sum of natural       *)
(* numbers f x >= 1 is 2 exactly when it has one term, equal to 2, or two    *)
(* terms, both equal to 1 (NSUM_EQ_2).                                       *)
(* ------------------------------------------------------------------------- *)

(* iterate.ml, with the lemmas on nsum.                                      *)
let NSUM_EQ_2 = prove
 (`!(f:A->num) s.
        (!x. x IN s ==> 1 <= f x)
        ==> (nsum s f = 2 <=>
             (?a. s = {a} /\ f a = 2) \/
             (?a b. ~(a = b) /\ s = {a,b} /\ f a = 1 /\ f b = 1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[NSUM_SING];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      CONV_TAC NUM_REDUCE_CONV]] THEN
  ASM_CASES_TAC `FINITE(s:A->bool)` THENL
   [DISCH_TAC;
    REWRITE_TAC[nsum; iterate] THEN
    SUBGOAL_THEN `support (+) (f:A->num) s = s` SUBST1_TAC THENL
     [REWRITE_TAC[support; NEUTRAL_ADD; EXTENSION; IN_ELIM_THM] THEN
      ASM_MESON_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
      ASM_REWRITE_TAC[NEUTRAL_ADD] THEN CONV_TAC NUM_REDUCE_CONV]] THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [UNDISCH_TAC `nsum (s:A->bool) f = 2` THEN
    ASM_REWRITE_TAC[NSUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`f:A->num`; `s:A->bool`; `a:A`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `s DELETE (a:A) = {}` THENL
   [DISJ1_TAC THEN EXISTS_TAC `a:A` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(f:A->num) a + nsum (s DELETE a) f = 2` THEN
    ASM_REWRITE_TAC[NSUM_CLAUSES; ADD_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`f:A->num`; `s DELETE (a:A)`; `b:A`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= (f:A->num) a /\ 1 <= f b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `(s DELETE a) DELETE (b:A) = {}` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(s DELETE a) DELETE (b:A)`; `f:A->num`]
      NSUM_POS_LT_ALL) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; NOT_IMP] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `1 <= n ==> 0 < n`]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
  UNDISCH_TAC
   `(f:A->num) b + nsum ((s DELETE a) DELETE b) f = nsum (s DELETE a) f` THEN
  ASM_REWRITE_TAC[NSUM_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[]; ASM SET_TAC[]; ASM_ARITH_TAC; ASM_ARITH_TAC]);;
