(* ========================================================================= *)
(* The Polya-Vinogradov inequality.                                          *)
(*                                                                           *)
(* For a nonprincipal Dirichlet character c mod d the sums of c over every   *)
(* interval m..n are O(sqrt(d) log d):                                       *)
(*   POLYA_VINOGRADOV_PRIMITIVE  for c primitive mod q > 1,                  *)
(*       |sum_{m <= k <= n} c(k)| <= sqrt(q) (1 + log q);                    *)
(*   POLYA_VINOGRADOV  for every nonprincipal c mod d,                       *)
(*       |sum_{m <= k <= n} c(k)| <= 2 sqrt(d) (1 + log d).                  *)
(*                                                                           *)
(* Method.  For c primitive, tau c(k) = sum_{a < q} cnj(c a) e(a k / q)      *)
(* with tau the Gauss sum of cnj c (GAUSS_SUM_SEPARABLE) and |tau| = sqrt q  *)
(* (GAUSS_SUM_NORM).  Summing over k leaves geometric sums of e(a / q),      *)
(* which are at most 2 / |1 - e(a / q)| (NORM_VSUM_GP_UNIT), and             *)
(*   |1 - e(u)| = 2 sin(pi u) >= 4 u (1 - u)   (0 <= u <= 1)                 *)
(* by Jordan's inequality sin(pi u) >= 2 u on [0,1/2] (SIN_PI_JORDAN, from   *)
(* the concavity of sin on [0,pi]).  So each is at most                      *)
(* (q / 2) (1 / a + 1 / (q - a)) (NORM_VSUM_EXPI_RATIONAL), and the sum of   *)
(* these over 0 < a < q is q times a harmonic sum, at most q (1 + log q).    *)
(* The sums are taken over k = 1..N of c(k + s), with a shift s              *)
(* (POLYA_VINOGRADOV_PRIMITIVE_SHIFT); a sum over an interval m..n is of     *)
(* this form by periodicity.                                                 *)
(*                                                                           *)
(* A nonprincipal c mod d agrees on the numbers coprime to d with a          *)
(* primitive character c1 mod r, r | d, r > 1 (PRIMITIVE_CHARACTER_EXISTS).  *)
(* With d = r t this says c(k) = c1(k) sum_{e | t, e | k} mu(e), so the sum  *)
(* of c over m..n is sum_{e | t} mu(e) c1(e) S(e), where S(e) is a sum of    *)
(* c1 over an interval (MULTIPLES_IN_NUMSEG).  There are at most 2 sqrt t    *)
(* divisors e of t (CARD_DIVISORS_LE_SQRT), and sqrt t sqrt r = sqrt d.      *)
(* ========================================================================= *)

needs "Sieve/gauss.ml";;
needs "Sieve/largesieve.ml";;

prioritize_num(); prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Jordan's inequality, and the distance from e(u) to 1.                     *)
(* ------------------------------------------------------------------------- *)

let SIN_PI_JORDAN = prove
 (`!u. &0 <= u /\ u <= &1 / &2 ==> &2 * u <= sin(pi * u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. --(sin x)) real_convex_on real_interval[&0,pi]`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\x. --(sin x)`; `\x. --(cos x)`; `\x:real. sin x`;
      `real_interval[&0,pi]`] REAL_CONVEX_ON_SECOND_DERIVATIVE) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:real` (fun th ->
          MP_TAC(SPEC `&0` th) THEN MP_TAC(SPEC `pi` th))) THEN
        MP_TAC PI_POS THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SIN_POS_PI_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[real_convex_on; IN_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o SPECL [`pi / &2`; `&0`; `&2 * u`; `&1 - &2 * u`]) THEN
  REWRITE_TAC[SIN_PI2; SIN_0; REAL_MUL_RZERO; REAL_ADD_RID; REAL_NEG_0] THEN
  SUBGOAL_THEN `(&2 * u) * pi / &2 = pi * u` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC);;

let NORM_ONE_SUB_EXPI_JORDAN = prove
 (`!u. &0 <= u /\ u <= &1
       ==> &4 * u * (&1 - u) <= norm(Cx(&1) - expi u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_ONE_SUB_EXPI] THEN
  ASM_CASES_TAC `u <= &1 / &2` THENL
   [MP_TAC(SPEC `u:real` SIN_PI_JORDAN) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= u * u` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    MP_TAC(SPEC `&1 - u` SIN_PI_JORDAN) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sin(pi * (&1 - u)) = sin(pi * u)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_MUL_RID; SIN_SUB; SIN_PI;
                  COS_PI] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 - u) * (&1 - u)` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Geometric sums of e(a / q), and the harmonic sum that bounds them.        *)
(* ------------------------------------------------------------------------- *)

let NORM_VSUM_EXPI_RATIONAL = prove
 (`!q a N. 0 < a /\ a < q
           ==> norm(vsum(1..N) (\k. expi(&a * &k / &q))) <=
               &q / &2 * (inv(&a) + inv(&q - &a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &a /\ &a < &q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &a / &q /\ &a / &q < &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ;
                 REAL_ARITH `&0 < a /\ a < q ==> &0 < q`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. expi(&a * &k / &q) = expi(&a / &q) pow k`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM EXPI_NUM_MUL] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 / norm(Cx(&1) - expi(&a / &q))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NORM_VSUM_GP_UNIT THEN REWRITE_TAC[NORM_EXPI; EXPI_EQ_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      REAL_ABS_INTEGER_LEMMA)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 / (&4 * &a / &q * (&1 - &a / &q))` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM real_div] THEN
      MATCH_MP_TAC NORM_ONE_SUB_EXPI_JORDAN THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&a < &q` THEN UNDISCH_TAC `&0 < &a` THEN
    CONV_TAC REAL_FIELD]);;

let SUM_INV_REFLECT_LE_LOG = prove
 (`!q. 1 <= q
       ==> sum(1..q-1) (\k. inv(&k) + inv(&q - &k)) <= &2 * (&1 + log(&q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_ADD_NUMSEG] THEN
  SUBGOAL_THEN
   `sum(1..q-1) (\k. inv(&q - &k)) = sum(1..q-1) (\k. inv(&k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\a:num. q - a` THEN EXISTS_TAC `\a:num. q - a` THEN
    REWRITE_TAC[IN_NUMSEG] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `q = 1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LOG_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `q - 1` HARMONIC_LE_LOG) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&(q - 1)`; `&q`] LOG_MONO_LE_IMP) THEN
  REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Primitive characters.                                                     *)
(* ------------------------------------------------------------------------- *)

let POLYA_VINOGRADOV_PRIMITIVE_SHIFT = prove
 (`!q c s N. primitive_character q c /\ 1 < q
             ==> norm(vsum(1..N) (\k. c(k + s))) <=
                 sqrt(&q) * (&1 + log(&q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character q c /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[primitive_character]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `gs = gauss_sum q (\n. cnj(c n)) 1` THEN
  SUBGOAL_THEN
   `!n. gs * c n = vsum {a | a < q} (\a. cnj(c a) * expi(&a * &n / &q))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`q:num`; `\n:num. cnj(c n)`; `n:num`]
      GAUSS_SUM_SEPARABLE) THEN
    ASM_SIMP_TAC[PRIMITIVE_CHARACTER_CNJ] THEN REWRITE_TAC[CNJ_CNJ] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[gauss_sum] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(gs:complex) = sqrt(&q)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `\n:num. cnj(c n)`] GAUSS_SUM_NORM) THEN
    ASM_SIMP_TAC[PRIMITIVE_CHARACTER_CNJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[POW_2_SQRT_ABS; REAL_ABS_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(gs:complex) * norm(vsum(1..N) (\k. c(k + s):complex)) <=
    &q * (&1 + log(&q))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\k a. cnj(c a) * expi(&a * &(k + s) / &q)`;
      `1..N`; `{a:num | a < q}`] VSUM_SWAP) THEN
    REWRITE_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {a | a < q}
          (\a. if a = 0 then &0
               else &q / &2 * (inv(&a) + inv(&q - &a)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `a:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `(c:num->complex) 0 = Cx(&0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_0;
                        ARITH_RULE `1 < q ==> ~(q = 1)`];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; NORM_0; REAL_LE_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!k. expi(&a * &(k + s) / &q) =
            expi(&a * &k / &q) * expi(&a * &s / &q)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [GEN_TAC THEN REWRITE_TAC[GSYM EXPI_ADD; GSYM REAL_OF_NUM_ADD] THEN
        AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING `a * b * c = (a * c) * b`] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; NORM_EXPI;
                  REAL_MUL_RID] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE];
        MATCH_MP_TAC NORM_VSUM_EXPI_RATIONAL THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NUMSEG_LT] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
    REWRITE_TAC[REAL_ADD_LID; ADD_CLAUSES] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(1..q-1) (\k. &q / &2 * (inv(&k) + inv(&q - &k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(SPEC `q:num` SUM_INV_REFLECT_LE_LOG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&q / &2` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (ONCE_REWRITE_RULE[CONJ_SYM] REAL_LE_LMUL))) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `sqrt(&q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_POS]);;

let POLYA_VINOGRADOV_PRIMITIVE = prove
 (`!q c m n. primitive_character q c /\ 1 < q
             ==> norm(vsum(m..n) c) <= sqrt(&q) * (&1 + log(&q))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n:num < m` THENL
   [ASM_SIMP_TAC[VSUM_TRIV_NUMSEG; NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character q c` ASSUME_TAC THENL
   [ASM_MESON_TAC[primitive_character]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(m..n) (c:num->complex) =
    vsum(1..(n - m) + 1) (\k. c(k + (m + q - 1)))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC POLYA_VINOGRADOV_PRIMITIVE_SHIFT THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`c:num->complex`; `m:num`; `n:num`] VSUM_OFFSET_0) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`1`; `\k. (c:num->complex)(k + (m + q - 1))`; `0`; `n - m:num`]
   VSUM_OFFSET) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i + 1) + m + q - 1 = (i + m) + q` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC]]);;

(* ------------------------------------------------------------------------- *)
(* The number of divisors, and the multiples of e in an interval.            *)
(* ------------------------------------------------------------------------- *)

let CARD_DIVISORS_LE_SQRT = prove
 (`!n. ~(n = 0) ==> &(CARD {e | e divides n}) <= &2 * sqrt(&n)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A = {e | e divides (n:num) /\ e * e <= n}` THEN
  SUBGOAL_THEN `A SUBSET {e | 1 <= e /\ &e <= sqrt(&n)}` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= e <=> ~(e = 0)`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_ZERO];
      MATCH_MP_TAC REAL_LE_RSQRT THEN
      ASM_REWRITE_TAC[REAL_POW_2; REAL_OF_NUM_MUL; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(A:num->bool) /\ &(CARD A) <= sqrt(&n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e | 1 <= e /\ &e <= sqrt(&n)}` THEN
      ASM_REWRITE_TAC[FINITE_NUM_RANGE_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD {e | 1 <= e /\ &e <= sqrt(&n)})` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[FINITE_NUM_RANGE_LE];
      MATCH_MP_TAC CARD_NUM_LE_REAL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(A UNION IMAGE (\e. n DIV e) A))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(e:num) * e <= n` THENL
     [DISJ1_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(SPECL [`n:num`; `e:num`] DIVISOR_REFLECT) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `f = n DIV e` THEN STRIP_TAC THEN
    EXISTS_TAC `f:num` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((e:num) * e <= n)` THEN
    UNDISCH_TAC `(e:num) * f = n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(A:num->bool)) + &(CARD A)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(A:num->bool) + CARD(IMAGE (\e. n DIV e) A)` THEN
    ASM_SIMP_TAC[CARD_UNION_LE; FINITE_IMAGE; LE_ADD_LCANCEL;
                 CARD_IMAGE_LE];
    ASM_REAL_ARITH_TAC]);;

let MULTIPLES_IN_NUMSEG = prove
 (`!e m n. ~(e = 0)
           ==> ?a b. {k | k IN m..n /\ e divides k} =
                     IMAGE (\j. e * j) (a..b)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(m + e - 1) DIV e`; `n DIV e`] THEN
  SUBGOAL_THEN `!j. (m + e - 1) DIV e <= j <=> m <= e * j` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`e:num`; `m + e - 1`; `j + 1`] LE_RDIV_EQ) THEN
    ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
    ABBREV_TAC `t = (m + e - 1) DIV e` THEN
    UNDISCH_TAC `~(e = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN ASM_SIMP_TAC[LE_RDIV_EQ] THEN
  REWRITE_TAC[divides] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nonprincipal characters.                                                  *)
(* ------------------------------------------------------------------------- *)

let POLYA_VINOGRADOV = prove
 (`!d c m n. dirichlet_character d c /\ ~(c = chi_0 d)
             ==> norm(vsum(m..n) c) <= &2 * sqrt(&d) * (&1 + log(&d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(d = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`] PRIMITIVE_CHARACTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `c':num->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dirichlet_character r c'` ASSUME_TAC THENL
   [ASM_MESON_TAC[primitive_character]; ALL_TAC] THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `1 < r` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(r = 0) /\ ~(r = 1) ==> 1 < r`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(c = chi_0 d)` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; chi_0] THEN
    X_GEN_TAC `k:num` THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_1];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]];
    ALL_TAC] THEN
  UNDISCH_TAC `(r:num) divides d` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(t = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(r * 0 = 0)` THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (c:num->complex) k =
        c' k * vsum {e | e divides t}
                    (\e. if e divides k then Cx(mobius e) else Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN ASM_CASES_TAC `coprime(k:num,r)` THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `(c':num->complex) k = Cx(&0) /\ (c:num->complex) k = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_RMUL]] THEN
    SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,r)` THEN
      REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    SUBGOAL_THEN
     `{e | e IN {e | e divides (t:num)} /\ e divides k} =
      {e | e divides gcd(t,k)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; DIVIDES_GCD]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_CX] THEN
    SUBGOAL_THEN `1 <= gcd(t,k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; GCD_ZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REWRITE_RULE[ETA_AX] DIVISORSUM_MOBIUS] THEN
    REWRITE_TAC[GSYM COPRIME_GCD] THEN
    ASM_CASES_TAC `coprime(t:num,k)` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[COPRIME_RMUL; COPRIME_SYM; COMPLEX_MUL_RID];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_RMUL; COPRIME_SYM;
                    COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  ABBREV_TAC `B = sqrt(&r) * (&1 + log(&r))` THEN
  SUBGOAL_THEN `!a b. norm(vsum(a..b) (c':num->complex)) <= B`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC POLYA_VINOGRADOV_PRIMITIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(vsum(m..n) (c:num->complex)) <= &(CARD {e:num | e divides t}) * B`
  MP_TAC THENL
   [SUBGOAL_THEN
     `vsum(m..n) (c:num->complex) =
      vsum(m..n)
       (\k. c' k * vsum {e | e divides t}
                        (\e. if e divides k then Cx(mobius e) else Cx(&0)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS] THEN
    MP_TAC(ISPECL
     [`\k e. (c':num->complex) k *
             (if e divides k then Cx(mobius e) else Cx(&0))`;
      `m..n`; `{e:num | e divides t}`] VSUM_SWAP) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_DIVISORS] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {e:num | e divides t} (\e. B)` THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[SUM_CONST; FINITE_DIVISORS; REAL_LE_REFL]] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum(m..n)
        (\k. (c':num->complex) k *
             (if e divides k then Cx(mobius e) else Cx(&0))) =
      vsum {k | k IN m..n /\ e divides k} (\k. Cx(mobius e) * c' k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    MP_TAC(SPECL [`e:num`; `m:num`; `n:num`] MULTIPLES_IN_NUMSEG) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` SUBST1_TAC)) THEN
    MP_TAC(ISPECL
     [`\j:num. e * j`; `\k. Cx(mobius e) * (c':num->complex) k`; `a..b`]
     VSUM_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN `!j. (c':num->complex)(e * j) = c' e * c' j`
     (fun th -> REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS; REAL_ABS_MOBIUS] THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * sqrt(&t)) * B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[CARD_DIVISORS_LE_SQRT];
    ALL_TAC] THEN
  EXPAND_TAC "B" THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; SQRT_MUL] THEN
  REWRITE_TAC[REAL_ARITH
   `(&2 * st) * sr * x <= &2 * (sr * st) * y <=>
    (&2 * sr * st) * x <= (&2 * sr * st) * y`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    SIMP_TAC[SQRT_POS_LE; REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `r = r * 1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;
