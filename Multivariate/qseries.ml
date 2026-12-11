(* ========================================================================= *)
(* Series and products in q = exp(2 pi i w): the partial fractions of the    *)
(* cotangent and the Lipschitz summation formula, Lambert series, and        *)
(* Euler's function, the infinite product of 1 - q^n.                        *)
(* ========================================================================= *)

needs "Library/multiplicative.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/family_sums.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Partial fractions of the complex cotangent, its expansion in powers of    *)
(* exp(2 pi i w) on the upper half-plane, and the Lipschitz summation        *)
(* formula.                                                                  *)
(*                                                                           *)
(* There is no constant for the complex cotangent: it is written             *)
(* ccos z / csin z. A sum over all integers n is written as the term for     *)
(* n = 0 plus the series over n >= 1 of the paired terms for n and -n. In    *)
(* the summaries below q = exp(2 pi i w).                                    *)
(*                                                                           *)
(* Main results:                                                             *)
(*   CSIN_PRODUCT_UNIFORM: the partial products of Euler's sine product      *)
(*     (CSIN_PRODUCT) converge uniformly on bounded sets                     *)
(*   CCOT_PARTIAL_FRACTIONS: where sin z is nonzero,                         *)
(*     cot z = 1/z + sum_{m >= 1} 2 z / (z^2 - (pi m)^2)                     *)
(*   CCOT_PI_PARTIAL_FRACTIONS: for w not an integer (CSIN_PI_EQ_0),         *)
(*     pi cot(pi w) = 1/w + sum_{n >= 1} (1/(w + n) + 1/(w - n))             *)
(*   CCOT_PI_CEXP: for w not an integer,                                     *)
(*     pi cot(pi w) = -pi i (1 + 2 q / (1 - q));                             *)
(*     CCOT_PI_UPPER_HALFPLANE: the same for Im w > 0, where |q| < 1         *)
(*     (NORM_CEXP_2PII_LT_1; NORM_CEXP_2PII: |q| = exp(-2 pi Im w)), and     *)
(*     CCOT_PI_UPPER_HALFPLANE_SERIES: then                                  *)
(*     sum_{n >= 1} q^n = (i cot(pi w) - 1) / 2                              *)
(*   SUMMABLE_POW_MUL_GP: the series of n^k z^n converges for |z| < 1;       *)
(*     HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP: its sum has derivative      *)
(*     sum n^(k+1) z^(n-1); HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP: for  *)
(*     Im w > 0 the derivative of sum n^k q^n in w is 2 pi i sum n^(k+1) q^n *)
(*   SUMMABLE_INV_POW_SHIFT_PAIR: the series of (w + n)^-k + (w - n)^-k      *)
(*     over n >= 1 converges for k >= 1; SUMMABLE_NORM_INV_POW_SHIFT: both   *)
(*     halves converge absolutely for k >= 2 (with bounds uniform for w in   *)
(*     a disc: NORM_INV_POW_SHIFT_PAIR_LE, NORM_INV_POW_SHIFT_LE)            *)
(*   HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT: for w not an integer, the  *)
(*     derivative of sum_{n in Z} (w + n)^-k is                              *)
(*     -k sum_{n in Z} (w + n)^-(k+1) (k >= 1; trivially true for k = 0)     *)
(*   LIPSCHITZ_FORMULA: for k >= 2 and Im w > 0,                             *)
(*     sum_{n in Z} (w + n)^-k =                                             *)
(*     (-2 pi i)^k / (k - 1)! sum_{m >= 1} m^(k-1) q^m                       *)
(*   INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS: for w not an integer,              *)
(*     sum_{n in Z} (w + n)^-2 = pi^2 / sin^2(pi w)                          *)
(*   CCOT_PI_SYMMETRIC_SUMS, LIPSCHITZ_FORMULA_FAMILY_SUMS,                  *)
(*     INV_CSIN_PI_POW_2_FAMILY_SUMS: the same sums over all integers n,     *)
(*     the cotangent in symmetric order ("symmetric_sums") and the higher    *)
(*     powers as sums of summable families ("family_sums",                   *)
(*     FAMILY_SUMMABLE_INV_POW_SHIFT), in the sense of                       *)
(*     Multivariate/family_sums.ml                                           *)
(*   CCOT_PI_SYMMETRIC_SUMS_LINEAR, FAMILY_SUMMABLE_INV_POW_LINEAR,          *)
(*     FAMILY_SUM_INV_POW_LINEAR_INVERSION: the sums over n of 1 / (n z + w) *)
(*     and of (n z + w)^-k, and the effect of z |-> -1/z on the latter;      *)
(*     SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE: the differences                   *)
(*     1 / (w + n) - 1 / (w + n + 1) add up to 0 in symmetric order          *)
(*                                                                           *)
(* Method. The factors of the sine product differ from 1 by at most a        *)
(* multiple of m^-2, uniformly on bounded sets, so the partial products      *)
(* converge uniformly there (NORM_CPRODUCT_SUB_1_LE, PRODUCT_ADD_1_LE_EXP).  *)
(* Hence their derivatives converge to the cosine                            *)
(* (HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE), and dividing by the partial    *)
(* products gives the cotangent as the limit of their logarithmic            *)
(* derivatives (HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG), which are the partial  *)
(* sums of the partial fraction series. The expansion in powers of q is the  *)
(* geometric series. The paired terms (w + n)^-k + (w - n)^-k are dominated  *)
(* by a multiple of n^-2 locally uniformly in w, so the two-sided sums can   *)
(* be differentiated termwise (SERIES_AND_DERIVATIVE_COMPARISON_LOCAL). The  *)
(* Lipschitz formula follows by induction on k: both sides are               *)
(* differentiated, and two functions that agree on an open set have the      *)
(* same derivative there (COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN).            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The partial products of the sine product (CSIN_PRODUCT) converge          *)
(* uniformly on bounded sets.                                                *)
(* ------------------------------------------------------------------------- *)

let CSIN_PRODUCT_UNIFORM = prove
 (`!s e. bounded s /\ &0 < e
         ==> eventually
              (\n. !z. z IN s
                       ==> norm(z * cproduct(1..n)
                                     (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
                                csin z) < e)
              sequentially`,
  let lemma1 = prove
   (`!r z m. norm z <= r /\ 1 <= m
             ==> norm(--((z / Cx(pi * &m)) pow 2)) <=
                 (r / pi) pow 2 * inv(&m pow 2)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[NORM_NEG; COMPLEX_NORM_POW; COMPLEX_NORM_DIV;
                COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `&0 < pi * &m` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = (x:real)`] THEN
    REWRITE_TAC[GSYM REAL_POW_INV; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; PI_POS]) in
  let lemma2 = prove
   (`!r z k. FINITE k /\ (!m. m IN k ==> 1 <= m) /\ norm z <= r
             ==> norm(cproduct k (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
                      Cx(&1)) <=
                 exp(sum k (\m. (r / pi) pow 2 * inv(&m pow 2))) - &1`,
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `Cx(&1) - w = Cx(&1) + --w`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_SUB_1_LE o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `y <= z ==> x <= y - &1 ==> x <= (z:real) - &1`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product k (\m. &1 + (r / pi) pow 2 * inv(&m pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `--((z / Cx(pi * &m)) pow 2)` NORM_POS_LE) THEN
      MP_TAC(SPECL [`r:real`; `z:complex`; `m:num`] lemma1) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC PRODUCT_ADD_1_LE_EXP THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> -- &1 <= (x:real)`) THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_INV_EQ;
               REAL_POS]]) in
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BOUNDED_POS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b = \m. (r / pi) pow 2 * inv(&m pow 2)` THEN
  SUBGOAL_THEN `!m. &0 <= (b:num->real) m` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_2; REAL_LE_SQUARE; REAL_LE_INV_EQ;
             REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_summable (from 1) b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = real_infsum (from 1) b` THEN
  SUBGOAL_THEN `!n. sum(1..n) b <= c` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN
    SUBGOAL_THEN `1..n = from 1 INTER (0..n)` SUBST1_TAC THENL
     [REWRITE_TAC[FROM_INTER_NUMSEG]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = r * exp c` THEN
  SUBGOAL_THEN `&0 < (d:real)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE_CAUCHY]) THEN
  DISCH_THEN(MP_TAC o SPEC `min (inv(&2)) (e / (&4 * d))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `norm(z:complex) <= r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x <= e / &2 ==> x < (e:real)`) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\p. z * cproduct(1..p) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
        z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[CSIN_PRODUCT; LIM_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  SIMP_TAC[NUMSEG_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; CPRODUCT_UNION;
           FINITE_NUMSEG; DISJOINT_NUMSEG; ARITH_RULE `n < n + 1`] THEN
  REWRITE_TAC[COMPLEX_RING `z * p * q - z * p = z * p * (q - Cx(&1))`] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ABBREV_TAC `t = sum(n+1..n+q) b` THEN
  SUBGOAL_THEN `&0 <= t /\ t < min (inv(&2)) (e / (&4 * d))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`n + 1`; `n + q:num`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[FROM_INTER_NUMSEG_GEN] THEN
      REWRITE_TAC[ARITH_RULE `~(n + 1 < 1)`] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x < d ==> (x:real) < d`) THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `r * exp c * (&2 * t)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[NORM_POS_LE; REAL_LE_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(sum(1..n) b)` THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`r:real`; `z:complex`; `1..n`] lemma2) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(a:complex) = &1
        ==> norm(p - a) <= x - &1 ==> norm p <= x`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp t - &1` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "t" THEN EXPAND_TAC "b" THEN
        MATCH_MP_TAC lemma2 THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC;
        MP_TAC(SPEC `t:real` REAL_EXP_BOUND_LEMMA) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(d * &2) * (e / (&4 * d))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of a finite product, and the partial fraction  *)
(* expansion of the cotangent as the limit of the logarithmic derivatives    *)
(* of the partial products of the sine product.                              *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG = prove
 (`!f:A->complex->complex g s z.
        FINITE s /\
        (!i. i IN s ==> (f i has_complex_derivative f i z * g i) (at z))
        ==> ((\z. cproduct s (\i. f i z)) has_complex_derivative
             cproduct s (\i. f i z) * vsum s g) (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES; FORALL_IN_INSERT] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; HAS_COMPLEX_DERIVATIVE_CONST;
              NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(f:A->complex->complex) a`; `(f:A->complex->complex) a z * g a`;
    `\z. cproduct s (\i. (f:A->complex->complex) i z)`;
    `cproduct s (\i. (f:A->complex->complex) i z) * vsum s g`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (h has_complex_derivative d) net
               ==> (h has_complex_derivative d') net`) THEN
  CONV_TAC COMPLEX_RING);;

let CCOT_PARTIAL_FRACTIONS = prove
 (`!z. ~(csin z = Cx(&0))
       ==> ((\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)) sums
            (ccos z / csin z - inv z)) (from 1)`,
  let lemma1 = prove
   (`!z m. ~(csin z = Cx(&0)) /\ 1 <= m
           ==> ~(Cx(pi * &m) = Cx(&0)) /\
               ~(z = Cx(&0)) /\
               ~(Cx(&1) - (z / Cx(pi * &m)) pow 2 = Cx(&0)) /\
               ~(z pow 2 - Cx(pi * &m) pow 2 = Cx(&0))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CSIN_EQ_0; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~(z = Cx(&0)) /\ ~(z = Cx(pi * &m)) /\ ~(z = --Cx(pi * &m))`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `&0:real`) THEN
        REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_LZERO];
        FIRST_X_ASSUM(MP_TAC o SPEC `&m:real`) THEN
        REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_SYM];
        FIRST_X_ASSUM(MP_TAC o SPEC `--(&m):real`) THEN
        SIMP_TAC[INTEGER_CLOSED; GSYM CX_NEG; REAL_MUL_LNEG] THEN
        REWRITE_TAC[REAL_MUL_SYM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(pi * &m) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ] THEN
      ASM_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD]) in
  let lemma2 = prove
   (`!n z. ~(csin z = Cx(&0))
           ==> ((\z. z * cproduct(1..n)
                           (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2))
                has_complex_derivative
                (z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)) *
                (inv z +
                 vsum(1..n)
                  (\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)))) (at z)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\m z. Cx(&1) - (z / Cx(pi * &m)) pow 2`;
      `\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)`;
      `1..n`; `z:complex`] HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`z:complex`; `m:num`] lemma1) THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`Cx(pi * &m)`,`c:complex`) THEN GEN_TAC THEN STRIP_TAC THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      MAP_EVERY UNDISCH_TAC
       [`~(z pow 2 - c pow 2 = Cx(&0))`; `~(c = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJ
     (ISPEC `at(z:complex)` HAS_COMPLEX_DERIVATIVE_ID)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (h has_complex_derivative d) net
                 ==> (h has_complex_derivative d') net`) THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(z = Cx(&0))
      ==> z * p * s + Cx(&1) * p = (z * p) * (inv z + s)`) THEN
    ASM_MESON_TAC[lemma1; LE_REFL]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {w | ~(csin w = Cx(&0))}` ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `{w | ~(csin w = a)} = {w | csin w IN (:complex) DELETE a}`] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[CONTINUOUS_AT_CSIN; OPEN_DELETE; OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n z. z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)`;
    `\n z. (z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)) *
           (inv z +
            vsum(1..n) (\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)))`;
    `csin`; `{w | ~(csin w = Cx(&0))}`]
   HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_ACCEPT_TAC lemma2; ALL_TAC] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:complex` o
      GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC CSIN_PRODUCT_UNIFORM THEN
    ASM_REWRITE_TAC[BOUNDED_CBALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':complex->complex`
   (MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g':complex->complex) z = ccos z` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`csin`; `z:complex`] THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CSIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] LIM_COMPLEX_DIV)) THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (SPEC `z:complex` CSIN_PRODUCT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C CONJ (ISPECL [`sequentially`; `inv z:complex`]
    LIM_CONST)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_SUB) THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(a = Cx(&0)) ==> (a * (i + v)) / a - i = v`) THEN
  SIMP_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG] THEN
  ASM_MESON_TAC[lemma1; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent of pi w: its poles are the integers, and its partial        *)
(* fraction expansion is the sum of 1 / (w + n) over all integers n, taken   *)
(* symmetrically.                                                            *)
(* ------------------------------------------------------------------------- *)

let CSIN_PI_EQ_0 = prove
 (`!w. csin(Cx pi * w) = Cx(&0) <=> ?n. integer n /\ w = Cx n`,
  GEN_TAC THEN REWRITE_TAC[CSIN_EQ_0; CX_MUL] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN CONV_TAC COMPLEX_FIELD);;

let OPEN_COMPLEX_NONINTEGERS = prove
 (`open {z | ~(?n. integer n /\ z = Cx n)}`,
  REWRITE_TAC[GSYM CSIN_PI_EQ_0] THEN
  REWRITE_TAC[SET_RULE
   `{z | ~(csin(Cx pi * z) = a)} =
    {z | csin(Cx pi * z) IN (:complex) DELETE a}`] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[OPEN_DELETE; OPEN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
  EXISTS_TAC `ccos(Cx pi * z) * Cx pi` THEN COMPLEX_DIFF_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CCOT_PI_PARTIAL_FRACTIONS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv(w + Cx(&n)) + inv(w - Cx(&n))) sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w)) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx pi = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; PI_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(w = Cx(&0)) /\
    !n. ~(w + Cx(&n) = Cx(&0)) /\ ~(w - Cx(&n) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [CSIN_PI_EQ_0]) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0:real`) THEN
      REWRITE_TAC[INTEGER_CLOSED];
      X_GEN_TAC `n:num` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `--(&n):real`) THEN
        SIMP_TAC[INTEGER_CLOSED; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        FIRST_X_ASSUM(MP_TAC o SPEC `&n:real`) THEN
        REWRITE_TAC[INTEGER_CLOSED] THEN CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx pi` o MATCH_MP SERIES_COMPLEX_LMUL o
    MATCH_MP CCOT_PARTIAL_FRACTIONS) THEN
  SUBGOAL_THEN
   `Cx pi * (ccos(Cx pi * w) / csin(Cx pi * w) - inv(Cx pi * w)) =
    Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(w = Cx(&0))`; `~(Cx pi = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM; CX_MUL] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  UNDISCH_TAC `~(Cx pi = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The cotangent of pi w as a rational function of exp(2 pi i w), and on     *)
(* the upper half-plane as a series in powers of exp(2 pi i w).              *)
(* ------------------------------------------------------------------------- *)

let CCOT_PI_CEXP = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) =
           --(Cx pi * ii) *
           (Cx(&1) +
            Cx(&2) * cexp(Cx(&2) * Cx pi * ii * w) /
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * w) = cexp(ii * Cx pi * w) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_2; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ccos; csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * Cx pi * w` CEXP_NZ) THEN
  SPEC_TAC(`cexp(ii * Cx pi * w)`,`u:complex`) THEN GEN_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

let NORM_CEXP_2PII_LT_1 = prove
 (`!w. norm(cexp(Cx(&2) * Cx pi * ii * w)) < &1 <=> &0 < Im w`,
  GEN_TAC THEN REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * --y < &0 <=> &0 < pi * y`] THEN
  SIMP_TAC[REAL_LT_MUL_EQ; PI_POS]);;

let NORM_CEXP_2PII = prove
 (`!w. norm(cexp(Cx(&2) * Cx pi * ii * w)) = exp(--(&2 * pi * Im w))`,
  GEN_TAC THEN REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let CCOT_PI_UPPER_HALFPLANE = prove
 (`!w. &0 < Im w
       ==> Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) =
           --(Cx pi * ii) *
           (Cx(&1) +
            Cx(&2) * cexp(Cx(&2) * Cx pi * ii * w) /
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CCOT_PI_CEXP THEN
  REWRITE_TAC[CSIN_PI_EQ_0] THEN STRIP_TAC THEN
  UNDISCH_TAC `&0 < Im w` THEN ASM_REWRITE_TAC[IM_CX; REAL_LT_REFL]);;

let CCOT_PI_UPPER_HALFPLANE_SERIES = prove
 (`!w. &0 < Im w
       ==> ((\n. cexp(Cx(&2) * Cx pi * ii * w) pow n) sums
            (ii * ccos(Cx pi * w) / csin(Cx pi * w) - Cx(&1)) / Cx(&2))
           (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `cexp(Cx(&2) * Cx pi * ii * w)`] SUMS_GP) THEN
  ASM_REWRITE_TAC[NORM_CEXP_2PII_LT_1; COMPLEX_POW_1] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CCOT_PI_UPPER_HALFPLANE) THEN
  SPEC_TAC(`ccos(Cx pi * w) / csin(Cx pi * w)`,`x:complex`) THEN
  SPEC_TAC(`cexp(Cx(&2) * Cx pi * ii * w) /
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w))`,`y:complex`) THEN
  REPEAT GEN_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The power series with coefficients n^k in the unit disc, and its          *)
(* derivative: in z, and in w for z = exp(2 pi i w) on the upper half-plane. *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_POW_MUL_GP = prove
 (`!s k z. norm z < &1 ==> summable s (\n. Cx(&n) pow k * z pow n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[complex_pow; COMPLEX_MUL_LID; SUMMABLE_GP]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `r = (norm(z:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(z:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:num->bool`; `\n. Cx(&n) pow k`; `r:real`]
    POWER_SERIES_AND_DERIVATIVE_0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` (MP_TAC o SPEC `z:complex`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[summable] THEN DISCH_TAC THEN
  EXISTS_TAC `z * (g':complex->complex) z` THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    MATCH_MP (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`)) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC COMPLEX_RING);;

let HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP = prove
 (`!s k z. norm z < &1
           ==> ((\z. infsum s (\n. Cx(&n) pow k * z pow n))
                has_complex_derivative
                infsum s (\n. Cx(&n) pow (k + 1) * z pow (n - 1))) (at z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = (norm(z:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(z:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:num->bool`; `\n. Cx(&n) pow k`; `r:real`]
    POWER_SERIES_AND_DERIVATIVE_0) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUMMABLE_POW_MUL_GP THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `r - norm(z:complex)`] THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `dist(u:complex,z) < r - norm z` THEN
      CONV_TAC NORM_ARITH;
      SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `infsum s (\n. Cx(&n) pow (k + 1) * z pow (n - 1)) = g' z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    ASM_REWRITE_TAC[GSYM ADD1; complex_pow; GSYM COMPLEX_MUL_ASSOC]]);;

let HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP = prove
 (`!s k w.
        &0 < Im w
        ==> ((\w. infsum s
                   (\n. Cx(&n) pow k * cexp(Cx(&2) * Cx pi * ii * w) pow n))
             has_complex_derivative
             Cx(&2) * Cx pi * ii *
             infsum s
              (\n. Cx(&n) pow (k + 1) * cexp(Cx(&2) * Cx pi * ii * w) pow n))
            (at w)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = cexp(Cx(&2) * Cx pi * ii * w)` THEN
  SUBGOAL_THEN `norm(q:complex) < &1 /\ ~(q = Cx(&0))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_REWRITE_TAC[NORM_CEXP_2PII_LT_1; CEXP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. cexp(Cx(&2) * Cx pi * ii * w)`;
    `\z. infsum s (\n. Cx(&n) pow k * z pow n)`;
    `Cx(&2) * Cx pi * ii * q`;
    `infsum s (\n. Cx(&n) pow (k + 1) * q pow (n - 1))`;
    `w:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "q" THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (h has_complex_derivative d) net
               ==> (h has_complex_derivative d') net`) THEN
  SUBGOAL_THEN
   `infsum s (\n. Cx(&n) pow (k + 1) * q pow (n - 1)) =
    inv q * infsum s (\n. Cx(&n) pow (k + 1) * q pow n)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(SPECL [`s:num->bool`; `k + 1`; `q:complex`]
      SUMMABLE_POW_MUL_GP) THEN
    ASM_REWRITE_TAC[GSYM SUMS_INFSUM] THEN
    DISCH_THEN(MP_TAC o SPEC `inv q:complex` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[GSYM ADD1; complex_pow; COMPLEX_MUL_LZERO;
                      COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o
      MATCH_MP (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`)) THEN
    REWRITE_TAC[SUC_SUB1; complex_pow] THEN
    UNDISCH_TAC `~(q = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    UNDISCH_TAC `~(q = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The sum of (w + n)^-k over all integers n, for k >= 1: bounds for the     *)
(* terms that are uniform for w in a disc, convergence of the series of      *)
(* paired terms, absolute convergence for k >= 2, and termwise               *)
(* differentiation.                                                          *)
(* ------------------------------------------------------------------------- *)

let NORM_INV_POW_SHIFT_LE = prove
 (`!k r w n. 2 <= k /\ norm w <= r /\ &2 * r + &2 <= &n
             ==> norm(inv((w + Cx(&n)) pow k)) <= &4 / &n pow 2 /\
                 norm(inv((w - Cx(&n)) pow k)) <= &4 / &n pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 <= (&n:real) /\
    &n / &2 <= norm(w + Cx(&n)) /\ &n / &2 <= norm(w - Cx(&n))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `norm(Cx(&n)) = &n` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`norm(w:complex) <= r`; `&2 * (r:real) + &2 <= &n`] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:complex. &n / &2 <= norm a
                ==> norm(inv(a pow k)) <= &4 / &n pow 2`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv((&n / &2) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&n / &2) pow k` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_POW_DIV; REAL_INV_DIV] THEN
    REWRITE_TAC[real_div] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_LE_REFL]]);;

let NORM_INV_POW_SHIFT_PAIR_LE = prove
 (`!k r w n. 1 <= k /\ norm w <= r /\ &2 * r + &2 <= &n
             ==> norm(inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)) <=
                 (&8 * r + &8) / &n pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (r:real) /\ &2 <= (&n:real)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`k:num`; `r:real`; `w:complex`; `n:num`]
      NORM_INV_POW_SHIFT_LE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 <= k <=> 1 <= k /\ ~(k = 1)`] THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC(NORM_ARITH
     `&8 * t <= c
      ==> norm(x:complex) <= &4 * t /\ norm(y:complex) <= &4 * t
          ==> norm(x + y) <= c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POW_2; REAL_LE_SQUARE] THEN
    ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[COMPLEX_POW_1] THEN
  SUBGOAL_THEN
   `&n / &2 <= norm(w + Cx(&n)) /\ &n / &2 <= norm(w - Cx(&n))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `norm(Cx(&n)) = &n` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`norm(w:complex) <= r`; `&2 * (r:real) + &2 <= &n`] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w + Cx(&n) = Cx(&0)) /\ ~(w - Cx(&n) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(w + Cx(&n)) + inv(w - Cx(&n)) =
    Cx(&2) * w * inv(w + Cx(&n)) * inv(w - Cx(&n))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(w + Cx(&n) = Cx(&0))`; `~(w - Cx(&n) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * r * inv(&n / &2) * inv(&n / &2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_INV_DIV; REAL_POW_2; real_div; REAL_INV_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x * y * y /\ &0 <= y * y
      ==> &2 * x * (&2 * y) * &2 * y <= (&8 * (x:real) + &8) * y * y`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POS]]);;

let SUMMABLE_INV_POW_SHIFT_PAIR = prove
 (`!k w. 1 <= k
         ==> summable (from 1)
              (\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. (&8 * norm(w:complex) + &8) / &n pow 2` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUMMABLE; real_div] THEN
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
    MP_TAC(SPEC `&2 * norm(w:complex) + &2` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN STRIP_TAC THEN
    MATCH_MP_TAC NORM_INV_POW_SHIFT_PAIR_LE THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

let SUMMABLE_NORM_INV_POW_SHIFT = prove
 (`!k w. 2 <= k
         ==> summable (from 1) (\n. lift(norm(inv((w + Cx(&n)) pow k)))) /\
             summable (from 1) (\n. lift(norm(inv((w - Cx(&n)) pow k))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. &4 / &n pow 2` THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_NORM] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[GSYM REAL_SUMMABLE; real_div] THEN
     MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
     MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
     ALL_TAC]) THEN
  MP_TAC(SPEC `&2 * norm(w:complex) + &2` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `norm(w:complex)`; `w:complex`; `n:num`]
    NORM_INV_POW_SHIFT_LE) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

let HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT = prove
 (`!k w. ~(?n. integer n /\ w = Cx n)
         ==> ((\w. inv(w pow k) +
                   infsum (from 1)
                    (\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)))
              has_complex_derivative
              --Cx(&k) *
              (inv(w pow (k + 1)) +
               infsum (from 1)
                (\n. inv((w + Cx(&n)) pow (k + 1)) +
                     inv((w - Cx(&n)) pow (k + 1))))) (at w)`,
  let lemma = prove
   (`!k c z. ~(z + c = Cx(&0))
             ==> ((\z. inv((z + c) pow k)) has_complex_derivative
                  --Cx(&k) * inv((z + c) pow (k + 1))) (at z)`,
    REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
    ABBREV_TAC `u:complex = z + c` THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LZERO; COMPLEX_NEG_0; COMPLEX_DIV_1;
                COMPLEX_MUL_LID; COMPLEX_POW_ONE] THEN
    TRY(CONV_TAC COMPLEX_RING THEN NO_TAC) THEN
    REWRITE_TAC[SUC_SUB1; ARITH_RULE `SUC m + 1 = SUC(SUC m)`;
                complex_pow] THEN
    SUBGOAL_THEN `~(u pow n = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(u = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD) in
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[complex_pow; COMPLEX_NEG_0; COMPLEX_MUL_LZERO;
                    HAS_COMPLEX_DERIVATIVE_CONST];
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP
     (ARITH_RULE `~(k = 0) ==> 1 <= k`))] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[COMPLEX_ADD_RID]
     (SPECL [`k:num`; `Cx(&0)`; `w:complex`] lemma)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&0:real` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n w. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)`;
    `\n w. --Cx(&k) *
           (inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1)))`;
    `{w | ~(?n. integer n /\ w = Cx n)}`; `from 1`]
   SERIES_AND_DERIVATIVE_COMPARISON_LOCAL) THEN
  REWRITE_TAC[OPEN_COMPLEX_NONINTEGERS; IN_ELIM_THM; IN_FROM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `x:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
      REWRITE_TAC[complex_sub] THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
      UNDISCH_TAC `~(?n. integer n /\ x = Cx n)` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THENL
       [EXISTS_TAC `--(&n):real`; EXISTS_TAC `&n:real`] THEN
      SIMP_TAC[INTEGER_CLOSED; CX_NEG] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`&1:real`; `\n. (&8 * (norm(x:complex) + &1) + &8) / &n pow 2`] THEN
      MP_TAC(SPEC `&2 * (norm(x:complex) + &1) + &2` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE; real_div] THEN
        MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
        MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
        MAP_EVERY X_GEN_TAC [`n:num`; `y:complex`] THEN STRIP_TAC THEN
        MATCH_MP_TAC NORM_INV_POW_SHIFT_PAIR_LE THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `y IN ball(x:complex,&1)` THEN
          REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH;
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_LE]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`g:complex->complex`; `{w | ~(?n. integer n /\ w = Cx n)}`] THEN
  ASM_REWRITE_TAC[OPEN_COMPLEX_NONINTEGERS; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `--Cx(&k) *
      infsum (from 1)
       (\n. inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1))) =
      g' w`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. --Cx(&k) *
           (inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1)))`;
      `from 1`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Lipschitz summation formula, and the sum for k = 2 in closed form     *)
(* away from the integers.                                                   *)
(* ------------------------------------------------------------------------- *)

let LIPSCHITZ_FORMULA = prove
 (`!k w. 2 <= k /\ &0 < Im w
         ==> ((\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)) sums
              ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
               infsum (from 1)
                (\m. Cx(&m) pow (k - 1) *
                     cexp(Cx(&2) * Cx pi * ii * w) pow m) -
               inv(w pow k))) (from 1)`,
  let lemma = prove
   (`!m w. &0 < Im w
           ==> inv(w pow (SUC m)) +
               infsum (from 1)
                (\n. inv((w + Cx(&n)) pow (SUC m)) +
                     inv((w - Cx(&n)) pow (SUC m))) =
               (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
               (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
               infsum (from 1)
                (\n. Cx(&n) pow m * cexp(Cx(&2) * Cx pi * ii * w) pow n)`,
    INDUCT_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `~(?n. integer n /\ w = Cx n)` ASSUME_TAC THENL
      [STRIP_TAC THEN UNDISCH_TAC `&0 < Im w` THEN
       ASM_REWRITE_TAC[IM_CX; REAL_LT_REFL];
       ALL_TAC]) THENL
     [REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; COMPLEX_MUL_LID; FACT;
                  COMPLEX_DIV_1] THEN
      FIRST_ASSUM(ASSUME_TAC o
        GEN_REWRITE_RULE RAND_CONV [GSYM CSIN_PI_EQ_0]) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
        MATCH_MP CCOT_PI_PARTIAL_FRACTIONS) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
        MATCH_MP CCOT_PI_UPPER_HALFPLANE_SERIES) THEN
      SPEC_TAC(`ccos(Cx pi * w) / csin(Cx pi * w)`,`x:complex`) THEN
      GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[NOT_SUC; COMPLEX_ADD_LID] THEN
    MP_TAC(SPECL [`SUC m`; `w:complex`]
      HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC(SUC m)`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN)) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\w. (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
           (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
           infsum (from 1)
            (\n. Cx(&n) pow m * cexp(Cx(&2) * Cx pi * ii * w) pow n)`;
      `Cx(&0) +
       (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
       Cx(&2) * Cx pi * ii *
       infsum (from 1)
        (\n. Cx(&n) pow (SUC m) * cexp(Cx(&2) * Cx pi * ii * w) pow n)`;
      `{w | &0 < Im w}`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM;
                    REWRITE_RULE[real_gt] OPEN_HALFSPACE_IM_GT] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      MP_TAC(SPECL [`from 1`; `m:num`; `w:complex`]
        HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP) THEN
      ASM_REWRITE_TAC[GSYM ADD1];
      ALL_TAC] THEN
    REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
     [complex_pow] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) /\ ~(b = Cx(&0))
      ==> --a * x = Cx(&0) + c / b * Cx(&2) * p * ii * q
          ==> x = (--(Cx(&2) * p * ii) * c) / (a * b) * q`) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; NOT_SUC; FACT_NZ]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. k = SUC m /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`m:num`; `w:complex`] lemma) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID; SUC_SUB1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`; SUMS_INFSUM] THEN
  MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC);;

let INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv((w + Cx(&n)) pow 2) + inv((w - Cx(&n)) pow 2)) sums
            (Cx pi pow 2 / csin(Cx pi * w) pow 2 - inv(w pow 2))) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [CSIN_PI_EQ_0]) THEN
  MP_TAC(SPECL [`1`; `w:complex`]
    HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\w. Cx pi * ccos(Cx pi * w) / csin(Cx pi * w)`;
    `--(Cx pi pow 2 / csin(Cx pi * w) pow 2)`;
    `{w | ~(?n. integer n /\ w = Cx n)}`]) THEN
  ASM_REWRITE_TAC[OPEN_COMPLEX_NONINTEGERS; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `Cx pi * w` CSIN_CIRCLE) THEN
    UNDISCH_TAC `~(csin(Cx pi * w) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:complex` THEN REWRITE_TAC[GSYM CSIN_PI_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
      MATCH_MP CCOT_PI_PARTIAL_FRACTIONS) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
   `--Cx(&1) * (a + b) = --c ==> c - a = b`)) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
  MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two-sided forms: sums over all integers n. The partial fractions of the   *)
(* cotangent converge in symmetric order only, those of the higher powers    *)
(* are summable families.                                                    *)
(* ------------------------------------------------------------------------- *)

let CCOT_PI_SYMMETRIC_SUMS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv(w + Cx(real_of_int n))) symmetric_sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w))) (:int)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; GSYM complex_sub] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_RID; CCOT_PI_PARTIAL_FRACTIONS]);;

let FAMILY_SUMMABLE_INV_POW_SHIFT = prove
 (`!k w. 2 <= k
         ==> family_summable (:int) (\n. inv((w + Cx(real_of_int n)) pow k))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISPECL [`f:int->complex`; `1`; `1`]
    FAMILY_SUMMABLE_INT] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; GSYM complex_sub] THEN
  ASM_SIMP_TAC[SUMMABLE_NORM_INV_POW_SHIFT]);;

let INV_CSIN_PI_POW_2_FAMILY_SUMS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv((w + Cx(real_of_int n)) pow 2)) family_sums
            (Cx pi pow 2 / csin(Cx pi * w) pow 2)) (:int)`,
  GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[FAMILY_SUMS_SYMMETRIC_SUMS_EQ; FAMILY_SUMMABLE_INV_POW_SHIFT;
           LE_REFL] THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; GSYM complex_sub] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_RID; INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS]);;

let LIPSCHITZ_FORMULA_FAMILY_SUMS = prove
 (`!k w. 2 <= k /\ &0 < Im w
         ==> ((\n. inv((w + Cx(real_of_int n)) pow k)) family_sums
              ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
               infsum (from 1)
                 (\m. Cx(&m) pow (k - 1) *
                      cexp(Cx(&2) * Cx pi * ii * w) pow m))) (:int)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SYMMETRIC_SUMS_EQ;
               FAMILY_SUMMABLE_INV_POW_SHIFT] THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; GSYM complex_sub] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_RID; LIPSCHITZ_FORMULA]);;

(* ------------------------------------------------------------------------- *)
(* More two-sided sums: the sum of the (w + n)^-k at -w; the differences 1 / *)
(* (w + n) - 1 / (w + n + 1) telescope to 0 in symmetric order; the sums     *)
(* over n of 1 / (n z + w) and of (n z + w)^-k, for z not 0, and the effect  *)
(* of z |-> -1/z on them.                                                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_INV_POW_SHIFT_NEG = prove
 (`!k w l. ((\n. inv((w + Cx(real_of_int n)) pow k)) family_sums l) (:int)
           ==> ((\n. inv((--w + Cx(real_of_int n)) pow k)) family_sums
                (--Cx(&1)) pow k * l) (:int)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`(--):int->int`; `(:int)`;
    `\n. inv((w + Cx(real_of_int n)) pow k)`; `l:complex`]
   FAMILY_SUMS_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:int` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `--i:int` THEN INT_ARITH_TAC; INT_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_THEN(MP_TAC o SPEC `(--Cx(&1)) pow k` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; o_THM; int_neg_th; CX_NEG] THEN X_GEN_TAC `n:int` THEN
  SUBST1_TAC(COMPLEX_RING
   `--w + Cx(real_of_int n) = --Cx(&1) * (w + --Cx(real_of_int n))`) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV;
              COMPLEX_INV_NEG; COMPLEX_INV_1]);;

let SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE = prove
 (`!w. ((\n. inv(w + Cx(real_of_int n)) - inv(w + Cx(real_of_int(n + &1))))
        symmetric_sums Cx(&0)) (:int)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\n:int. inv(w + Cx(real_of_int n))`; `Cx(&0)`]
    SYMMETRIC_SUMS_TELESCOPE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_neg_th; int_add_th; int_of_num_th; CX_NEG; CX_ADD] THEN
  SUBGOAL_THEN `Cx(&0) = --Cx(&0) - Cx(&0)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\n. inv(w + --Cx(&n))) = (\n. --inv(Cx(&n) + --w))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM COMPLEX_INV_NEG] THEN GEN_TAC THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC LIM_NEG THEN REWRITE_TAC[LIM_INV_N_OFFSET]];
    SUBGOAL_THEN
     `(\n. inv(w + Cx(&n) + Cx(&1))) = (\n. inv(Cx(&n) + (w + Cx(&1))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[LIM_INV_N_OFFSET]]]);;

let SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED = prove
 (`!w. ((\n. inv((w + Cx(real_of_int n)) pow 2) -
             (inv(w + Cx(real_of_int n)) - inv(w + Cx(real_of_int(n + &1)))))
        symmetric_sums
        family_sum (:int) (\n. inv((w + Cx(real_of_int n)) pow 2))) (:int)`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_SUB_RZERO] THEN
  MATCH_MP_TAC SYMMETRIC_SUMS_SUB THEN
  REWRITE_TAC[SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE] THEN
  MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
  REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_INV_POW_SHIFT THEN REWRITE_TAC[LE_REFL]);;

let CCOT_PI_SYMMETRIC_SUMS_LINEAR = prove
 (`!z w. ~(z = Cx(&0)) /\ ~(csin(Cx pi * w / z) = Cx(&0))
         ==> ((\n. inv(Cx(real_of_int n) * z + w)) symmetric_sums
              (Cx pi / z * ccos(Cx pi * w / z) / csin(Cx pi * w / z)))
             (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `inv z:complex` o
    MATCH_MP SYMMETRIC_SUMS_COMPLEX_LMUL o
    MATCH_MP CCOT_PI_SYMMETRIC_SUMS) THEN
  SUBGOAL_THEN
   `Cx pi / z * ccos(Cx pi * w / z) / csin(Cx pi * w / z) =
    inv z * Cx pi * ccos(Cx pi * w / z) / csin(Cx pi * w / z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SYMMETRIC_SUMS_EQ) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_INV_MUL] THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let FAMILY_SUMMABLE_INV_POW_LINEAR = prove
 (`!k z w. 2 <= k /\ ~(z = Cx(&0))
           ==> family_summable (:int)
                 (\n. inv((Cx(real_of_int n) * z + w) pow k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `w / z:complex`] FAMILY_SUMMABLE_INV_POW_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(z pow k)` o
    MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMMABLE_EQ) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_INV_MUL; GSYM COMPLEX_POW_MUL] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let FAMILY_SUM_INV_POW_LINEAR_INVERSION = prove
 (`!k z c. 2 <= k /\ ~(z = Cx(&0))
           ==> family_sum (:int)
                 (\d. inv((Cx(real_of_int c) * --inv z + Cx(real_of_int d))
                          pow k)) =
               z pow k *
               family_sum (:int)
                 (\d. inv((Cx(real_of_int d) * z + Cx(real_of_int(--c)))
                          pow k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `z:complex`; `Cx(real_of_int(--c))`]
    FAMILY_SUMMABLE_INV_POW_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o SPEC `z pow k` o
    MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN
  SUBGOAL_THEN
   `Cx(real_of_int c) * --inv z + Cx(real_of_int d) =
    (Cx(real_of_int d) * z + --Cx(real_of_int c)) * inv z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; COMPLEX_POW_INV;
              COMPLEX_INV_INV] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Lambert series.                                                           *)
(*                                                                           *)
(* For norm q < 1 and coefficients a(m), m >= 1, such that the series of the *)
(* norm(a(m) q^m) converges, the Lambert series                              *)
(*                                                                           *)
(*   sum_{m >= 1} a(m) q^m / (1 - q^m)                                       *)
(*                                                                           *)
(* converges. It is equal to the power series in which the coefficient of    *)
(* q^n is the sum of the a(d) over the divisors d of n                       *)
(* (LAMBERT_SERIES_DIVISORS), and to the sum over c >= 1 of the power series *)
(* sum_{m >= 1} a(m) (q^c)^m (LAMBERT_SERIES_POWERS): all three are the sum  *)
(* of the summable family a(m) q^(m c) over the pairs (m,c) of positive      *)
(* integers, grouped by m, by the product m c, and by c                      *)
(* (LAMBERT_FAMILY_SUMMABLE, LAMBERT_SERIES_SUMS).                           *)
(*                                                                           *)
(* For a(m) = m^k the coefficients are the divisor power sums                *)
(* divisor_sum k n of Library/multiplicative.ml                              *)
(* (LAMBERT_SERIES_DIVISOR_SUM, LAMBERT_SERIES_DIVISOR_SUM_POWERS,           *)
(* SUMMABLE_DIVISOR_SUM_MUL_POW), as in the expansions of the Eisenstein     *)
(* series. LAMBERT_SERIES_SUMS_EQ evaluates a Lambert series from the sums   *)
(* of its coefficients over divisors: for the Moebius function the sum is q  *)
(* (LAMBERT_SERIES_MOBIUS), and for Euler's totient function it is           *)
(* q / (1 - q)^2 (LAMBERT_SERIES_PHI, with SUMS_NUM_MUL_GP for the series of *)
(* n z^n).                                                                   *)
(*                                                                           *)
(* Lambert series with a second sequence of coefficients                     *)
(* (LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS,                               *)
(* LAMBERT_SERIES_DIRICHLET_CONVOLUTION): for norm q < 1, coefficients a(m)  *)
(* with absolutely convergent power series and a bounded sequence b(c), the  *)
(* sum over c >= 1 of b(c) sum_m a(m) q^(c m) is the power series whose      *)
(* coefficient of q^n is the Dirichlet convolution of a and b, the sum of    *)
(* the a(d) b(n / d) over the divisors d of n. Both are the sum of the       *)
(* family a(m) b(c) q^(m c) over the pairs of positive integers              *)
(* (LAMBERT_SERIES_SUMS is the case b = 1).                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The double family, and its sum in three ways.                             *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_FAMILY_SUMMABLE = prove
 (`!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> family_summable (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\x:num#num. norm(a(FST x) * q pow (FST x)) *
                norm(q:complex) pow (SND x - 1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM FAMILY_SUMMABLE_CX; CX_MUL] THEN
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\m. Cx(norm((a:num->complex) m * q pow m))`;
      `\n. Cx(norm(q:complex) pow (n - 1))`]
     FAMILY_SUMMABLE_COMPLEX_MUL) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMMABLE_EQ) THEN
      REWRITE_TAC[FORALL_PAIR_THM]] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_SERIES; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`1`; `\n. lift(abs(norm(q:complex) pow (n - 1)))`; `0`]
      SUMMABLE_REINDEX) THEN
    REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM] THEN
    MP_TAC(ISPECL [`norm(q:complex)`; `from 0`] REAL_SUMMABLE_GP) THEN
    ASM_REWRITE_TAC[REAL_ABS_NORM; REAL_SUMMABLE; o_DEF];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m * n = m + m * (n - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 MULT_CLAUSES)] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = 1 * x`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let LAMBERT_SERIES_SUMS = prove
 (`!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\m. a m * q pow m / (Cx(&1) - q pow m)) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1) /\
             ((\n. vsum {d | d divides n} a * q pow n) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1) /\
             ((\c. infsum (from 1) (\m. a m * (q pow c) pow m)) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1)`,
  let lemma = prove
   (`!n. ~(n = 0)
         ==> FINITE {x:num#num | x IN from 1 CROSS from 1 /\
                                 FST x * SND x = n} /\
             IMAGE FST {x:num#num | x IN from 1 CROSS from 1 /\
                                    FST x * SND x = n} =
             {d | d divides n} /\
             (!x y. x IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    y IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    FST x = FST y
                    ==> x = y)`,
    GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(1..n) CROSS (1..n)` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
                  IN_NUMSEG] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL];
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `b = 1 * b`] THEN
        ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                  IN_CROSS; IN_FROM; divides] THEN
      X_GEN_TAC `d:num` THEN EQ_TAC THENL
       [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
        EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
        MAP_EVERY EXISTS_TAC [`d:num`; `t:num`] THEN
        UNDISCH_TAC `~(n = 0)` THEN
        ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN ARITH_TAC];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
                  PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `d:num`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `c * d:num = n` THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `a * b:num = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LAMBERT_FAMILY_SUMMABLE) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`]
     FAMILY_SUMS_FST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[FST; SND] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`;
      `m:num`] FAMILY_SUMMABLE_ROW) THEN
    ASM_REWRITE_TAC[IN_FROM; FST; SND] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_SERIES_EQ th]) THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MP_TAC(ISPECL [`1`; `(q:complex) pow m`] SUMS_GP) THEN
    REWRITE_TAC[COMPLEX_POW_POW; MULT_CLAUSES; complex_div] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_SIMP_TAC[NORM_POS_LE; LE_1];
    MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`]
     FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:num` lemma) THEN
    ASM_SIMP_TAC[LE_1; FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_THM; o_THM];
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`]
     FAMILY_SUMS_SND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `c:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`;
      `c:num`] FAMILY_SUMMABLE_COLUMN) THEN
    ASM_REWRITE_TAC[IN_FROM; FST; SND] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP FAMILY_SUM_INFSUM) THEN
    REWRITE_TAC[COMPLEX_POW_POW] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
    REWRITE_TAC[]]);;

let LAMBERT_SERIES_DIVISORS = prove
 (`!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\n. vsum {d | d divides n} a * q pow n) sums
              infsum (from 1) (\m. a m * q pow m / (Cx(&1) - q pow m)))
             (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)
    (ACCEPT_TAC o CONJUNCT1) o MATCH_MP LAMBERT_SERIES_SUMS));;

let LAMBERT_SERIES_POWERS = prove
 (`!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\c. infsum (from 1) (\m. a m * (q pow c) pow m)) sums
              infsum (from 1) (\m. a m * q pow m / (Cx(&1) - q pow m)))
             (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)
    (ACCEPT_TAC o CONJUNCT2) o MATCH_MP LAMBERT_SERIES_SUMS));;

(* ------------------------------------------------------------------------- *)
(* The coefficients a(m) = m^k: divisor power sums.                          *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_NORM_POW_MUL_GP = prove
 (`!s k z. norm z < &1
           ==> summable s (\n. lift(norm(Cx(&n) pow k * z pow n)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MP_TAC(ISPECL [`s:num->bool`; `k:num`; `Cx(norm(z:complex))`]
    SUMMABLE_POW_MUL_GP) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL] THEN
  REWRITE_TAC[REWRITE_RULE[o_DEF] (GSYM REAL_SUMMABLE_COMPLEX);
              REWRITE_RULE[o_DEF] (GSYM REAL_SUMMABLE)]);;

let LAMBERT_SERIES_DIVISOR_SUM = prove
 (`!k q. norm q < &1
         ==> ((\n. Cx(&(divisor_sum k n)) * q pow n) sums
              infsum (from 1)
                (\m. Cx(&m) pow k * q pow m / (Cx(&1) - q pow m))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\m. Cx(&m) pow k`; `q:complex`] LAMBERT_SERIES_DIVISORS) THEN
  ASM_SIMP_TAC[SUMMABLE_NORM_POW_MUL_GP] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[REAL_OF_NUM_DIVISOR_SUM; LE_1; GSYM CX_POW; VSUM_CX]);;

let SUMMABLE_DIVISOR_SUM_MUL_POW = prove
 (`!k q. norm q < &1
         ==> summable (from 1) (\n. Cx(&(divisor_sum k n)) * q pow n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_SUMMABLE THEN
  EXISTS_TAC
   `infsum (from 1) (\m. Cx(&m) pow k * q pow m / (Cx(&1) - q pow m))` THEN
  ASM_SIMP_TAC[LAMBERT_SERIES_DIVISOR_SUM]);;

let LAMBERT_SERIES_DIVISOR_SUM_POWERS = prove
 (`!k q. norm q < &1
         ==> ((\c. infsum (from 1) (\m. Cx(&m) pow k * (q pow c) pow m)) sums
              infsum (from 1) (\n. Cx(&(divisor_sum k n)) * q pow n))
             (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\m. Cx(&m) pow k`; `q:complex`] LAMBERT_SERIES_POWERS) THEN
  ASM_SIMP_TAC[SUMMABLE_NORM_POW_MUL_GP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  ASM_SIMP_TAC[LAMBERT_SERIES_DIVISOR_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Evaluating a Lambert series from the sums of its coefficients over        *)
(* divisors; the Moebius function.                                           *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_SERIES_SUMS_EQ = prove
 (`!a q l. norm q < &1 /\
           summable (from 1) (\m. lift(norm(a m * q pow m))) /\
           ((\n. vsum {d | d divides n} a * q pow n) sums l) (from 1)
           ==> ((\m. a m * q pow m / (Cx(&1) - q pow m)) sums l) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `q:complex`] LAMBERT_SERIES_SUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `l = family_sum (from 1 CROSS from 1)
                   (\x:num#num. a(FST x) * q pow (FST x * SND x))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. vsum {d | d divides n} (a:num->complex) * q pow n`; `from 1`] THEN
  ASM_REWRITE_TAC[]);;

let LAMBERT_SERIES_MOBIUS = prove
 (`!q. norm q < &1
       ==> ((\m. Cx(mobius m) * q pow m / (Cx(&1) - q pow m)) sums q)
           (from 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAMBERT_SERIES_SUMS_EQ THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\m. norm(q:complex) pow m` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`from 1`; `0`; `q:complex`]
        SUMMABLE_NORM_POW_MUL_GP) THEN
      ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_NORM_POW; o_DEF];
      EXISTS_TAC `0` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[NORM_LIFT; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                  COMPLEX_NORM_POW; REAL_ABS_MUL; REAL_ABS_ABS;
                  REAL_ABS_POW; REAL_ABS_NORM] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_ABS_MOBIUS; REAL_POW_LE; NORM_POS_LE]];
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `\n. (if n = 1 then Cx(&1) else Cx(&0)) * q pow n` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[VSUM_CX; REWRITE_RULE[ETA_AX] DIVISORSUM_MOBIUS] THEN
      COND_CASES_TAC THEN REWRITE_TAC[];
      MP_TAC(ISPECL
       [`\n. (if n = 1 then Cx(&1) else Cx(&0)) * (q:complex) pow n`;
        `{1}`; `from 1`] SERIES_FINITE_SUPPORT) THEN
      SUBGOAL_THEN `{1} INTER from 1 = {1}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[FINITE_SING; VSUM_SING; IN_SING; COMPLEX_POW_1;
                  COMPLEX_MUL_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The series of n z^n in closed form, and the Lambert series of Euler's     *)
(* totient function.                                                         *)
(* ------------------------------------------------------------------------- *)

let SUMS_NUM_MUL_GP = prove
 (`!z. norm z < &1
       ==> ((\n. Cx(&n) * z pow n) sums z / (Cx(&1) - z) pow 2) (from 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `norm(Cx(&1)) < &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. vsum (1..N) (\n. Cx(&n) * z pow n) =
        z / (Cx(&1) - z) pow 2 -
        z / (Cx(&1) - z) * (Cx(&N) * z pow N) -
        z / (Cx(&1) - z) pow 2 * z pow N`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    REWRITE_TAC[ARITH_EQ; complex_pow; GSYM REAL_OF_NUM_SUC; CX_ADD;
                COMPLEX_VEC_0] THEN
    UNDISCH_TAC `~(z = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  SUBGOAL_THEN
   `z / (Cx(&1) - z) pow 2 =
    z / (Cx(&1) - z) pow 2 - z / (Cx(&1) - z) * Cx(&0) -
    z / (Cx(&1) - z) pow 2 * Cx(&0)`
   (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
  THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC[LIM_N_TIMES_POWN];
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC[LIM_POWN]]);;

let LAMBERT_SERIES_PHI = prove
 (`!q. norm q < &1
       ==> ((\m. Cx(&(phi m)) * q pow m / (Cx(&1) - q pow m)) sums
            q / (Cx(&1) - q) pow 2) (from 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAMBERT_SERIES_SUMS_EQ THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\m. &m * norm(q:complex) pow m` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`from 1`; `1`; `q:complex`]
        SUMMABLE_NORM_POW_MUL_GP) THEN
      ASM_REWRITE_TAC[COMPLEX_POW_1; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                      REAL_ABS_NUM; COMPLEX_NORM_POW; REAL_POW_1; o_DEF];
      EXISTS_TAC `0` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[NORM_LIFT; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                  COMPLEX_NORM_POW; REAL_ABS_MUL; REAL_ABS_ABS;
                  REAL_ABS_POW; REAL_ABS_NORM; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_OF_NUM_LE; PHI_LIMIT; REAL_POW_LE; NORM_POS_LE]];
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `\n. Cx(&n) * (q:complex) pow n` THEN
    ASM_SIMP_TAC[SUMS_NUM_MUL_GP] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[VSUM_CX; GSYM REAL_OF_NUM_SUM; FINITE_DIVISORS; LE_1;
                 REWRITE_RULE[ETA_AX] PHI_DIVISORSUM]]);;

(* ------------------------------------------------------------------------- *)
(* Lambert series with a second sequence of coefficients: for norm q < 1,    *)
(* coefficients a(m) with absolutely convergent power series and a bounded   *)
(* sequence b(c), the sum over c >= 1 of b(c) times the power series at q^c  *)
(* is the power series whose coefficient of q^n is the Dirichlet convolution *)
(* of a and b, the sum of the a(d) b(n / d) over the divisors d of n. Both   *)
(* are the sum of the family a(m) b(c) q^(m c) over the pairs of positive    *)
(* integers. (LAMBERT_SERIES_SUMS is the case b = 1.)                        *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS = prove
 (`!a b q B.
        norm q < &1 /\
        summable (from 1) (\m. lift(norm(a m * q pow m))) /\
        (!c. 1 <= c ==> norm(b c) <= B)
        ==> ((\c. b c * infsum (from 1) (\m. a m * (q pow c) pow m)) sums
             family_sum (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x)))
            (from 1) /\
            ((\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) * q pow n)
             sums
             family_sum (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x)))
            (from 1)`,
  let lemma = prove
   (`!n. ~(n = 0)
         ==> FINITE {x:num#num | x IN from 1 CROSS from 1 /\
                                 FST x * SND x = n} /\
             IMAGE FST {x:num#num | x IN from 1 CROSS from 1 /\
                                    FST x * SND x = n} =
             {d | d divides n} /\
             (!x y. x IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    y IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    FST x = FST y
                    ==> x = y)`,
    GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(1..n) CROSS (1..n)` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
                  IN_NUMSEG] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `i = i * 1`] THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL];
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `j = 1 * j`] THEN
        ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                  IN_CROSS; IN_FROM; divides] THEN
      X_GEN_TAC `d:num` THEN EQ_TAC THENL
       [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
        EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
        MAP_EVERY EXISTS_TAC [`d:num`; `t:num`] THEN
        UNDISCH_TAC `~(n = 0)` THEN
        ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN ARITH_TAC];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
                  PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i' * j':num = n` THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `i * j:num = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `q:complex`] LAMBERT_FAMILY_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `family_summable (from 1 CROSS from 1)
     (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     `\x:num#num. B * norm((a:num->complex)(FST x) *
                           q pow (FST x * SND x))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC FAMILY_SUMMABLE_CMUL THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`m:num`; `c:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `x * y * z:real = y * x * z`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * b(SND x) *
                   q pow (FST x * SND x)`]
     FAMILY_SUMS_SND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `c:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[FST; SND] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)`;
      `c:num`] FAMILY_SUMMABLE_COLUMN) THEN
    ASM_REWRITE_TAC[IN_FROM; FST; SND] THEN
    DISCH_THEN(fun th ->
      MP_TAC(GEN_REWRITE_RULE I [GSYM FAMILY_SUMS_FAMILY_SUM] th) THEN
      SUBST1_TAC(MATCH_MP FAMILY_SUM_INFSUM th)) THEN
    DISCH_THEN(MP_TAC o SPEC `(b:num->complex) c` o
      MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_POW] THEN GEN_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM];
    MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `\x:num#num. (a:num->complex)(FST x) * b(SND x) *
                   q pow (FST x * SND x)`]
     FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      CONV_TAC TAUT;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC `n:num` lemma) THEN
    ASM_SIMP_TAC[LE_1; FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIV_MULT; LE_1; COMPLEX_MUL_ASSOC]]);;

let LAMBERT_SERIES_DIRICHLET_CONVOLUTION = prove
 (`!a b q B.
        norm q < &1 /\
        summable (from 1) (\m. lift(norm(a m * q pow m))) /\
        (!c. 1 <= c ==> norm(b c) <= B)
        ==> ((\c. b c * infsum (from 1) (\m. a m * (q pow c) pow m)) sums
             infsum (from 1)
              (\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) * q pow n))
            (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Euler's function, the infinite product of 1 - q^n over n >= 1.            *)
(*                                                                           *)
(* Infinite products. The product of the f(n) over n in s is the limit of    *)
(* the partial products cproduct (s INTER (0..n)) f, in the same way as the  *)
(* sum of a series ("sums") is the limit of its partial sums. If the series  *)
(* of the norm(f n - 1) converges (the product converges absolutely), then   *)
(*   SUMMABLE_NORM_CLOG: the series of the clog(f n) converges absolutely;   *)
(*   LIM_CPRODUCT_ABSCONV: if no f(n) with n in s is zero, the partial       *)
(*     products tend to cexp of the sum of the clog(f n), which is not zero; *)
(*   CPRODUCT_ABSCONV_IMP_CONV: in any case the partial products converge,   *)
(*     and the limit is zero if and only if some f(n) with n in s is zero.   *)
(* NORM_CPRODUCT_LE_EXP bounds a finite product by exp of the sum of the     *)
(* norm(f i - 1).                                                            *)
(*                                                                           *)
(* Euler's function is                                                       *)
(*                                                                           *)
(*   euler_function q =                                                      *)
(*     lim sequentially (\n. cproduct (1..n) (\m. Cx(&1) - q pow m))         *)
(*                                                                           *)
(* For norm q < 1:                                                           *)
(*   EULER_FUNCTION_PRODUCT: the partial products converge to it;            *)
(*   EULER_FUNCTION_CEXP: it is cexp of the sum of the clog(1 - q^n), so it  *)
(*     is not zero (EULER_FUNCTION_NONZERO);                                 *)
(*   EULER_FUNCTION_0, CNJ_EULER_FUNCTION, REAL_EULER_FUNCTION,              *)
(*     EULER_FUNCTION_POS, NORM_EULER_FUNCTION_LE: its value at 0 is 1, it   *)
(*     commutes with complex conjugation, it is real and positive for real   *)
(*     q, and its norm is at most exp(norm q / (1 - norm q));                *)
(*   EULER_FUNCTION_LOG_SERIES: the series of the clog(1 - q^n) converges    *)
(*     and its sum has the derivative -sum_{n >= 1} n q^(n-1) / (1 - q^n);   *)
(*   HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION: the derivative of the function   *)
(*     is -euler_function q * sum_{n >= 1} n q^(n-1) / (1 - q^n), so it is   *)
(*     holomorphic on the unit disc (HOLOMORPHIC_ON_EULER_FUNCTION) and      *)
(*     tends to 1 at 0 (LIM_EULER_FUNCTION_AT_ZERO), where its derivative is *)
(*     -1 (HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO);                   *)
(*   COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM: q times the derivative   *)
(*     is -euler_function q * sum_{n >= 1} divisor_sum 1 n * q^n, with the   *)
(*     sum of the divisors of n as coefficient of q^n.                       *)
(*                                                                           *)
(* Method. If norm(z - 1) <= 1/2 then norm(clog z) <= 2 norm(z - 1)          *)
(* (TAYLOR_CLOG), which gives the convergence of the series of logarithms    *)
(* by comparison; the partial products are the exponentials of its partial   *)
(* sums (CEXP_VSUM). For Euler's function the series of the clog(1 - q^n)    *)
(* is dominated by a geometric series uniformly on each disc of radius less  *)
(* than 1, so it can be differentiated termwise                              *)
(* (SERIES_AND_DERIVATIVE_COMPARISON_LOCAL). The termwise derivative,        *)
(* multiplied by q, is minus the Lambert series with coefficients n, which   *)
(* is the power series of the divisor sums (LAMBERT_SERIES_DIVISOR_SUM).     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A bound for finite products, and infinite products with absolutely        *)
(* summable terms.                                                           *)
(* ------------------------------------------------------------------------- *)

let NORM_CPRODUCT_LE_EXP = prove
 (`!f:A->complex s.
        FINITE s
        ==> norm(cproduct s f) <= exp(sum s (\i. norm(f i - Cx(&1))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product s (\i:A. &1 + norm(f i - Cx(&1)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = &1 ==> norm x <= &1 + norm(x - a)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    MATCH_MP_TAC PRODUCT_ADD_1_LE_EXP THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> -- &1 <= (x:real)`) THEN
    REWRITE_TAC[NORM_POS_LE]]);;

let SUMMABLE_NORM_CLOG = prove
 (`!f s. summable s (\n. lift(norm(f n - Cx(&1))))
         ==> summable s (\n. lift(norm(clog(f n))))`,
  let lemma = prove
   (`!z. norm(z - Cx(&1)) <= &1 / &2
         ==> norm(clog z) <= &2 * norm(z - Cx(&1))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`0`; `z - Cx(&1)`] TAYLOR_CLOG) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; VECTOR_SUB_RZERO; REAL_POW_1;
                COMPLEX_RING `Cx(&1) + z - Cx(&1) = z`] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= (c:real)`) THEN
    REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. &2 * norm((f:num->complex) n - Cx(&1))` THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC SUMMABLE_CMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUMMABLE_IMP_TOZERO) THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &1 / &2`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[DIST_0; NORM_LIFT; REAL_ABS_NORM] THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma THEN ASM_REAL_ARITH_TAC);;

let LIM_CPRODUCT_ABSCONV = prove
 (`!f s. summable s (\n. lift(norm(f n - Cx(&1)))) /\
         (!n. n IN s ==> ~(f n = Cx(&0)))
         ==> ((\n. cproduct (s INTER (0..n)) f) -->
              cexp(infsum s (\n. clog(f n)))) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. cproduct (s INTER (0..n)) f) =
    (\n. cexp(vsum (s INTER (0..n)) (\m. clog((f:num->complex) m))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    SIMP_TAC[CEXP_VSUM; FINITE_INTER_NUMSEG] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[CEXP_CLOG; IN_INTER];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `cexp` LIM_CONTINUOUS_FUNCTION) THEN
  REWRITE_TAC[CONTINUOUS_AT_CEXP; GSYM sums; SUMS_INFSUM] THEN
  MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUMMABLE_NORM_CLOG THEN ASM_REWRITE_TAC[]);;

let CPRODUCT_ABSCONV_IMP_CONV = prove
 (`!f s. summable s (\n. lift(norm(f n - Cx(&1))))
         ==> ?l. ((\n. cproduct (s INTER (0..n)) f) --> l) sequentially /\
                 (l = Cx(&0) <=> ?n. n IN s /\ f n = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?n. n IN s /\ (f:num->complex) n = Cx(&0)` THENL
   [EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `m:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_INTER_NUMSEG] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[IN_INTER; IN_NUMSEG; LE_0];
    EXISTS_TAC `cexp(infsum s (\n. clog((f:num->complex) n)))` THEN
    ASM_REWRITE_TAC[CEXP_NZ] THEN MATCH_MP_TAC LIM_CPRODUCT_ABSCONV THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Euler's function: the product, its exponential form, simple properties.   *)
(* ------------------------------------------------------------------------- *)

let euler_function = new_definition
 `euler_function q =
        lim sequentially (\n. cproduct (1..n) (\m. Cx(&1) - q pow m))`;;

let EULER_FUNCTION_PRODUCT = prove
 (`!q. norm q < &1
       ==> ((\n. cproduct (1..n) (\m. Cx(&1) - q pow m)) -->
            euler_function q) sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[euler_function; lim] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`\n. Cx(&1) - (q:complex) pow n`; `from 1`]
    CPRODUCT_ABSCONV_IMP_CONV) THEN
  REWRITE_TAC[FROM_INTER_NUMSEG] THEN ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `(Cx(&1) - w) - Cx(&1) = --w`; NORM_NEG] THEN
    REWRITE_TAC[COMPLEX_NORM_POW] THEN
    MP_TAC(ISPECL [`norm(q:complex)`; `from 1`] REAL_SUMMABLE_GP) THEN
    ASM_REWRITE_TAC[REAL_ABS_NORM; REAL_SUMMABLE; o_DEF];
    MESON_TAC[]]);;

let EULER_FUNCTION_CEXP = prove
 (`!q. norm q < &1
       ==> euler_function q =
           cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[euler_function] THEN
  MATCH_MP_TAC TENDSTO_LIM THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MP_TAC(ISPECL [`\n. Cx(&1) - (q:complex) pow n`; `from 1`]
    LIM_CPRODUCT_ABSCONV) THEN
  REWRITE_TAC[FROM_INTER_NUMSEG; IN_FROM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[COMPLEX_RING `(Cx(&1) - w) - Cx(&1) = --w`; NORM_NEG] THEN
  REWRITE_TAC[COMPLEX_SUB_0; COMPLEX_NORM_POW] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`norm(q:complex)`; `from 1`] REAL_SUMMABLE_GP) THEN
    ASM_REWRITE_TAC[REAL_ABS_NORM; REAL_SUMMABLE; o_DEF];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_POW_EQ_1 o SYM) THEN
    ASM_SIMP_TAC[LE_1; REAL_LT_IMP_NE]]);;

let EULER_FUNCTION_NONZERO = prove
 (`!q. norm q < &1 ==> ~(euler_function q = Cx(&0))`,
  SIMP_TAC[EULER_FUNCTION_CEXP; CEXP_NZ]);;

let EULER_FUNCTION_0 = prove
 (`euler_function (Cx(&0)) = Cx(&1)`,
  MP_TAC(SPEC `Cx(&0)` EULER_FUNCTION_PRODUCT) THEN
  REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01] THEN
  SUBGOAL_THEN
   `(\n. cproduct (1..n) (\m. Cx(&1) - Cx(&0) pow m)) = (\n. Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    SIMP_TAC[IN_NUMSEG; COMPLEX_POW_ZERO; LE_1; COMPLEX_SUB_RZERO];
    REWRITE_TAC[LIM_CONST_EQ; TRIVIAL_LIMIT_SEQUENTIALLY] THEN MESON_TAC[]]);;

let CNJ_EULER_FUNCTION = prove
 (`!q. norm q < &1 ==> cnj(euler_function q) = euler_function(cnj q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `\n. cproduct (1..n) (\m. Cx(&1) - cnj q pow m)` THEN
  ASM_SIMP_TAC[EULER_FUNCTION_PRODUCT; COMPLEX_NORM_CNJ;
               TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MP_TAC(SPEC `q:complex` EULER_FUNCTION_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM LIM_CNJ] THEN
  SIMP_TAC[CNJ_CPRODUCT; FINITE_NUMSEG; CNJ_SUB; CNJ_CX; CNJ_POW]);;

let REAL_EULER_FUNCTION = prove
 (`!q. real q /\ norm q < &1 ==> real(euler_function q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
  ASM_SIMP_TAC[CNJ_EULER_FUNCTION] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_CNJ]);;

let EULER_FUNCTION_POS = prove
 (`!q. real q /\ norm q < &1 ==> &0 < Re(euler_function q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < (x:real)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_RE_LBOUND) THEN
    EXISTS_TAC `\n. cproduct (1..n) (\m. Cx(&1) - (q:complex) pow m)` THEN
    ASM_SIMP_TAC[EULER_FUNCTION_PRODUCT; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `norm(q:complex) < &1` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [REAL]) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN DISCH_TAC THEN
    SIMP_TAC[GSYM CX_POW; GSYM CX_SUB; GSYM CX_PRODUCT; FINITE_NUMSEG;
             RE_CX] THEN
    MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN X_GEN_TAC `m:num` THEN
    STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= &1 ==> x <= (&1:real)`) THEN
    REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `q:complex` EULER_FUNCTION_NONZERO) THEN
    MP_TAC(SPEC `q:complex` REAL_EULER_FUNCTION) THEN
    ASM_REWRITE_TAC[real; COMPLEX_EQ; RE_CX; IM_CX] THEN SIMP_TAC[]]);;

let NORM_EULER_FUNCTION_LE = prove
 (`!q. norm q < &1
       ==> norm(euler_function q) <= exp(norm q / (&1 - norm q))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC `\n. cproduct (1..n) (\m. Cx(&1) - (q:complex) pow m)` THEN
  ASM_SIMP_TAC[EULER_FUNCTION_PRODUCT; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_LE_EXP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= (z:real)`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; NORM_NEG; COMPLEX_NORM_POW; SUM_GP;
              COMPLEX_RING `(Cx(&1) - w) - Cx(&1) = --w`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NE; REAL_POW_1] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ;
                REAL_ARITH `x - y <= x <=> &0 <= (y:real)`] THEN
    SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The series of logarithms and its derivative; Euler's function is          *)
(* holomorphic on the unit disc.                                             *)
(* ------------------------------------------------------------------------- *)

let EULER_FUNCTION_LOG_SERIES = prove
 (`!q. norm q < &1
       ==> summable (from 1) (\n. clog(Cx(&1) - q pow n)) /\
           summable (from 1)
             (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n)) /\
           ((\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n)))
            has_complex_derivative
            --infsum (from 1)
                (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))) (at q)`,
  let lemma1 = prove
   (`!x n. norm x < &1 /\ 1 <= n
           ==> ((\x. clog(Cx(&1) - x pow n)) has_complex_derivative
                --(Cx(&n) * x pow (n - 1) / (Cx(&1) - x pow n))) (at x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `norm((x:complex) pow n) < &1` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
      ASM_SIMP_TAC[NORM_POS_LE; LE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Re(Cx(&1) - x pow n)` ASSUME_TAC THENL
     [REWRITE_TAC[RE_SUB; RE_CX] THEN
      MP_TAC(SPEC `(x:complex) pow n` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&1) - x pow n = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(Cx(&1) - x pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD)
  and lemma2 = prove
   (`!x r n. norm x <= r /\ r < &1 /\ 1 <= n
             ==> norm(clog(Cx(&1) - x pow n)) <= r pow n / (&1 - r)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (r:real)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `x:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm((x:complex) pow n) <= r pow n /\ r pow n <= r`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_POW] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
        MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`0`; `(x:complex) pow n`] TAYLOR_CLOG_NEG) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; VECTOR_ADD_RID; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= (c:real)`) THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]) in
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\n x. clog(Cx(&1) - x pow n)`;
    `\n x. --(Cx(&n) * x pow (n - 1) / (Cx(&1) - x pow n))`;
    `ball(Cx(&0),&1)`; `from 1`]
   SERIES_AND_DERIVATIVE_COMPARISON_LOCAL) THEN
  REWRITE_TAC[OPEN_BALL; IN_FROM; COMPLEX_IN_BALL_0] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(&1 - norm(x:complex)) / &2`;
      `\n. ((&1 + norm(x:complex)) / &2) pow n /
           (&1 - (&1 + norm x) / &2)`;
      `0`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_SUMMABLE_RMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      MP_TAC(ISPEC `x:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`n:num`; `y:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `y IN ball(x:complex,(&1 - norm x) / &2)` THEN
      REWRITE_TAC[IN_BALL] THEN UNDISCH_TAC `norm(x:complex) < &1` THEN
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `g':complex->complex`] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `q:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[COMPLEX_NEG_NEG] o MATCH_MP SERIES_NEG)
   ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUMS_SUMMABLE);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUMS_SUMMABLE);
    MP_TAC(ISPECL
     [`\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n)`;
      `--((g':complex->complex) q)`; `from 1`] INFSUM_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `ball(Cx(&0),&1)`] THEN
    ASM_REWRITE_TAC[OPEN_BALL; COMPLEX_IN_BALL_0] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[]]);;

let HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION = prove
 (`!q. norm q < &1
       ==> (euler_function has_complex_derivative
            --(euler_function q *
               infsum (from 1)
                 (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))))
           (at q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\q. cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))`;
    `ball(Cx(&0),&1)`] THEN
  ASM_SIMP_TAC[OPEN_BALL; COMPLEX_IN_BALL_0; EULER_FUNCTION_CEXP] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_RNEG] THEN
  MP_TAC(ISPECL
   [`\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))`; `cexp`;
    `--infsum (from 1) (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))`;
    `cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))`; `q:complex`]
   COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP;
               EULER_FUNCTION_LOG_SERIES]);;

let COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION = prove
 (`!q. norm q < &1 ==> euler_function complex_differentiable at q`,
  REWRITE_TAC[complex_differentiable] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION]);;

let HOLOMORPHIC_ON_EULER_FUNCTION = prove
 (`euler_function holomorphic_on ball(Cx(&0),&1)`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; COMPLEX_IN_BALL_0] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION]);;

let CONTINUOUS_AT_EULER_FUNCTION = prove
 (`!q. norm q < &1 ==> euler_function continuous at q`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION;
           COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT]);;

let CONTINUOUS_ON_EULER_FUNCTION = prove
 (`euler_function continuous_on ball(Cx(&0),&1)`,
  SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_EULER_FUNCTION]);;

let LIM_EULER_FUNCTION_AT_ZERO = prove
 (`(euler_function --> Cx(&1)) (at (Cx(&0)))`,
  MP_TAC(SPEC `Cx(&0)` CONTINUOUS_AT_EULER_FUNCTION) THEN
  REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01; CONTINUOUS_AT; EULER_FUNCTION_0]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative as a Lambert series: divisor sums.             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM = prove
 (`!q. norm q < &1
       ==> q * complex_derivative euler_function q =
           --(euler_function q *
              infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * q pow n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE o
    MATCH_MP HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION) THEN
  SUBGOAL_THEN
   `infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * q pow n) =
    q * infsum (from 1) (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))`
  SUBST1_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(SPECL [`1`; `q:complex`] LAMBERT_SERIES_DIVISOR_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(SPEC `q:complex` EULER_FUNCTION_LOG_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q:complex` o MATCH_MP SERIES_COMPLEX_LMUL o
    REWRITE_RULE[GSYM SUMS_INFSUM] o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
    (ARITH_RULE `1 <= n ==> n = SUC(n - 1)`)) THEN
  REWRITE_TAC[SUC_SUB1; complex_pow; COMPLEX_POW_1; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The derivative at 0 is -1.                                                *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO = prove
 (`(euler_function has_complex_derivative --Cx(&1)) (at(Cx(&0)))`,
  MP_TAC(SPEC `Cx(&0)` HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION) THEN
  REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01; EULER_FUNCTION_0;
              COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC SERIES_VSUM THEN
  EXISTS_TAC `{1}` THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_REFL; IN_SING;
              VSUM_SING] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_POW_ZERO] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> ~(n - 1 = 0)`] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[complex_pow; COMPLEX_POW_1; COMPLEX_SUB_RZERO;
                COMPLEX_DIV_1; COMPLEX_MUL_LID]]);;
