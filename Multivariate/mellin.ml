(* ========================================================================= *)
(* Mellin transforms of exponential series and Hecke's lemma; Mellin         *)
(* inversion: integrals along vertical lines, the Phragmen-Lindelof          *)
(* principle for a strip, the decay of the gamma function in vertical        *)
(* strips, the Cahen-Mellin integral and the converse of Hecke's lemma.      *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Mellin transforms of exponential series, and Hecke's lemma.               *)
(*                                                                           *)
(* Integrals over the half-line are "has_integral" over {t | &0 <= drop t}   *)
(* with t:real^1 and kernel Cx(drop t) cpow (z - Cx(&1)), in the style of    *)
(* EULER_HAS_INTEGRAL_CGAMMA (Cx(&0) cpow z = Cx(&0), so the point t = 0     *)
(* does no harm). Functions on the half-line are f:real->complex, used as    *)
(* f(drop t).                                                                *)
(*                                                                           *)
(* HAS_INTEGRAL_MELLIN_EXP: for c > 0 and Re z > 0,                          *)
(*   int_0^oo t^(z-1) exp(-c t) dt = Gamma(z) / c^z.                         *)
(*                                                                           *)
(* ABSOLUTELY_INTEGRABLE_SERIES: a series of absolutely integrable functions *)
(* whose integrals of norms are summable, and which converges pointwise to   *)
(* g, can be integrated termwise (Beppo Levi and dominated convergence).     *)
(*                                                                           *)
(* Exponential series F(t) = sum_{n in s} c n * exp(-l n * t) (general       *)
(* Dirichlet series in the variable t), with l n > 0:                        *)
(*   REAL_SUMMABLE_EXP_SERIES, SUMMABLE_EXP_SERIES: absolute convergence for *)
(*     t > 0 if sum |c n| / (l n)^x converges for some x > 0;                *)
(*   CONTINUOUS_ON_EXP_SERIES: F is continuous on t > 0;                     *)
(*   NORM_EXP_SERIES_BOUND: |F(t)| <= K exp(-m t) for t >= 1 if m <= l n,    *)
(*     with K = exp(m) sum |c n| exp(-l n);                                  *)
(*   MELLIN_EXP_SERIES: for Re z > 0 with sum |c n| / (l n)^(Re z) finite,   *)
(*     int_0^oo t^(z-1) F(t) dt = Gamma(z) sum c n / (l n)^z.                *)
(*                                                                           *)
(* Mellin tails: if f is measurable on [1,oo) and |f(t)| <= C exp(-c t)      *)
(* there, then t^w f(t) is absolutely integrable on [1,oo) for every w       *)
(* (ABSOLUTELY_INTEGRABLE_MELLIN_TAIL), and w |-> int_1^oo t^w f(t) dt is    *)
(* entire (HOLOMORPHIC_ON_MELLIN_TAIL) and bounded on each half-plane        *)
(* Re w <= b (BOUNDED_MELLIN_TAIL).                                          *)
(*                                                                           *)
(* Hecke's lemma (HECKE_MELLIN, HECKE_MELLIN_EXPLICIT, HECKE_MELLIN_GEN,     *)
(* HECKE_MELLIN_SYMMETRIC): let f, g be continuous on t > 0 and              *)
(* exponentially decaying at infinity, with                                  *)
(*   f(t) + A = eps t^(-k) (g(1/t) + B)   for all t > 0.                     *)
(* Then X(u) = int_1^oo t^(u-1) f(t) dt + eps int_1^oo t^(k-u-1) g(t) dt     *)
(* is entire and bounded on vertical strips, and for Re u > k                *)
(*   int_0^oo t^(u-1) f(t) dt = X(u) - A / u - eps B / (k - u),              *)
(*   int_0^oo t^(u-1) g(t) dt = (X(k - u) - A / (k - u)) / eps - B / u.      *)
(* So the Mellin transforms Mf, Mg continue meromorphically to the plane     *)
(* with Mf(k - u) = eps Mg(u). Proof: split at t = 1, use the relation on    *)
(* (0,1] and substitute t -> 1/t (HAS_ABSOLUTE_INTEGRAL_INVERSION).          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Powers t^w of a real variable t >= 0 with a complex exponent.             *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_CX_DROP_CPOW = prove
 (`!w. (\t. Cx(drop t) cpow w) continuous_on {t | &0 < drop t}`,
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\t. Cx(drop t) cpow w) = (\z. z cpow w) o (\t. Cx(drop t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_CX_DROP THEN REWRITE_TAC[CONTINUOUS_AT_ID];
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    COMPLEX_DIFFERENTIABLE_TAC THEN ASM_REWRITE_TAC[RE_CX]]);;

let CONTINUOUS_ON_CX_DROP_CPOW_ZERO = prove
 (`!z. &0 < Re z
       ==> (\t. Cx(drop t) cpow z) continuous_on {t | &0 <= drop t}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_ELIM_THM] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  ASM_CASES_TAC `t:real^1 = vec 0` THENL
   [ASM_SIMP_TAC[CONTINUOUS_WITHIN; cpow; CX_INJ; GSYM LIFT_EQ; LIFT_NUM;
                 LIFT_DROP] THEN
    ONCE_REWRITE_TAC[LIM_NULL_COMPLEX_NORM] THEN
    REWRITE_TAC[NORM_CEXP] THEN
    MATCH_MP_TAC LIM_TRANSFORM_WITHIN THEN
    EXISTS_TAC `\t. Cx(exp(Re z * log(drop t)))` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:real^1` THEN
      REWRITE_TAC[IN_ELIM_THM; DIST_0; NORM_POS_LT; GSYM DROP_EQ;
                  LIFT_DROP; DROP_VEC] THEN
      STRIP_TAC THEN SUBGOAL_THEN `&0 < drop u`
       (fun th -> SIMP_TAC[GSYM CX_LOG; RE_MUL_CX; th]) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[LIM_WITHIN; IN_ELIM_THM; DIST_CX; REAL_SUB_RZERO] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      EXISTS_TAC `e rpow inv(Re z)` THEN
      ASM_SIMP_TAC[RPOW_POS_LT; DIST_0; REAL_ABS_EXP] THEN
      X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
      SUBGOAL_THEN `e = exp(log e)` SUBST1_TAC THENL
       [ASM_MESON_TAC[EXP_LOG]; REWRITE_TAC[REAL_EXP_MONO_LT]] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN
      REWRITE_TAC[REAL_ARITH `x / y:real = inv y * x`] THEN
      ASM_SIMP_TAC[GSYM LOG_RPOW] THEN MATCH_MP_TAC LOG_MONO_LT_IMP THEN
      SUBGOAL_THEN `norm u = drop u` (fun th -> ASM_MESON_TAC[th]) THEN
      REWRITE_TAC[NORM_REAL; GSYM drop] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC CONTINUOUS_AT_WITHIN THEN
    MP_TAC(SPEC `z:complex` CONTINUOUS_ON_CX_DROP_CPOW) THEN
    SUBGOAL_THEN `open {t:real^1 | &0 < drop t}` ASSUME_TAC THENL
     [REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `~(t:real^1 = vec 0)` THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN ASM_REAL_ARITH_TAC]);;

let HAS_INTEGRAL_CPOW_UNIT_INTERVAL = prove
 (`!z. &0 < Re z
       ==> ((\t. Cx(drop t) cpow (z - Cx(&1))) has_integral inv z)
           (interval[vec 0,vec 1])`,
  X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z = Cx(&0)` THEN ASM_REWRITE_TAC[RE_CX; REAL_LT_REFL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t. Cx(drop t) cpow z / z`;
    `\t. Cx(drop t) cpow (z - Cx(&1))`;
    `vec 0:real^1`; `vec 1:real^1`]
   FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[DROP_VEC; CPOW_1; CPOW_0; complex_div] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_CX_DROP_CPOW_ZERO] THEN
    SIMP_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; DROP_VEC];
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[CX_SUB] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[RE_CX] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Mellin transform of an exponential: Euler's integral with a scale.    *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_MELLIN_EXP = prove
 (`!c z. &0 < c /\ &0 < Re z
         ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(c * drop t)))
              has_integral cgamma z / Cx c cpow z) {t | &0 <= drop t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` EULER_HAS_INTEGRAL_CGAMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:real`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; DIMINDEX_1; REAL_POW_1; VECTOR_ADD_RID;
               VECTOR_MUL_RZERO; VECTOR_NEG_0; DROP_CMUL] THEN
  SUBGOAL_THEN `IMAGE (\x. inv c % x) {t | &0 <= drop t} = {t | &0 <= drop t}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; DROP_CMUL; REAL_LE_MUL_EQ; REAL_LT_INV_EQ] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN EXISTS_TAC `c % y:real^1` THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 VECTOR_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx c cpow (z - Cx(&1)))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0)) /\ ~(Cx c cpow (z - Cx(&1)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(Cx c cpow (z - Cx(&1))) * inv(abs c) % cgamma z =
    cgamma z / Cx c cpow z`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `Cx c cpow z = Cx c cpow (z - Cx(&1)) * Cx c` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [COMPLEX_RING `z = (z - Cx(&1)) + Cx(&1)`] THEN
      ASM_REWRITE_TAC[CPOW_ADD; CPOW_N; COMPLEX_POW_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_CMUL; REAL_ARITH `&0 < c ==> abs c = c`; CX_INV] THEN
    UNDISCH_TAC `~(Cx c cpow (z - Cx(&1)) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[CEXP_NEG] THEN
  MP_TAC(SPEC `Cx c * Cx(drop t)` CEXP_NZ) THEN
  UNDISCH_TAC `~(Cx c cpow (z - Cx(&1)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let HAS_INTEGRAL_NORM_MELLIN_EXP = prove
 (`!c z. &0 < c /\ &0 < Re z
         ==> ((\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                             cexp(--Cx(c * drop t)))))
              has_integral lift(gamma(Re z) / c rpow Re z))
             {t | &0 <= drop t}`,
  let lemma = prove
   (`!t z. &0 <= t ==> Cx t cpow Cx(Re z) = Cx(norm(Cx t cpow z))`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = &0` THEN
    ASM_REWRITE_TAC[CPOW_0; COMPLEX_NORM_0] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; CPOW_REAL_REAL; REAL_CX; RE_CX]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `Cx(Re z)`] HAS_INTEGRAL_MELLIN_EXP) THEN
  ASM_REWRITE_TAC[RE_CX] THEN
  DISCH_THEN(MP_TAC o ISPEC `lift o Re` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[linear; RE_ADD; LIFT_ADD; COMPLEX_CMUL; RE_MUL_CX] THEN
    REWRITE_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CX_GAMMA; GSYM CX_RPOW; GSYM CX_DIV; RE_CX] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG; RE_CX] THEN
  SUBGOAL_THEN `Cx(Re z) - Cx(&1) = Cx(Re(z - Cx(&1)))` SUBST1_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX; CX_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[lemma] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_EXP; GSYM CX_MUL; RE_CX]);;

let ABSOLUTELY_INTEGRABLE_MELLIN_EXP = prove
 (`!c z. &0 < c /\ &0 < Re z
         ==> (\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(c * drop t)))
             absolutely_integrable_on {t | &0 <= drop t}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[absolutely_integrable_on; integrable_on] THEN
  ASM_MESON_TAC[HAS_INTEGRAL_MELLIN_EXP; HAS_INTEGRAL_NORM_MELLIN_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Termwise integration of a series with summable integrals of norms.        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_SERIES = prove
 (`!f:num->real^M->real^N g s k.
        (!n. n IN k ==> f n absolutely_integrable_on s) /\
        real_summable k (\n. drop(integral s (\x. lift(norm(f n x))))) /\
        (!x. x IN s ==> ((\n. f n x) sums g x) k)
        ==> g absolutely_integrable_on s /\
            ((\n. integral s (f n)) sums integral s g) k`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `b = \n. drop(integral s
                  (\x. lift(norm((f:num->real^M->real^N) n x))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ai")
   (CONJUNCTS_THEN2 (LABEL_TAC "sb") (LABEL_TAC "gx"))) THEN
  SUBGOAL_THEN
   `!n. n IN k
        ==> (\x. lift(norm((f:num->real^M->real^N) n x))) integrable_on s`
  (LABEL_TAC "ni") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n IN k ==> &0 <= (b:num->real) n` (LABEL_TAC "bpos") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_SIMP_TAC[LIFT_DROP; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (\x. lift(sum (k INTER (0..m))
                      (\n. norm((f:num->real^M->real^N) n x))))
        integrable_on s /\
        integral s (\x. lift(sum (k INTER (0..m))
                                 (\n. norm((f:num->real^M->real^N) n x)))) =
        lift(sum (k INTER (0..m)) b)`
  (LABEL_TAC "pm") THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
    MP_TAC(ISPECL [`\n x. lift(norm((f:num->real^M->real^N) n x))`;
                   `s:real^M->bool`; `k INTER (0..m)`] INTEGRAL_VSUM) THEN
    MP_TAC(ISPECL [`\n x. lift(norm((f:num->real^M->real^N) n x))`;
                   `s:real^M->bool`; `k INTER (0..m)`] INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER] THEN
    DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC VSUM_EQ THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m x. lift(sum (k INTER (0..m))
                    (\n. norm((f:num->real^M->real^N) n x)))`;
    `s:real^M->bool`] BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_INTER_NUMSEG; NORM_POS_LE] THEN
      SIMP_TAC[SUBSET; IN_INTER; IN_NUMSEG;
               ARITH_RULE `x <= m ==> x <= SUC m`];
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_GSPEC; IN_UNIV; NORM_LIFT] THEN
      EXISTS_TAC `abs(real_infsum k (b:num->real)) + &1` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH
       `&0 <= x /\ x <= y ==> abs x <= abs y + &1`) THEN
      ASM_SIMP_TAC[SUM_POS_LE; FINITE_INTER_NUMSEG; IN_INTER] THEN
      MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:real^M->real^1`; `t:real^M->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!m x. x IN s DIFF t
          ==> norm(vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x))
              <= drop(h x)`
  (LABEL_TAC "dom") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (k INTER (0..m)) (\n. norm((f:num->real^M->real^N) n x))` THEN
    SIMP_TAC[VSUM_NORM; FINITE_INTER_NUMSEG] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_LBOUND) THEN
    EXISTS_TAC
     `\j. lift(sum (k INTER (0..j))
                   (\n. norm((f:num->real^M->real^N) n x)))` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `m:num` THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_INTER_NUMSEG; NORM_POS_LE] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_NUMSEG] THEN ASM_SMT_TAC[LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m x. vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x)`;
    `g:real^M->real^N`; `h:real^M->real^1`; `s:real^M->bool`;
    `t:real^M->bool`] DOMINATED_CONVERGENCE_AE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN MATCH_MP_TAC INTEGRABLE_VSUM THEN
      ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER;
                   ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
      REMOVE_THEN "gx" (MP_TAC o SPEC `x:real^M`) THEN
      ASM_REWRITE_TAC[sums]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `negligible(s DIFF (s DIFF t) UNION (s DIFF t) DIFF s:real^M->bool) /\
    negligible((s DIFF t) DIFF s UNION s DIFF (s DIFF t):real^M->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `t:real^M->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_SPIKE_SET) THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
    EXISTS_TAC `h:real^M->real^1` THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN EXISTS_TAC
       `\m. vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [REMOVE_THEN "gx" (MP_TAC o SPEC `x:real^M`) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[sums]];
        MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC[]];
      UNDISCH_TAC `(g:real^M->real^N) integrable_on s` THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(h:real^M->real^1) integrable_on s` THEN
      MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[sums] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      LIM_TRANSFORM_EVENTUALLY)) THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_VSUM THEN
    ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

(* ------------------------------------------------------------------------- *)
(* Exponential series sum_{n in s} c n * exp(-l n * t): convergence,         *)
(* continuity and decay.                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_SUMMABLE_EXP_SERIES = prove
 (`!c:num->real^N l s x t.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\ &0 < t /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> real_summable s (\n. norm(c n) * exp(--(l n * t)))`,
  let lemma = prove
   (`!x u. &0 < x /\ &0 < u
           ==> exp(--u) <= (x rpow x * exp(--x)) / u rpow x`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rpow] THEN
    REWRITE_TAC[real_div; GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD;
                REAL_EXP_MONO_LE] THEN
    MP_TAC(SPEC `log(u / x)` REAL_EXP_LE_X) THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_LT_DIV; LOG_DIV] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. ((x rpow x * exp(--x)) / t rpow x) *
                  (norm((c:num->real^N) n) / l n rpow x)` THEN
  ASM_SIMP_TAC[REAL_SUMMABLE_LMUL] THEN EXISTS_TAC `0` THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NORM; REAL_ABS_EXP] THEN
  SUBGOAL_THEN `&0 < l(n:num) /\ &0 < l n * t` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `(l:num->real) n * t`] lemma) THEN
  ASM_REWRITE_TAC[RPOW_MUL] THEN
  DISCH_THEN(MP_TAC o SPEC `norm((c:num->real^N) n)` o
    MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let SUMMABLE_EXP_SERIES = prove
 (`!c:num->complex l s t.
        real_summable s (\n. norm(c n) * exp(--(l n * t)))
        ==> summable s (\n. c n * cexp(--Cx(l n * t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG; RE_CX]);;

let CONTINUOUS_ON_EXP_SERIES = prove
 (`!c:num->complex l s.
        (!n. n IN s ==> &0 <= l n) /\
        (!d. &0 < d ==> real_summable s (\n. norm(c n) * exp(--(l n * d))))
        ==> (\t. infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            continuous_on {t | &0 < drop t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. open {t:real^1 | a < drop t}` ASSUME_TAC THENL
   [REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
  X_GEN_TAC `t0:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ABBREV_TAC `d = drop t0 / &2` THEN
  SUBGOAL_THEN `&0 < d /\ d < drop t0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t))))
    continuous_on {t | d < drop t}`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; IN_ELIM_THM]] THEN
  MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
  EXISTS_TAC
   `\m t. vsum (s INTER (0..m))
               (\n. (c:num->complex) n * cexp(--Cx(l n * drop t)))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
    REWRITE_TAC[FINITE_INTER_NUMSEG] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP; GSYM CX_NEG; CONTINUOUS_ON_CX_LIFT] THEN
    REWRITE_TAC[LIFT_NEG; LIFT_CMUL; LIFT_DROP] THEN
    SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(t:real^1) n. (c:num->complex) n * cexp(--Cx(l n * drop t))`;
    `\n. norm((c:num->complex) n) * exp(--(l n * d))`;
    `\t:real^1. d < drop t`; `s:num->bool`] SERIES_COMPARISON_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE] THEN ASM_SIMP_TAC[];
      EXISTS_TAC `0` THEN MAP_EVERY X_GEN_TAC [`n:num`; `t:real^1`] THEN
      STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG; RE_CX] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[NORM_POS_LE; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^1->complex` (LABEL_TAC "u")) THEN
  SUBGOAL_THEN
   `!t. d < drop t
        ==> infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t))) =
            g t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    REWRITE_TAC[sums; LIM_SEQUENTIALLY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "u" (MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `t:real^1` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[GSYM dist]);;

let NORM_EXP_SERIES_BOUND = prove
 (`!c:num->complex l s m t.
        (!n. n IN s ==> m <= l n) /\
        real_summable s (\n. norm(c n) * exp(--(l n))) /\
        &1 <= t
        ==> norm(infsum s (\n. c n * cexp(--Cx(l n * t))))
            <= (exp m * real_infsum s (\n. norm(c n) * exp(--(l n)))) *
               exp(--(m * t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. n IN s
        ==> norm((c:num->complex) n) * exp(--(l n * t))
            <= exp(--(m * (t - &1))) * norm(c n) * exp(--(l n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = b * a * c`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH
     `m * (t - &1) <= l * (t - &1)
      ==> --(l * t) <= --(m * (t - &1)) + --l`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n)))
     real_sums
     exp(--(m * (t - &1))) *
     real_infsum s (\n. norm(c n) * exp(--(l n)))) s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_BOUND THEN MAP_EVERY EXISTS_TAC
   [`\n. (c:num->complex) n * cexp(--Cx(l n * t))`;
    `\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n))`;
    `s:num->bool`] THEN
  REWRITE_TAC[SUMS_INFSUM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN EXISTS_TAC
     `\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n))` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[real_summable]; ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NORM; REAL_ABS_EXP];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RATOR_CONV [REAL_SUMS]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_ARITH `--(m * (t - &1)) = m + --(m * t)`;
                REAL_EXP_ADD] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG; RE_CX]]);;

(* ------------------------------------------------------------------------- *)
(* The Mellin transform of an exponential series, termwise.                  *)
(* ------------------------------------------------------------------------- *)

let MELLIN_EXP_SERIES = prove
 (`!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> (\t. Cx(drop t) cpow (z - Cx(&1)) *
                 infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            absolutely_integrable_on {t | &0 <= drop t} /\
            ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  infsum s (\n. c n * cexp(--Cx(l n * drop t))))
             has_integral
             cgamma z * infsum s (\n. c n / Cx(l n) cpow z))
            {t | &0 <= drop t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n t. Cx(drop t) cpow (z - Cx(&1)) *
           (c:num->complex) n * cexp(--Cx(l n * drop t))`;
    `\t. Cx(drop t) cpow (z - Cx(&1)) *
         infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t)))`;
    `{t:real^1 | &0 <= drop t}`; `s:num->bool`]
   ABSOLUTELY_INTEGRABLE_SERIES) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. n IN s
        ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  (c:num->complex) n * cexp(--Cx(l n * drop t)))
             has_integral c n * cgamma z / Cx(l n) cpow z)
            {t | &0 <= drop t} /\
            ((\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                            (c:num->complex) n * cexp(--Cx(l n * drop t)))))
             has_integral lift(norm(c n) * gamma(Re z) / l n rpow Re z))
            {t | &0 <= drop t}`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
      MATCH_MP_TAC HAS_INTEGRAL_MELLIN_EXP THEN ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN REWRITE_TAC[LIFT_CMUL] THEN
      MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
      MATCH_MP_TAC HAS_INTEGRAL_NORM_MELLIN_EXP THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[absolutely_integrable_on; integrable_on] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\n. gamma(Re z) * norm((c:num->complex) n) / l n rpow Re z` THEN
      ASM_SIMP_TAC[REAL_SUMMABLE_LMUL] THEN X_GEN_TAC `n:num` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT2) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      REWRITE_TAC[real_div; REAL_MUL_AC];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_CASES_TAC `drop t = &0` THENL
       [ASM_REWRITE_TAC[CPOW_0; COMPLEX_MUL_LZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[SUMS_INFSUM] THEN
        MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
        MATCH_MP_TAC REAL_SUMMABLE_EXP_SERIES THEN
        EXISTS_TAC `Re z` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_INTEGRABLE_INTEGRAL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. cgamma z * (c:num->complex) n / Cx(l n) cpow z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; rpow]]);;

let HAS_INTEGRAL_MELLIN_EXP_SERIES = prove
 (`!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  infsum s (\n. c n * cexp(--Cx(l n * drop t))))
             has_integral
             cgamma z * infsum s (\n. c n / Cx(l n) cpow z))
            {t | &0 <= drop t}`,
  SIMP_TAC[MELLIN_EXP_SERIES]);;

let ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES = prove
 (`!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> (\t. Cx(drop t) cpow (z - Cx(&1)) *
                 infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            absolutely_integrable_on {t | &0 <= drop t}`,
  SIMP_TAC[MELLIN_EXP_SERIES]);;

(* ------------------------------------------------------------------------- *)
(* Mellin tails: integrals over [1,oo) of t^w f(t) for f measurable and      *)
(* exponentially decaying. They are entire functions of w.                   *)
(* ------------------------------------------------------------------------- *)

let MELLIN_TAIL_MAJORANT = prove
 (`!C c b.
        &0 < c
        ==> ?h:real^1->real^1.
                h integrable_on {t | &1 <= drop t} /\
                !f:real->complex w t.
                    norm(f t) <= C * exp(--(c * t)) /\ Re w <= b /\ &1 <= t
                    ==> norm(Cx t cpow w * f t) <= drop(h(lift t))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\t. abs C % lift(norm(Cx(drop t) cpow (Cx(abs b + &1) - Cx(&1)) *
                          cexp(--Cx(c * drop t))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &0 <= drop t}` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_EXP THEN
      ASM_REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG;
                RE_CX] THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; GSYM CX_SUB] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = b * a * c`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE; REAL_EXP_MONO_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        REAL_LE_TRANS)) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC]]);;

let ABSOLUTELY_INTEGRABLE_MELLIN_TAIL = prove
 (`!f:real->complex C c w.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
        ==> (\t. Cx(drop t) cpow w * f(drop t))
            absolutely_integrable_on {t | &1 <= drop t}`,
  let lemma = prove
   (`!w. (\t. Cx(drop t) cpow w) measurable_on {t | &1 <= drop t}`,
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{t:real^1 | &0 < drop t}` THEN
      REWRITE_TAC[CONTINUOUS_ON_CX_DROP_CPOW; SUBSET; IN_ELIM_THM] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `c:real`; `Re w`] MELLIN_TAIL_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real^1->real^1` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `h:real^1->real^1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[lemma];
    REWRITE_TAC[FORALL_LIFT; IN_ELIM_THM; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL]]);;

let BOUNDED_MELLIN_TAIL = prove
 (`!f:real->complex C c b.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
        ==> bounded
             (IMAGE (\w. integral {t | &1 <= drop t}
                                  (\t. Cx(drop t) cpow w * f(drop t)))
                    {w | Re w <= b})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`C:real`; `c:real`; `b:real`] MELLIN_TAIL_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real^1->real^1` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `drop(integral {t | &1 <= drop t} (h:real^1->real^1))` THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_LIFT; IN_ELIM_THM; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

let HOLOMORPHIC_ON_MELLIN_TAIL = prove
 (`!f:real->complex C c p s.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        p holomorphic_on s
        ==> (\u. integral {t | &1 <= drop t}
                          (\t. Cx(drop t) cpow (p u) * f(drop t)))
            holomorphic_on s`,
  let lemma = prove
   (`!f:real->complex C c.
          (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
          (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
          ==> (\w. integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow w * f(drop t)))
              holomorphic_on (:complex)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\w t. Cx(drop t) cpow w * (f:real->complex)(drop t)`;
      `(:complex)`; `{t:real^1 | &1 <= drop t}`]
     HOLOMORPHIC_ON_INTEGRAL_LOCAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID];
      GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `c:real`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN
      MP_TAC(SPECL [`C:real`; `c:real`; `Re z + &1`]
        MELLIN_TAIL_MAJORANT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:real^1->real^1` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`{w | Re w < Re z + &1}`; `h:real^1->real^1`] THEN
      ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_LT; IN_ELIM_THM] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[FORALL_LIFT; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:complex->complex`;
    `\w. integral {t | &1 <= drop t}
                  (\t. Cx(drop t) cpow w * (f:real->complex)(drop t))`;
    `s:complex->bool`; `(:complex)`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  ASM_REWRITE_TAC[o_DEF; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `c:real`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inversion t |-> 1/t between (0,1] and [1,oo).                         *)
(* ------------------------------------------------------------------------- *)

let HAS_ABSOLUTE_INTEGRAL_INVERSION = prove
 (`!f:real^1->real^N b.
        (\t. inv(drop t pow 2) % f(lift(inv(drop t))))
        absolutely_integrable_on {t | &0 < drop t /\ drop t <= &1} /\
        integral {t | &0 < drop t /\ drop t <= &1}
                 (\t. inv(drop t pow 2) % f(lift(inv(drop t)))) = b <=>
        f absolutely_integrable_on {t | &1 <= drop t} /\
        integral {t | &1 <= drop t} f = b`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `\x:real^1. lift(inv(drop x))`;
                 `\x:real. --inv(x pow 2)`;
                 `{t:real^1 | &0 < drop t /\ drop t <= &1}`; `b:real^N`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_INV; REAL_ABS_POW; REAL_POW2_ABS] THEN
  SUBGOAL_THEN
   `IMAGE (\x. lift(inv(drop x))) {t | &0 < drop t /\ drop t <= &1} =
    {t | &1 <= drop t}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
      EXISTS_TAC `lift(inv(drop y))` THEN
      REWRITE_TAC[LIFT_DROP; REAL_INV_INV];
      X_GEN_TAC `x:real^1` THEN EQ_TAC THEN STRIP_TAC THENL
       [SUBGOAL_THEN `&0 < inv(drop x)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN MATCH_MP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE
     `{x:A | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[drop; CLOSED_HALFSPACE_COMPONENT_LE]];
    SIMP_TAC[LIFT_EQ; REAL_EQ_INV2; DROP_EQ];
    X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(SPEC `drop x` HAS_REAL_DERIVATIVE_INV_BASIC) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; LIFT_DROP] THEN
    REWRITE_TAC[o_DEF]]);;

let HAS_INTEGRAL_MELLIN_INVERSION = prove
 (`!h:real->complex w.
        (\t. Cx(drop t) cpow w * h(drop t))
        absolutely_integrable_on {t | &1 <= drop t}
        ==> ((\t. Cx(drop t) cpow (--w - Cx(&2)) * h(inv(drop t)))
             has_integral
             integral {t | &1 <= drop t} (\t. Cx(drop t) cpow w * h(drop t)))
            {t | &0 < drop t /\ drop t <= &1}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. Cx(drop t) cpow w * (h:real->complex)(drop t)`;
    `integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow w * (h:real->complex)(drop t))`]
   HAS_ABSOLUTE_INTEGRAL_INVERSION) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON
   [HAS_INTEGRAL_INTEGRABLE_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]
   `(f:real^M->real^N) absolutely_integrable_on s /\ integral s f = b
    ==> (f has_integral b) s`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(drop t) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_CMUL; CPOW_CX_INV; REAL_LT_IMP_LE; CPOW_SUB;
               CPOW_NEG; CPOW_N; CX_INV; CX_POW] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Hecke's lemma. The general form asks only for measurability on [1,oo),    *)
(* and gives the Mellin transforms wherever the terms with A and B allow.    *)
(* ------------------------------------------------------------------------- *)

let HECKE_MELLIN_GEN = prove
 (`!f g A B eps k X.
        ~(eps = Cx(&0)) /\
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\
        (\t. g(drop t)) measurable_on {t | &1 <= drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             eps * integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                 g(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. (A = Cx(&0) \/ &0 < Re u) /\ (B = Cx(&0) \/ k < Re u)
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - eps * B / (Cx k - u))
                     {t | &0 <= drop t}) /\
            (!u. (B = Cx(&0) \/ &0 < Re u) /\ (A = Cx(&0) \/ k < Re u)
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                      has_integral
                      inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                     {t | &0 <= drop t})`,
  let lemma1 = prove
   (`!a z. (a = Cx(&0) \/ &0 < Re z)
           ==> ((\t. a * Cx(drop t) cpow (z - Cx(&1))) has_integral a / z)
               {t | &0 < drop t /\ drop t <= &1}`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `a = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; complex_div;
                    HAS_INTEGRAL_COMPLEX_0] THEN
    DISCH_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN
    EXISTS_TAC `interval[vec 0:real^1,vec 1]` THEN
    ASM_SIMP_TAC[HAS_INTEGRAL_CPOW_UNIT_INTERVAL] THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                IN_SING; IN_INTERVAL_1; GSYM DROP_EQ; DROP_VEC] THEN
    REAL_ARITH_TAC)
  and lemma2 = prove
   (`!e a b tf tg x y.
          ~(e = Cx(&0))
          ==> (tg + inv e * tf) - b * x - inv e * a * y =
              inv e * ((tf + e * tg) - a * y) - b * x`,
    CONV_TAC COMPLEX_FIELD) in
  let lemma3 = prove
   (`!f g A B eps k u.
          (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\
          (\t. g(drop t)) measurable_on {t | &1 <= drop t} /\
          (?C c. &0 < c /\
                 !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
          (?C c. &0 < c /\
                 !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
          (!t. &0 < t
               ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
          (A = Cx(&0) \/ &0 < Re u) /\ (B = Cx(&0) \/ k < Re u)
          ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) has_integral
               (integral {t | &1 <= drop t}
                         (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
                eps * integral {t | &1 <= drop t}
                               (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                    g(drop t))) -
               A / u - eps * B / (Cx k - u))
              {t | &0 <= drop t}`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 (LABEL_TAC "rel")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `!w. (\t. Cx(drop t) cpow w * (f:real->complex)(drop t))
          absolutely_integrable_on {t | &1 <= drop t}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
      MAP_EVERY EXISTS_TAC [`C1:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. (\t. Cx(drop t) cpow w * (g:real->complex)(drop t))
          absolutely_integrable_on {t | &1 <= drop t}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
      MAP_EVERY EXISTS_TAC [`C2:real`; `c2:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN EXISTS_TAC
     `{t:real^1 | &0 < drop t /\ drop t <= &1} UNION {t | &1 <= drop t}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                  IN_SING; GSYM DROP_EQ; DROP_VEC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `tf = integral {t | &1 <= drop t}
                    (\t. Cx(drop t) cpow (u - Cx(&1)) *
                         (f:real->complex)(drop t))` THEN
    ABBREV_TAC
     `tg = integral {t | &1 <= drop t}
                    (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                         (g:real->complex)(drop t))` THEN
    SUBGOAL_THEN
     `(tf + eps * tg) - A / u - eps * B / (Cx k - u) =
      ((eps * tg + eps * B / (u - Cx k)) - A / u) + tf`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `inv(u - Cx k) = --inv(Cx k - u)`
       (fun th -> REWRITE_TAC[complex_div; th])
      THENL
       [REWRITE_TAC[GSYM COMPLEX_INV_NEG; COMPLEX_NEG_SUB];
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "tf" THEN MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 1:real^1}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_ELIM_THM;
                  IN_SING; GSYM DROP_EQ; DROP_VEC] THEN
      REAL_ARITH_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_EQ THEN EXISTS_TAC
     `\t. (eps * Cx(drop t) cpow (u - Cx k - Cx(&1)) *
                 (g:real->complex)(inv(drop t)) +
           eps * B * Cx(drop t) cpow (u - Cx k - Cx(&1))) -
          A * Cx(drop t) cpow (u - Cx(&1))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REMOVE_THEN "rel" (MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
       `f + A:complex = e ==> f = e - A`)) THEN
      SUBGOAL_THEN
       `Cx(drop t) cpow (u - Cx k - Cx(&1)) =
        Cx(drop t) cpow (u - Cx(&1)) * Cx(drop t) cpow (--Cx k)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CPOW_ADD] THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_RING;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THENL
       [MP_TAC(ISPECL [`g:real->complex`; `Cx k - u - Cx(&1)`]
          HAS_INTEGRAL_MELLIN_INVERSION) THEN
        ASM_REWRITE_TAC[COMPLEX_RING
         `--(Cx k - u - Cx(&1)) - Cx(&2) = u - Cx k - Cx(&1)`];
        MATCH_MP_TAC lemma1 THEN
        ASM_REWRITE_TAC[RE_SUB; RE_CX; REAL_SUB_LT]];
      MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "X"))))))) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `X = \u. integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (u - Cx(&1)) *
                     (f:real->complex)(drop t)) +
              eps * integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                     (g:real->complex)(drop t))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST]] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MELLIN_TAIL THENL
     [MAP_EVERY EXISTS_TAC [`C1:real`; `c1:real`];
      MAP_EVERY EXISTS_TAC [`C2:real`; `c2:real`]] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN
    MP_TAC(ISPECL [`f:real->complex`; `C1:real`; `c1:real`; `b - &1`]
      BOUNDED_MELLIN_TAIL) THEN
    MP_TAC(ISPECL [`g:real->complex`; `C2:real`; `c2:real`; `k - a - &1`]
      BOUNDED_MELLIN_TAIL) THEN
    ASM_REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `M2:real` (LABEL_TAC "g")) THEN
    DISCH_THEN(X_CHOOSE_THEN `M1:real` (LABEL_TAC "f")) THEN
    EXISTS_TAC `M1 + norm(eps:complex) * M2` THEN
    X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= a /\ norm y <= b ==> norm(x + y) <= a + b`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN CONJ_TAC THENL
     [REMOVE_THEN "f" MATCH_MP_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      REMOVE_THEN "g" MATCH_MP_TAC] THEN
    REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`C1:real`; `c1:real`];
      MAP_EVERY EXISTS_TAC [`C2:real`; `c2:real`]] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`g:real->complex`; `f:real->complex`; `B:complex`; `A:complex`;
      `inv eps:complex`; `k:real`; `u:complex`] lemma3) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`C2:real`; `c2:real`] THEN ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`C1:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `t:real` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `f(inv t) + A = eps * inv(Cx t cpow (--Cx k)) * (g t + B)`
        MP_TAC THENL
         [REMOVE_THEN "rel" (MP_TAC o SPEC `inv(t:real)`) THEN
          ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_INV; CPOW_CX_INV;
                       REAL_LT_IMP_LE];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(Cx t cpow (--Cx k) = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `~(eps = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_RING
     `Cx k - (Cx k - u) - Cx(&1) = u - Cx(&1)`] THEN
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC lemma2 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke's lemma for continuous functions, with X given explicitly, with X   *)
(* existentially quantified, and in the self-dual case.                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_MELLIN_EXPLICIT = prove
 (`!f g A B eps k X.
        &0 < k /\ ~(eps = Cx(&0)) /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (\t. g(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             eps * integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                 g(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - eps * B / (Cx k - u))
                     {t | &0 <= drop t}) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                      has_integral
                      inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                     {t | &0 <= drop t})`,
  let lemma = prove
   (`!f:real->complex.
          (\t. f(drop t)) continuous_on {t | &0 < drop t}
          ==> (\t. f(drop t)) measurable_on {t | &1 <= drop t}`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP lemma)
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP lemma) ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`f:real->complex`; `g:real->complex`; `A:complex`; `B:complex`;
    `eps:complex`; `k:real`; `X:complex->complex`] HECKE_MELLIN_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [REWRITE_TAC[]; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `u:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th) THEN
  CONJ_TAC THEN DISJ2_TAC THEN ASM_REAL_ARITH_TAC);;

let HECKE_MELLIN = prove
 (`!f g A B eps k.
        &0 < k /\ ~(eps = Cx(&0)) /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (\t. g(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B))
        ==> ?X. X holomorphic_on (:complex) /\
                (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                          has_integral X u - A / u - eps * B / (Cx k - u))
                         {t | &0 <= drop t}) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                          has_integral
                          inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                         {t | &0 <= drop t})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `X = \u. integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (u - Cx(&1)) * (f:real->complex)(drop t)) +
            eps * integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                   (g:real->complex)(drop t))` THEN
  EXISTS_TAC `X:complex->complex` THEN
  MATCH_MP_TAC HECKE_MELLIN_EXPLICIT THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "X" THEN REWRITE_TAC[]);;

let HECKE_MELLIN_SYMMETRIC_EXPLICIT = prove
 (`!f A k X.
        &0 < k /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (!t. &0 < t ==> f t + A = Cx t cpow (--Cx k) * (f(inv t) + A)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) * f(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. X(Cx k - u) = X u) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - A / (Cx k - u))
                     {t | &0 <= drop t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real->complex`; `f:real->complex`; `A:complex`; `A:complex`;
    `Cx(&1)`; `k:real`; `X:complex->complex`] HECKE_MELLIN_EXPLICIT) THEN
  REWRITE_TAC[COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `Cx k - (Cx k - u) - Cx(&1) = u - Cx(&1)`] THEN
  MATCH_ACCEPT_TAC COMPLEX_ADD_SYM);;

let HECKE_MELLIN_SYMMETRIC = prove
 (`!f A k.
        &0 < k /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (!t. &0 < t ==> f t + A = Cx t cpow (--Cx k) * (f(inv t) + A))
        ==> ?X. X holomorphic_on (:complex) /\
                (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
                (!u. X(Cx k - u) = X u) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                          has_integral X u - A / u - A / (Cx k - u))
                         {t | &0 <= drop t})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `X = \u. integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (u - Cx(&1)) * (f:real->complex)(drop t)) +
            integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                   (f:real->complex)(drop t))` THEN
  EXISTS_TAC `X:complex->complex` THEN
  MATCH_MP_TAC HECKE_MELLIN_SYMMETRIC_EXPLICIT THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "X" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The gamma function in vertical strips: |Gamma(z)| <= Gamma(Re z) for Re z *)
(* > 0 (from Euler's integral), and decay like 1 / (1 + Im(z)^2), also on    *)
(* the vertical lines that avoid the poles.                                  *)
(* ------------------------------------------------------------------------- *)

let NORM_CGAMMA_LE_GAMMA = prove
 (`!z. &0 < Re z ==> norm(cgamma z) <= gamma(Re z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(&1 * drop t))`;
    `\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                   cexp(--Cx(&1 * drop t))))`;
    `{t:real^1 | &0 <= drop t}`; `cgamma z / Cx(&1) cpow z`;
    `lift(gamma(Re z) / &1 rpow Re z)`; `1`]
   HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT) THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_MELLIN_EXP; HAS_INTEGRAL_NORM_MELLIN_EXP;
               REAL_LT_01; DIMINDEX_1; LE_REFL; GSYM drop; LIFT_DROP;
               REAL_LE_REFL; RPOW_ONE; REAL_DIV_1] THEN
  REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
              COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_DIV_1]);;

let NORM_CGAMMA_VERTICAL_STRIP = prove
 (`!a b z. &0 < a /\ a <= Re z /\ Re z <= b
           ==> norm(cgamma z) <= gamma a + gamma b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `gamma(Re z)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NORM_CGAMMA_LE_GAMMA THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC GAMMA_CONVEX_BOUND THEN ASM_REWRITE_TAC[]]);;

let NORM_CGAMMA_IM_POW_2 = prove
 (`!z. &0 < Re z
       ==> norm(cgamma z) * (&1 + Im z pow 2)
           <= gamma(Re z) + gamma(Re z + &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` NORM_CGAMMA_LE_GAMMA) THEN
  MP_TAC(SPEC `z + Cx(&2)` NORM_CGAMMA_LE_GAMMA) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `cgamma(z + Cx(&2)) = z * (z + Cx(&1)) * cgamma z`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(z + Cx(&1) = Cx(&0))` STRIP_ASSUME_TAC
    THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
      REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `z + Cx(&2) = (z + Cx(&1)) + Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_ADD_ASSOC; GSYM CX_ADD;
                  REAL_ARITH `&1 + &1 = &2`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CGAMMA_RECURRENCE] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `Im z pow 2 <= norm z * norm(z + Cx(&1))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    MP_TAC(SPEC `z + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
    SIMP_TAC[IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`norm(cgamma z)`; `Im z pow 2`;
                `norm(z:complex) * norm(z + Cx(&1))`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC);;

let CGAMMA_DECAY_VERTICAL_STRIP_POS = prove
 (`!a b. &0 < a
         ==> ?C. !z. a <= Re z /\ Re z <= b
                     ==> norm(cgamma z) * (&1 + Im z pow 2) <= C`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `(gamma a + gamma b) + (gamma(a + &2) + gamma(b + &2))` THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` NORM_CGAMMA_IM_POW_2) THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `Re z`] GAMMA_CONVEX_BOUND) THEN
  MP_TAC(SPECL [`a + &2`; `b + &2`; `Re z + &2`] GAMMA_CONVEX_BOUND) THEN
  ASM_REAL_ARITH_TAC);;

let CGAMMA_DECAY_VERTICAL_STRIP = prove
 (`!a b. ?C. !z. a <= Re z /\ Re z <= b /\ &1 <= abs(Im z)
                 ==> norm(cgamma z) * (&1 + Im z pow 2) <= C`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `&1 - a` REAL_ARCH_SIMPLE) THEN
  MP_TAC(SPECL [`a + &N`; `b + &N`] CGAMMA_DECAY_VERTICAL_STRIP_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(&N)`) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= c ==> x <= c`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_CGAMMA_SHIFT_LE] THEN
  MP_TAC(SPEC `Im z` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let CGAMMA_DECAY_VERTICAL_LINE = prove
 (`!x. (!n. ~(x + &n = &0))
       ==> ?C. !z. Re z = x ==> norm(cgamma z) * (&1 + Im z pow 2) <= C`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `C:real`
   (SPECL [`x:real`; `x:real`] CGAMMA_DECAY_VERTICAL_STRIP) THEN
  MP_TAC(ISPECL
   [`cgamma`; `interval[Cx x + ii * Cx(--(&1)),Cx x + ii * Cx(&1)]`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
    SUBGOAL_THEN `Re z = x` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_INTERVAL_CX_II] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs C + &2 * abs B` THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `&1 <= abs(Im z) \/ abs(Im z) <= &1`) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
      check (fun th -> can (find_term ((=) `C:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
      check (fun th -> can (find_term ((=) `B:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x * y <= abs B * &2 ==> x * y <= abs C + &2 * abs B`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `Im z` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 + x <= &2`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* Mellin inversion: integrals along vertical lines, the Phragmen-Lindelof   *)
(* principle for a strip, the exponential decay of the gamma function in     *)
(* vertical strips, the Cahen-Mellin integral, and the converse of Hecke's   *)
(* lemma.                                                                    *)
(*                                                                           *)
(* The integral of f along the vertical line Re s = x is written             *)
(*   integral (:real^1) (\t. f(Cx x + ii * Cx(drop t)))                      *)
(* (without the factor i of the path integral), and the closed and open      *)
(* strips are {s | a <= Re s /\ Re s <= b} and {s | a < Re s /\ Re s < b}.   *)
(* "f tends to 0 in the strip" means: for every e > 0 there is h with        *)
(* |f(s)| < e for all s in the closed strip with |Im s| >= h.                *)
(*                                                                           *)
(* Moving a vertical line:                                                   *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT: if f is continuous on the closed strip,   *)
(*     holomorphic on the open strip, integrable along the two boundary      *)
(*     lines and tends to 0 in the strip, then the integrals along the two   *)
(*     lines are equal.                                                      *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT_POLE: if f(s) = g(s) / (s - s0) with g as  *)
(*     above and a < Re s0 < b, then the integral along Re s = b minus the   *)
(*     integral along Re s = a is 2 pi g(s0).                                *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE: the same with the pole given  *)
(*     by its residue, (s - s0) f(s) --> r at s0: the difference is 2 pi r.  *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT_POLES: the same for f = g + the sum of     *)
(*     finitely many terms r i / (s - p i) with a < Re(p i) < b: the         *)
(*     difference is 2 pi times the sum of the r i.                          *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT_GEN: in general, if the integrals of f     *)
(*     around the rectangles with corners a -+ i y, b +- i y are 2 pi i r    *)
(*     for all large y, the difference is 2 pi r.                            *)
(*   VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER: if |f(s)| <= C exp(D |Im s|) *)
(*     in the strip and |f(s)| (1 + Im(s)^2) <= B on the two lines, then f   *)
(*     is absolutely integrable along both lines and the integrals agree.    *)
(*                                                                           *)
(* The Phragmen-Lindelof principle for a strip:                              *)
(*   PHRAGMEN_LINDELOF_VERTICAL_STRIP: if f is continuous on the closed      *)
(*     strip, holomorphic on the open strip, |f(s)| <= C exp(D |Im s|) in    *)
(*     the strip and |f| <= B on the two boundary lines, then |f| <= B in    *)
(*     the strip.                                                            *)
(*   PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW: if instead                        *)
(*     |f(s)| (1 + |Im s|)^n <= B on the two lines, then                     *)
(*     |f(s)| (1 + |Im s|)^n <= (2 (b - a + 1))^n B in the strip.            *)
(*   VERTICAL_STRIP_DECAY: hence, if |f(s)| (1 + |Im s|) is bounded on the   *)
(*     two lines, f tends to 0 in the strip.                                 *)
(*                                                                           *)
(* The gamma function in vertical strips. The bound |Gamma(z)| <= Gamma(Re   *)
(* z) for Re z > 0 and the decay of |Gamma(z)| (1 + Im(z)^2) in vertical     *)
(* strips and on vertical lines are in the first part of this file, and      *)
(* |Gamma(1/2 + i t)|^2 = 2 pi / (exp(pi t) + exp(-pi t)) is in              *)
(* Multivariate/gamma.ml. Here: ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE,  *)
(* ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE: Gamma is absolutely       *)
(* integrable along every vertical line that avoids its poles, also after    *)
(* multiplication by a bounded continuous function. NORM_CGAMMA_EXP_DECAY:   *)
(* |Gamma(z)| <= 3 (|z| + n + 2)^(n + 1) exp(-pi |Im z| / 2) for 1/2 <= Re z *)
(* <= 3/2 + n. CGAMMA_EXP_DECAY_VERTICAL_STRIP: in every strip a <= Re z <=  *)
(* b there are C and n with |Gamma(z)| <= C (1 + |Im z|)^n exp(-pi |Im z| /  *)
(* 2) for |Im z| >= 1.                                                       *)
(*                                                                           *)
(* The Cahen-Mellin integral (HAS_INTEGRAL_CAHEN_MELLIN, with                *)
(* ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN): for x > 0 and c > 0,                 *)
(*   integral over t of Gamma(c + i t) x^(-(c + i t)) = 2 pi exp(-x).        *)
(*                                                                           *)
(* Mellin inversion for exponential series, the inverse of MELLIN_EXP_SERIES *)
(* above (MELLIN_INVERSION_EXP_SERIES): if l n > 0 and the sum of the |c n|  *)
(* / (l n)^x is finite for an x > 0, then for y > 0 integral over t of       *)
(* Gamma(z) (sum c n / (l n)^z) y^(-z), z = x + i t, = 2 pi sum c n exp(-l n *)
(* y) with absolute integrability. MELLIN_INVERSION_DIRICHLET_SERIES is the  *)
(* case l n = l * n of a Dirichlet series, where the Mellin transform is     *)
(* Gamma(s) (sum a n / n^s) / l^s.                                           *)
(*                                                                           *)
(* The converse of Hecke's lemma (HECKE_MELLIN_GEN above derives a           *)
(* functional equation from a relation f(t) + A = e t^(-k) (g(1/t) + B)),    *)
(* the analytic core of converse theorems: HECKE_MELLIN_CONVERSE: let L be   *)
(* entire with |L(z)| <= C exp(D |Im z|) in every vertical strip, and on a   *)
(* line Re z = x > 0 of absolute convergence let L(z) = Gamma(z) sum a n /   *)
(* (l n)^z, L(k - z) = e Gamma(z) sum b n / (m n)^z. Then for all y > 0 sum  *)
(* a n exp(-l n y) = e y^(-k) sum b n exp(-m n / y).                         *)
(* HECKE_MELLIN_CONVERSE_GEN: the same with constant terms: if X(z) - A / z  *)
(* - e B / (k - z) and X(k - z) - A / (k - z) - e B / z take the place of    *)
(* L(z) and L(k - z), with X entire of finite order in vertical strips and k *)
(* < x, then sum a n exp(-l n y) + A = e y^(-k) (sum b n exp(-m n / y) + B). *)
(* HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES: the first statement for two       *)
(* Dirichlet series: if La, Lb agree for Re s >= c with Gamma(s) (sum a n /  *)
(* n^s) / l^s and Gamma(s) (sum b n / n^s) / l^s, La is entire of finite     *)
(* order in vertical strips and La(k - s) = e Lb(s), then sum a n exp(-l n   *)
(* y) = e y^(-k) sum b n exp(-l n / y).                                      *)
(* HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES: the second statement for two  *)
(* Dirichlet series. BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER: a function    *)
(* that is bounded in every vertical strip satisfies |f(s)| <= C exp(D |Im   *)
(* s|) there (it is of finite order in vertical strips, the hypothesis of    *)
(* these theorems and of VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER).         *)
(*                                                                           *)
(* Method. A rectangle with sides parallel to the axes is the interval       *)
(* interval[Cx a + ii * Cx c,Cx b + ii * Cx d] of the plane, and Cauchy's    *)
(* theorem and integral formula for convex sets apply to its boundary; the   *)
(* integrals along the two horizontal sides tend to 0. The Phragmen-Lindelof *)
(* principle is the maximum modulus theorem for f(s) exp(e s^2) on           *)
(* rectangles, with e tending to 0, and the polynomial version applies it to *)
(* f(s) (s - b - 1)^n. For the gamma function, Euler's integral gives        *)
(* |Gamma(z)| <= Gamma(Re z), and Gamma(z + 2) = z (z + 1) Gamma(z) gives    *)
(* the decay like 1 / (1 + Im(z)^2) (the first part of this file), which is  *)
(* all that is used below; the exponential decay comes from the reflection   *)
(* formula on the line Re z = 1/2 (Multivariate/gamma.ml) and the            *)
(* Phragmen-Lindelof principle applied to Gamma(z) exp(-+ i pi z / 2) / (z + *)
(* 1) on the strip 1/2 <= Re z <= 3/2, without Stirling's formula. The       *)
(* Cahen-Mellin integral is computed on the line Re s = 1/2, which is moved  *)
(* to Re s = 1/2 - n across the poles 0, -1, ..., 1 - n with the residues    *)
(* (-x)^j / j!; the integral along Re s = 1/2 - n is at most a constant      *)
(* times (2 x)^n / n!. Mellin inversion integrates the series termwise       *)
(* (ABSOLUTELY_INTEGRABLE_SERIES). In the converse of Hecke's lemma the line *)
(* Re z = x of Mellin inversion for the first series is moved to Re z = k -  *)
(* x, where z |-> k - z and t |-> -t turn the integral into the Mellin       *)
(* inversion integral of the second series at 1 / y. The path around a       *)
(* rectangle and its winding number are in Multivariate/cauchy.ml.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The general principle of moving a vertical line: if the integrals of f    *)
(* around the rectangles with corners a -+ i y and b +- i y are 2 pi i r for *)
(* all large y, the integrals of f along the lines Re s = b and Re s = a     *)
(* differ by 2 pi r. Then the cases of Cauchy's theorem and of simple poles. *)
(* ------------------------------------------------------------------------- *)

let VERTICAL_LINE_INTEGRAL_SHIFT_GEN = prove
 (`!f a b r.
        a <= b /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e) /\
        (?h. !y. h <= y
                 ==> (f has_path_integral Cx(&2 * pi) * ii * r)
                     (linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
                      linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
                      linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
                      linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))))
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * r`,
  let lemma1 = prove
   (`!f p q r s c.
        (f has_path_integral c)
        (linepath(p,q) ++ linepath(q,r) ++ linepath(r,s) ++ linepath(s,p))
        ==> f path_integrable_on linepath(p,q) /\
            f path_integrable_on linepath(q,r) /\
            f path_integrable_on linepath(r,s) /\
            f path_integrable_on linepath(s,p) /\
            path_integral (linepath(p,q)) f + path_integral (linepath(q,r)) f +
            path_integral (linepath(r,s)) f + path_integral (linepath(s,p)) f =
            c`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
    SIMP_TAC[PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
             PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
             PATHFINISH_LINEPATH] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
                 VALID_PATH_LINEPATH; PATHSTART_JOIN; PATHFINISH_JOIN;
                 PATHSTART_LINEPATH; PATHFINISH_LINEPATH])
  and lemma2 = prove
   (`(!f a b y e.
        a <= b /\ &0 < e /\
        (!s. a <= Re s /\ Re s <= b /\ Im s = y ==> norm(f s) < e) /\
        f path_integrable_on linepath(Cx a + ii * Cx y,Cx b + ii * Cx y)
        ==> norm(path_integral
                  (linepath(Cx a + ii * Cx y,Cx b + ii * Cx y)) f)
            <= e * (b - a)) /\
     (!f a b y e.
        a <= b /\ &0 < e /\
        (!s. a <= Re s /\ Re s <= b /\ Im s = y ==> norm(f s) < e) /\
        f path_integrable_on linepath(Cx b + ii * Cx y,Cx a + ii * Cx y)
        ==> norm(path_integral
                  (linepath(Cx b + ii * Cx y,Cx a + ii * Cx y)) f)
            <= e * (b - a))`,
    CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `b - a = norm((Cx b + ii * Cx y) - (Cx a + ii * Cx y))`
      SUBST1_TAC;
      SUBGOAL_THEN
       `b - a = norm((Cx a + ii * Cx y) - (Cx b + ii * Cx y))`
      SUBST1_TAC] THEN
    TRY(REWRITE_TAC[COMPLEX_RING `(x + z) - (w + z):complex = x - w`;
                    GSYM CX_SUB; COMPLEX_NORM_CX] THEN
        ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_BOUND_LINEPATH THEN
    EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[HAS_PATH_INTEGRAL_INTEGRAL; REAL_LT_IMP_LE] THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
    REWRITE_TAC[GSYM COMPLEX_TRAD; RE; IM] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ia")
   (CONJUNCTS_THEN2 (LABEL_TAC "ib") (CONJUNCTS_THEN2 (LABEL_TAC "dec")
     (X_CHOOSE_THEN `h0:real` (LABEL_TAC "rect")))))) THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. integral (interval[lift(--(&n)),lift(&n)])
                 (\t. (f:complex->complex)(Cx b + ii * Cx(drop t))) -
        integral (interval[lift(--(&n)),lift(&n)])
                 (\t. f(Cx a + ii * Cx(drop t)))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC[LIM_INTEGRAL_UNIV_1]; ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "dec" (MP_TAC o SPEC `e / (&2 * (b - a) + &2)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:real`) THEN
  MP_TAC(SPEC `max (&1) (max h h0)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ h <= &n /\ h0 <= &n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `N:num <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (\t. f(Cx x + ii * Cx(drop t))) integrable_on (:real^1)
        ==> (f has_path_integral
             ii * integral (interval[lift(--(&n)),lift(&n)])
                           (\t. f(Cx x + ii * Cx(drop t))))
            (linepath(Cx x + ii * Cx(--(&n)),Cx x + ii * Cx(&n)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_VERTICAL_LINEPATH THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE o
    MATCH_MP HAS_PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  REMOVE_THEN "rect" (MP_TAC o SPEC `&n`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP lemma1) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `a:real`; `b:real`; `--(&n)`;
                `e / (&2 * (b - a) + &2)`] (CONJUNCT1 lemma2)) THEN
  MP_TAC(SPECL [`f:complex->complex`; `a:real`; `b:real`; `&n`;
                `e / (&2 * (b - a) + &2)`] (CONJUNCT2 lemma2)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q /\ r) /\ (s /\ t ==> u)
    ==> ((p /\ q ==> s) ==> (p /\ r ==> t) ==> u)`) THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * e / (&2 * (b - a) + &2) * (b - a) < e`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 * e / d * x = (e * &2 * x) / d`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH
     `a <= b ==> &0 < &2 * (b - a) + &2`] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[dist] THEN
  SPEC_TAC(`integral (interval[lift(--(&n)),lift(&n)])
              (\t. (f:complex->complex)(Cx b + ii * Cx(drop t)))`,
           `vb:complex`) THEN
  SPEC_TAC(`integral (interval[lift(--(&n)),lift(&n)])
              (\t. (f:complex->complex)(Cx a + ii * Cx(drop t)))`,
           `va:complex`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REPEAT DISCH_TAC THEN MP_TAC th) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `p + ii * vb + q + --(ii * va) = Cx(&2 * pi) * ii * r
    ==> (vb - va) - Cx(&2 * pi) * r = ii * (p + q)`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_II; REAL_MUL_LID] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!d. norm(q:complex) <= d /\ norm(p:complex) <= d /\ &2 * d < e
        ==> norm(p + q) < e`) THEN
  EXISTS_TAC `e / (&2 * (b - a) + &2) * (b - a)` THEN ASM_REWRITE_TAC[]);;

let VERTICAL_LINE_INTEGRAL_SHIFT = prove
 (`!f a b.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            integral (:real^1) (\t. f(Cx b + ii * Cx(drop t)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING `y - x = Cx(&2 * pi) * Cx(&0) ==> x = y`) THEN
  MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `&0` THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `--y:real`; `y:real`] RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
  MAP_EVERY EXISTS_TAC
   [`interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]`; `{}:complex->bool`] THEN
  ASM_REWRITE_TAC[CONVEX_INTERVAL; FINITE_EMPTY; DIFF_EMPTY;
                  INTERIOR_CLOSED_INTERVAL] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET)) THEN
    SIMP_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_INTERVAL_CX_II] THEN
    STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{s | a < Re s /\ Re s < b}` THEN
    ASM_REWRITE_TAC[OPEN_VERTICAL_STRIP; IN_ELIM_THM];
    ASM SET_TAC[]]);;

let VERTICAL_LINE_INTEGRAL_SHIFT_POLE = prove
 (`!f g a b s0.
        a < Re s0 /\ Re s0 < b /\
        g continuous_on {s | a <= Re s /\ Re s <= b} /\
        g holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b /\ ~(s = s0) ==> f s = g s / (s - s0)) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * g s0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `abs(Im s0) + &1` THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `--y:real`; `y:real`] RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `s0 IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_CX_II] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`;
    `interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]`;
    `{}:complex->bool`;
    `linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
     linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
     linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
     linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))`;
    `s0:complex`] CAUCHY_INTEGRAL_FORMULA_CONVEX) THEN
  ASM_REWRITE_TAC[CONVEX_INTERVAL; FINITE_EMPTY; DIFF_EMPTY;
                  INTERIOR_CLOSED_INTERVAL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      SIMP_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM];
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_INTERVAL_CX_II] THEN
      STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | a < Re s /\ Re s < b}` THEN
      ASM_REWRITE_TAC[OPEN_VERTICAL_STRIP; IN_ELIM_THM];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `--y:real`; `y:real`; `s0:complex`]
    WINDING_NUMBER_RECTANGLE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_EQ) THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y] /\
    ~(w IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_INTERVAL_CX_II] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `s0 IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)` THEN
  ASM_REWRITE_TAC[IN_INTERVAL_CX_II]);;

let VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE = prove
 (`!f a b s0 r.
        a < Re s0 /\ Re s0 < b /\
        f continuous_on ({s | a <= Re s /\ Re s <= b} DELETE s0) /\
        f holomorphic_on ({s | a < Re s /\ Re s < b} DELETE s0) /\
        ((\s. (s - s0) * f s) --> r) (at s0) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * r`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g = \s. if s = s0 then r else (s - s0) * (f:complex->complex) s` THEN
  SUBGOAL_THEN `(g:complex->complex) s0 = r` (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_POLE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!s. ~(s = s0) ==> (g:complex->complex) s = (s - s0) * f s`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:complex->complex) continuous_on {s | a <= Re s /\ Re s <= b}`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z:complex = s0` THENL
     [MATCH_MP_TAC CONTINUOUS_AT_WITHIN THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT] THEN
      SUBGOAL_THEN `(g:complex->complex) s0 = r` SUBST1_TAC THENL
       [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\s. (s - s0) * (f:complex->complex) s`; `&1`] THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `w:complex` THEN
      REWRITE_TAC[GSYM DIST_NZ] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`g:complex->complex`; `z:complex`;
      `{s | a <= Re s /\ Re s <= b}`;
      `{s | a <= Re s /\ Re s <= b} DELETE s0`]
     CONTINUOUS_WITHIN_OPEN_IN) THEN
    ASM_SIMP_TAC[IN_DELETE; OPEN_IN_DELETE; OPEN_IN_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(g:complex->complex) continuous_on
      ({s | a <= Re s /\ Re s <= b} DELETE s0)`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\s. (s - s0) * (f:complex->complex) s` THEN
      ASM_SIMP_TAC[IN_DELETE] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST;
                   ETA_AX];
      REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NO_ISOLATED_SINGULARITY THEN EXISTS_TAC `{s0:complex}` THEN
    REWRITE_TAC[OPEN_VERTICAL_STRIP; FINITE_SING] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SET_RULE `s DIFF {a:complex} = s DELETE a`] THEN
      MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC `\s. (s - s0) * (f:complex->complex) s` THEN
      ASM_SIMP_TAC[IN_DELETE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                   HOLOMORPHIC_ON_CONST; ETA_AX]];
    X_GEN_TAC `s:complex` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(s:complex = s0)` THEN CONV_TAC COMPLEX_FIELD]);;

let VERTICAL_LINE_INTEGRAL_SHIFT_POLES = prove
 (`!f g (p:A->complex) r k a b.
        a <= b /\ FINITE k /\
        (!i. i IN k ==> a < Re(p i) /\ Re(p i) < b) /\
        g continuous_on {s | a <= Re s /\ Re s <= b} /\
        g holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b /\ (!i. i IN k ==> ~(s = p i))
             ==> f s = g s + vsum k (\i. r i / (s - p i))) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * vsum k r`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?M. !i:A. i IN k ==> abs(Im(p i:complex)) < M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (p:A->complex) k` FINITE_IMP_BOUNDED) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; bounded; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `M + &1` THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(p:A->complex) i` COMPLEX_NORM_GE_RE_IM) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `abs M` THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `--y:real`; `y:real`] RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!i:A. i IN k
          ==> p i IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_INTERVAL_CX_II] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
      can (find_term ((=) `M:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\s. (g:complex->complex) s + vsum k (\i:A. r i / (s - p i))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y] /\
      ~(w IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]` THEN
      SIMP_TAC[IN_INTERVAL_CX_II];
      UNDISCH_TAC
       `w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]` THEN
      SIMP_TAC[IN_INTERVAL_CX_II];
      X_GEN_TAC `i:A` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~((p:A->complex) i IN
          interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2 * pi) * ii * vsum k (r:A->complex) =
    Cx(&0) + vsum k (\i. Cx(&2 * pi) * ii * r i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ADD_LID; VSUM_COMPLEX_LMUL]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
    MAP_EVERY EXISTS_TAC
     [`interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]`;
      `{}:complex->bool`] THEN
    ASM_REWRITE_TAC[CONVEX_INTERVAL; FINITE_EMPTY; DIFF_EMPTY;
                    INTERIOR_CLOSED_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      SIMP_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM];
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_INTERVAL_CX_II] THEN
      STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s | a < Re s /\ Re s < b}` THEN
      ASM_REWRITE_TAC[OPEN_VERTICAL_STRIP; IN_ELIM_THM];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\s:complex. (r:A->complex) i`;
    `interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]`;
    `{}:complex->bool`;
    `linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
     linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
     linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
     linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))`;
    `(p:A->complex) i`] CAUCHY_INTEGRAL_FORMULA_CONVEX) THEN
  ASM_SIMP_TAC[CONVEX_INTERVAL; FINITE_EMPTY; DIFF_EMPTY;
               INTERIOR_CLOSED_INTERVAL; CONTINUOUS_ON_CONST;
               COMPLEX_DIFFERENTIABLE_CONST] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
      can (find_term ((=) `interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `--y:real`; `y:real`; `(p:A->complex) i`]
    WINDING_NUMBER_RECTANGLE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
      can (find_term ((=) `interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_CX_II];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; CX_MUL; GSYM COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The Phragmen-Lindelof principle for a vertical strip: a function of       *)
(* finite order in the strip that is bounded by B on the two boundary lines  *)
(* is bounded by B in the strip. The maximum modulus theorem is applied to   *)
(* f(s) exp(e s^2) on rectangles, and then e tends to 0. Polynomial decay    *)
(* on the two lines propagates to the strip, and decay like                  *)
(* 1 / (1 + |Im s|) there gives uniform decay.                               *)
(* ------------------------------------------------------------------------- *)

let PHRAGMEN_LINDELOF_VERTICAL_STRIP = prove
 (`!f a b B C D.
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b ==> norm(f s) <= B)
        ==> !s. a <= Re s /\ Re s <= b ==> norm(f s) <= B`,
  let lemma1 = prove
   (`!x y k. &0 <= y /\ &0 <= k /\ (!e. &0 < e ==> x <= y * exp(e * k))
             ==> x <= y`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = &0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `y = &0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < y /\ &0 < k` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < x / y /\ &0 < log(x / y)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `log(x / y) / (&2 * k)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log(x / y) / (&2 * k) * k = log(x / y) / &2` SUBST1_TAC
    THENL [UNDISCH_TAC `&0 < k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y * e < x ==> x <= y * e ==> F`) THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `y * exp(log(x / y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LT] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[EXP_LOG] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD])
  and lemma2 = prove
   (`!c d e eps. &0 < e /\ &0 < eps
                 ==> ?h. &1 <= h /\
                         !t. h <= t ==> c * exp(d * t - e * t pow 2) <= eps`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `max (&1) (max ((abs d + &1) / e) (abs c / eps + &1))` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs d + &1 <= e * t` ASSUME_TAC THENL
     [UNDISCH_TAC `(abs d + &1) / e <= t` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `d * t - e * t pow 2 <= --t` ASSUME_TAC THENL
     [MP_TAC(SPECL [`abs d + &1`; `e * t:real`; `t:real`] REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`d:real`; `abs d`; `t:real`] REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[REAL_ARITH `d <= abs d`] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs c < eps * (&1 + t)` ASSUME_TAC THENL
     [UNDISCH_TAC `abs c / eps + &1 <= t` THEN
      ASM_SIMP_TAC[REAL_ARITH `x / e + &1 <= t <=> x / e <= t - &1`;
                   REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs c * exp(--t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs c * exp(d * t - e * t pow 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_MONO_LE]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_NEG; GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eps * (&1 + t)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_EXP_LE_X; REAL_LT_IMP_LE])
  and lemma3 = prove
   (`!e w. Re(Cx e * w * w) = e * (Re w pow 2 - Im w pow 2)`,
    REWRITE_TAC[RE_MUL_CX; complex_mul; RE; REAL_POW_2] THEN
    REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:complex->complex)(Cx a))` THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RE_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[REAL_ARITH `~(x <= B) ==> &0 < (x - B) / &2`;
                     REAL_ARITH `x <= B + (x - B) / &2 ==> x <= B`]
    `(!d. &0 < d ==> x <= B + d) ==> x <= B`) THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. a <= Re w /\ Re w <= b ==> Re w pow 2 <= (abs a + abs b) pow 2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `M = (abs a + abs b) pow 2` THEN
  MATCH_MP_TAC lemma1 THEN
  EXISTS_TAC `M - (Re s pow 2 - Im s pow 2)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= M /\ &0 <= y ==> &0 <= M - (x - y)`) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`C:real`; `D:real`; `e:real`; `B + d:real`] lemma2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `h = max h0 (abs(Im s) + &1)` THEN
  SUBGOAL_THEN `h0 <= h /\ abs(Im s) + &1 <= h` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. (f:complex->complex) w * cexp(Cx e * w * w)`;
                 `interval[Cx a + ii * Cx(--h),Cx b + ii * Cx h]`;
                 `(B + d) * exp(e * M)`] MAXIMUM_MODULUS_FRONTIER) THEN
  REWRITE_TAC[BOUNDED_INTERVAL; INTERIOR_CLOSED_INTERVAL; CLOSURE_INTERVAL;
              FRONTIER_CLOSED_INTERVAL; IN_DIFF; IN_INTERVAL_CX_II] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          HOLOMORPHIC_ON_SUBSET)) THEN
        SIMP_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM];
        MATCH_MP_TAC(REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        EXISTS_TAC `(:complex)` THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CEXP; IN_UNIV] THEN
        SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_ID]];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        SIMP_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM];
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        MATCH_MP_TAC(REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        EXISTS_TAC `(:complex)` THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CEXP; IN_UNIV] THEN
        SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_ID]];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; lemma3] THEN
      SUBGOAL_THEN `exp(e * Re z pow 2) <= exp(e * M)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `exp(e * (Re z pow 2 - Im z pow 2)) <= exp(e * Re z pow 2)`
      ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
        REWRITE_TAC[REAL_LE_POW_2];
        ALL_TAC] THEN
      ASM_CASES_TAC `Re z = a \/ Re z = b` THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN
          ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `abs(Im z) = h` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(C * exp(D * h)) * exp(e * (Re z pow 2 - Im z pow 2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
          check (fun th -> can (find_term ((=) `C:real`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `Im z pow 2 = h pow 2` SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_POW2_ABS];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(C * exp(D * h)) * exp(e * (Re z pow 2 - h pow 2)) =
        (C * exp(D * h - e * h pow 2)) * exp(e * Re z pow 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(B + d) * exp(e * Re z pow 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; lemma3] THEN
  SPEC_TAC(`Re s pow 2 - Im s pow 2`,`q:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_EXP_SUB] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_EXP_POS_LT]);;

let PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW = prove
 (`!f a b B C D n.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + abs(Im s)) pow n <= B)
        ==> !s. a <= Re s /\ Re s <= b
                ==> norm(f s) * (&1 + abs(Im s)) pow n
                    <= (&2 * (b - a + &1)) pow n * B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. a <= Re s /\ Re s <= b
        ==> norm(s - Cx(b + &1)) <= (b - a + &1) * (&1 + abs(Im s)) /\
            &1 + abs(Im s) <= &2 * norm(s - Cx(b + &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:complex` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(Re(s - Cx(b + &1))) + abs(Im(s - Cx(b + &1)))` THEN
      REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
      MP_TAC(SPECL [`b - a:real`; `abs(Im s)`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `s - Cx(b + &1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_RZERO] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. (f:complex->complex) s * (s - Cx(b + &1)) pow n`;
                 `a:real`; `b:real`; `(b - a + &1) pow n * B`;
                 `C * (b - a + &1) pow n`; `D + &n`]
    PHRAGMEN_LINDELOF_VERTICAL_STRIP) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
      X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(C * (b - a + &1) pow n) * exp((D + &n) * abs(Im s)) =
        (C * exp(D * abs(Im s))) *
        ((b - a + &1) * exp(abs(Im s))) pow n`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N; REAL_ADD_RDISTRIB;
                    REAL_EXP_ADD] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(b - a + &1) * (&1 + abs(Im s))` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `a <= Re s /\ Re s <= b` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((f:complex->complex) s) *
                  ((b - a + &1) * (&1 + abs(Im s))) pow n` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE];
        REWRITE_TAC[REAL_POW_MUL; REAL_ARITH
         `x * k * y:real = k * x * y`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((f:complex->complex) s) *
              (&2 * norm(s - Cx(b + &1))) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `x * t * y:real = t * x * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]]);;

let VERTICAL_STRIP_DECAY = prove
 (`!f a b B C D.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + abs(Im s)) <= B)
        ==> !e. &0 < e
                ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                            ==> norm(f s) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `a:real`; `b:real`; `B:real`; `C:real`; `D:real`;
    `1`] PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `abs((&2 * (b - a + &1)) * B) / e` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm((f:complex->complex) s) * (&1 + abs(Im s)) <
    e * (&1 + abs(Im s))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(&2 * (b - a + &1)) * B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs((&2 * (b - a + &1)) * B) / e <= abs(Im s)` THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[REAL_LT_RMUL_EQ; REAL_ARITH `&0 < &1 + abs x`]]);;

(* ------------------------------------------------------------------------- *)
(* Functions on the line with |f(t)| <= C / (1 + t^2), integrals along       *)
(* vertical lines of functions that decay in this way, and moving the line   *)
(* for a function of finite order in the strip.                              *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY = prove
 (`!f:real^1->real^N C.
        f measurable_on (:real^1) /\
        (!t. norm(f t) <= C / (&1 + drop t pow 2))
        ==> f absolutely_integrable_on (:real^1) /\
            norm(integral (:real^1) f) <= C * pi`,
  let lemma = prove
   (`!C. ((\t. C % lift(inv(&1 + drop t pow 2))) has_integral C % lift pi)
         (:real^1)`,
    GEN_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    MP_TAC HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE THEN
    REWRITE_TAC[has_real_integral; o_DEF; IMAGE_LIFT_UNIV]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC
      MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\t. C % lift(inv(&1 + drop t pow 2))` THEN
    ASM_REWRITE_TAC[DROP_CMUL; LIFT_DROP; GSYM real_div] THEN
    MESON_TAC[lemma; integrable_on];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `drop(integral (:real^1) (\t. C % lift(inv(&1 + drop t pow 2))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
      ASM_REWRITE_TAC[DROP_CMUL; LIFT_DROP; GSYM real_div] THEN
      MESON_TAC[lemma; integrable_on];
      REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE (SPEC `C:real` lemma)] THEN
      REWRITE_TAC[DROP_CMUL; LIFT_DROP; REAL_LE_REFL]]]);;

let ABSOLUTELY_INTEGRABLE_VERTICAL_LINE = prove
 (`!f:complex->real^N x C.
        f continuous_on {s | Re s = x} /\
        (!s. Re s = x ==> norm(f s) * (&1 + Im s pow 2) <= C)
        ==> (\t. f(Cx x + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            norm(integral (:real^1) (\t. f(Cx x + ii * Cx(drop t))))
            <= C * pi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    SUBGOAL_THEN
     `(\t. f(Cx x + ii * Cx(drop t))) =
      (f:complex->real^N) o (\t. Cx x + ii * Cx(drop t))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      REWRITE_TAC[GSYM COMPLEX_TRAD; RE]];
    X_GEN_TAC `t:real^1` THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_POW_2;
             REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx x + ii * Cx(drop t)`) THEN
    REWRITE_TAC[GSYM COMPLEX_TRAD; RE; IM]]);;

let VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER = prove
 (`!f a b B C D.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + Im s pow 2) <= B)
        ==> (\t. f(Cx a + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            (\t. f(Cx b + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            integral (:real^1) (\t. f(Cx b + ii * Cx(drop t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c = a \/ c = b
        ==> (\t. (f:complex->complex)(Cx c + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `c:real`; `B:real`]
      ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MATCH_MP_TAC VERTICAL_STRIP_DECAY THEN
  MAP_EVERY EXISTS_TAC [`&2 * B`; `C:real`; `D:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((f:complex->complex) s) * &2 * (&1 + Im s pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(SPEC `abs(Im s) - &1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `Im s` REAL_POW2_ABS) THEN
    MP_TAC(SPEC `Im s` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `s:complex` o
      check (fun th -> can (find_term ((=) `B:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Absolute integrability of the gamma function along the vertical lines     *)
(* that avoid the poles. (The bounds in vertical strips, |Gamma(z)| <=       *)
(* Gamma(Re z) for Re z > 0 and the decay like 1 / (1 + Im(z)^2), are in the *)
(* first part of this file and in Multivariate/gamma.ml.)                    *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE = prove
 (`!g x B.
        (!n. ~(x + &n = &0)) /\
        g continuous_on {s | Re s = x} /\
        (!s. Re s = x ==> norm(g s) <= B)
        ==> (\t. cgamma(Cx x + ii * Cx(drop t)) *
                 g(Cx x + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o MATCH_MP CGAMMA_DECAY_VERTICAL_LINE) THEN
  MP_TAC(ISPECL [`\s. cgamma s * (g:complex->complex) s`; `x:real`;
                 `C * B:real`] ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(SPEC `Im s` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

let ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE = prove
 (`!x. (!n. ~(x + &n = &0))
       ==> (\t. cgamma(Cx x + ii * Cx(drop t)))
           absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:complex. Cx(&1)`; `x:real`; `&1`]
    ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE) THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_CONST; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  REAL_LE_REFL; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Exponential decay of the gamma function in vertical strips, without       *)
(* Stirling's formula: the reflection formula gives                          *)
(* |Gamma(1/2 + i t)|^2 = 2 pi / (exp(pi t) + exp(-pi t))                    *)
(* (NORM_CGAMMA_HALF_LINE and NORM_CGAMMA_HALF_LINE_BOUND of                 *)
(* Multivariate/gamma.ml), the recurrence carries this to the line           *)
(* Re z = 3/2, and the Phragmen-Lindelof principle is applied to             *)
(* Gamma(z) exp(-+ i pi z / 2) / (z + 1) on the strip between the two lines. *)
(* The recurrence then gives all other strips.                               *)
(* ------------------------------------------------------------------------- *)

let NORM_CGAMMA_EXP_DECAY = prove
 (`!n z. &1 / &2 <= Re z /\ Re z <= &3 / &2 + &n
         ==> norm(cgamma z) <=
             &3 * (norm z + &n + &2) pow (n + 1) *
             exp(--(pi / &2) * abs(Im z))`,
  let lemma = prove
   (`!c. abs c = pi / &2
         ==> !z. &1 / &2 <= Re z /\ Re z <= &3 / &2
                 ==> norm(cgamma z) <=
                     &3 * norm(z + Cx(&1)) * exp(c * Im z)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. cgamma z * cexp(ii * Cx c * z) / (z + Cx(&1))`;
      `&1 / &2`; `&3 / &2`; `&3`; `gamma(&1 / &2) + gamma(&3 / &2)`;
      `pi / &2`] PHRAGMEN_LINDELOF_VERTICAL_STRIP) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; NORM_CEXP; RE_MUL_II;
                IM_MUL_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN
     `(\z. cgamma z * cexp(ii * Cx c * z) / (z + Cx(&1))) holomorphic_on
      {z | &0 < Re z}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
        DISCH_TAC THEN X_GEN_TAC `n:num` THEN
        DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
        MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
          EXISTS_TAC `(:complex)` THEN
          REWRITE_TAC[HOLOMORPHIC_ON_CEXP; IN_UNIV] THEN
          SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                   HOLOMORPHIC_ON_ID];
          SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
                   HOLOMORPHIC_ON_CONST];
          REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
          DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
          REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!s. &1 / &2 <= Re s ==> &1 <= norm(s + Cx(&1))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `s + Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. &1 / &2 <= Re s
          ==> exp(--(c * Im s)) / norm(s + Cx(&1)) <=
              exp(pi / &2 * abs(Im s))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(pi / &2 * abs(Im s)) * &1` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_RID; REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC(REAL_ARITH
         `abs(c * t) = p * abs t ==> --(c * t) <= p * abs t`) THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          HOLOMORPHIC_ON_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          HOLOMORPHIC_ON_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
        X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NORM_CGAMMA_VERTICAL_STRIP THEN
          ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_DIV THEN
          REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE]];
        ALL_TAC] THEN
      X_GEN_TAC `s:complex` THEN STRIP_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `(&3 * exp(--(pi / &2) * abs(Im s))) *
          exp(pi / &2 * abs(Im s))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC NORM_CGAMMA_HALF_LINE_BOUND THEN
            ASM_REWRITE_TAC[];
            MATCH_MP_TAC REAL_LE_DIV THEN
            REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE];
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
          REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
          REWRITE_TAC[REAL_ARITH `--(p / &2) * t + p / &2 * t = &0`;
                      REAL_EXP_0] THEN
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `cgamma s = (s - Cx(&1)) * cgamma(s - Cx(&1))`
      SUBST1_TAC THENL
       [MP_TAC(SPEC `s - Cx(&1)` CGAMMA_RECURRENCE) THEN
        REWRITE_TAC[COMPLEX_RING `s - Cx(&1) + Cx(&1) = s`] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `Re`) THEN
        REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      SUBGOAL_THEN
       `norm(cgamma(s - Cx(&1))) <= &3 * exp(--(pi / &2) * abs(Im s))`
      ASSUME_TAC THENL
       [MP_TAC(SPEC `s - Cx(&1)` NORM_CGAMMA_HALF_LINE_BOUND) THEN
        REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_RZERO] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `norm(s - Cx(&1)) <= norm(s + Cx(&1))` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
        REWRITE_TAC[ARITH_EQ; NORM_POS_LE; COMPLEX_SQNORM; RE_SUB; RE_ADD;
                    IM_SUB; IM_ADD; RE_CX; IM_CX] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&1 <= norm(s + Cx(&1))` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(norm(s + Cx(&1)) * norm(cgamma(s - Cx(&1)))) *
        exp(--(c * Im s)) / norm(s + Cx(&1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
          MATCH_MP_TAC REAL_LE_DIV THEN
          REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(norm(s + Cx(&1)) * norm(cgamma(s - Cx(&1)))) *
        exp(--(c * Im s)) / norm(s + Cx(&1)) =
        norm(cgamma(s - Cx(&1))) * exp(--(c * Im s))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&1 <= norm(s + Cx(&1))` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(&3 * exp(--(pi / &2) * abs(Im s))) * exp(pi / &2 * abs(Im s))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[NORM_POS_LE; REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC(REAL_ARITH
         `abs(c * t) = p * abs t ==> --(c * t) <= p * abs t`) THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL];
        REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
        REWRITE_TAC[REAL_ARITH `--(p / &2) * t + p / &2 * t = &0`;
                    REAL_EXP_0] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= norm(z + Cx(&1))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `exp(c * Im z) * exp(--(c * Im z)) = &1` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ARITH `x + --x = &0`;
                  REAL_EXP_0];
      ALL_TAC] THEN
    MP_TAC(SPEC `c * Im z` REAL_EXP_POS_LT) THEN
    SPEC_TAC(`exp(--(c * Im z))`,`E2:real`) THEN
    SPEC_TAC(`exp(c * Im z)`,`E3:real`) THEN
    SPEC_TAC(`norm(z + Cx(&1))`,`N:real`) THEN
    SPEC_TAC(`norm(cgamma z)`,`G:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `G:real = (G * E2 / N) * (N * E3)` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD
       `&1 <= N /\ E3 * E2 = &1 ==> G = (G * E2 / N) * N * E3`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]) in
  INDUCT_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_ADD_RID] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `&3 * norm(z + Cx(&1)) * exp(--(pi / &2) * abs(Im z))` THEN
    CONJ_TAC THENL
     [DISJ_CASES_TAC(REAL_ARITH `&0 <= Im z \/ Im z <= &0`) THENL
       [MP_TAC(SPEC `--(pi / &2)` lemma);
        MP_TAC(SPEC `pi / &2` lemma)] THEN
      (ANTS_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
       DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
       AP_TERM_TAC THEN AP_TERM_TAC THEN
       ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`;
                    REAL_ARITH `x <= &0 ==> abs x = --x`] THEN
       REAL_ARITH_TAC);
      REWRITE_TAC[ADD_CLAUSES; REAL_POW_1; REAL_ADD_LID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MP_TAC(ISPECL [`z:complex`; `Cx(&1)`] NORM_TRIANGLE) THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= norm(z:complex) /\ &0 <= &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NORM_POS_LE; REAL_POS]; ALL_TAC] THEN
  ASM_CASES_TAC `Re z <= &3 / &2 + &n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(norm(z:complex) + (&n + &1) + &2) pow (n + 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cgamma z = (z - Cx(&1)) * cgamma(z - Cx(&1))`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `z - Cx(&1)` CGAMMA_RECURRENCE) THEN
    REWRITE_TAC[COMPLEX_RING `z - Cx(&1) + Cx(&1) = z`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z - Cx(&1)`) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(z - Cx(&1)) <= norm(z:complex) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`z:complex`; `--Cx(&1)`] NORM_TRIANGLE) THEN
    REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; GSYM complex_sub] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(z - Cx(&1)) *
    &3 * (norm(z - Cx(&1)) + &n + &2) pow (n + 1) *
    exp(--(pi / &2) * abs(Im z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a * &3 * p * e:real = (&3 * a * p) * e`] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = SUC(n + 1)`; real_pow] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE THEN
    MP_TAC(ISPEC `z - Cx(&1)` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(ISPEC `z - Cx(&1)` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC]);;

let CGAMMA_EXP_DECAY_VERTICAL_STRIP = prove
 (`!a b. ?C n. !z. a <= Re z /\ Re z <= b /\ &1 <= abs(Im z)
                   ==> norm(cgamma z) <=
                       C * (&1 + abs(Im z)) pow n *
                       exp(--(pi / &2) * abs(Im z))`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `&1 / &2 - a` REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_TAC `M:num` (SPEC `b + &N - &3 / &2` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `&3 * (abs a + abs b + &N + &M + &2) pow (M + 1)` THEN
  EXISTS_TAC `M + 1` THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(cgamma(z + Cx(&N)))` THEN
  ASM_SIMP_TAC[NORM_CGAMMA_SHIFT_LE] THEN
  MP_TAC(SPECL [`M:num`; `z + Cx(&N)`] NORM_CGAMMA_EXP_DECAY) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  MP_TAC(SPEC `z + Cx(&N)` COMPLEX_NORM_LE_RE_IM) THEN
  MP_TAC(ISPEC `z + Cx(&N)` NORM_POS_LE) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
  MP_TAC(SPECL [`abs a + abs b + &N + &M + &1`; `abs(Im z)`]
    REAL_LE_MUL) THEN
  MP_TAC(SPEC `N:num` REAL_POS) THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Cahen-Mellin integral: for x > 0 and c > 0 the integral of            *)
(* Gamma(s) x^(-s) along Re s = c is 2 pi exp(-x). The line Re s = 1/2 is    *)
(* moved to the left across one pole at a time; the residue at -n is         *)
(* (-x)^n / n!, and the integral along Re s = 1/2 - n tends to 0.            *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN = prove
 (`!x c. &0 < x /\ (!n. ~(c + &n = &0))
         ==> (\t. cgamma(Cx c + ii * Cx(drop t)) *
                  Cx x cpow (--(Cx c + ii * Cx(drop t))))
             absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. Cx x cpow (--s)`; `c:real`; `exp(--c * log x)`]
    ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_ON_CPOW_NEG];
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG; REAL_LE_REFL]]);;

let ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN = prove
 (`!x c. &0 < x /\ &0 < c
         ==> (\t. cgamma(Cx c + ii * Cx(drop t)) *
                  Cx x cpow (--(Cx c + ii * Cx(drop t))))
             absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

let HAS_INTEGRAL_CAHEN_MELLIN = prove
 (`!x c. &0 < x /\ &0 < c
         ==> ((\t. cgamma(Cx c + ii * Cx(drop t)) *
                   Cx x cpow (--(Cx c + ii * Cx(drop t))))
              has_integral Cx(&2 * pi * exp(--x))) (:real^1)`,
  let decay = prove
   (`!x a b. &0 < x
             ==> !e. &0 < e
                     ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                                 ==> norm(cgamma s * Cx x cpow (--s)) < e`,
    REPEAT STRIP_TAC THEN
    X_CHOOSE_TAC `C:real`
     (SPECL [`a:real`; `b:real`] CGAMMA_DECAY_VERTICAL_STRIP) THEN
    ABBREV_TAC `Q = abs C * exp((abs a + abs b) * abs(log x))` THEN
    EXISTS_TAC `&1 + Q / e` THEN X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= Q / e` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(cgamma s * Cx x cpow (--s)) * (&1 + Im s pow 2) <= Q`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(p * q) * r:real = (p * r) * q`] THEN
      EXPAND_TAC "Q" THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MP_TAC(SPEC `Im s` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `x <= C ==> x <= abs C`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG;
                     REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `abs(r * l) <= c ==> --r * l <= c`) THEN
        REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `Q < e * (&1 + Im s pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `e * abs(Im s)` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y ==> x < &1 + y`) THEN
        ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN
    EXISTS_TAC `&1 + Im s pow 2` THEN
    MP_TAC(SPEC `Im s` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC)
  and nopole = prove
   (`!m n. ~(&1 / &2 - &m + &n = &0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 * n + 1 = 2 * m` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                  GSYM REAL_OF_NUM_MUL] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
      REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]])
  and shift = prove
   (`!n z. Re z + &n = &1 / &2
           ==> norm(cgamma z) * &(FACT n) <=
               &2 pow n * norm(cgamma(z + Cx(&n)))`,
    INDUCT_TAC THENL
     [REWRITE_TAC[FACT; real_pow; COMPLEX_ADD_RID; REAL_MUL_RID;
                  REAL_MUL_LID; REAL_LE_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(&1)`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CGAMMA_RECURRENCE; COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `(z + Cx(&1)) + Cx(&n) = z + Cx(&n + &1)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; real_pow;
                GSYM REAL_OF_NUM_SUC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&n + &1 <= &2 * norm(z:complex)` ASSUME_TAC THENL
     [MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&n + &1) * (norm(cgamma z) * &(FACT n)) <=
      (&2 * norm(z:complex)) * (norm(cgamma z) * &(FACT n))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_POS];
      ASM_REAL_ARITH_TAC]) in
  let bound = prove
   (`!x m s. &0 < x /\ Re s = &1 / &2 - &m
             ==> norm(cgamma s * Cx x cpow (--s)) * (&1 + Im s pow 2)
                 <= ((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
                     exp(--(&1 / &2) * log x)) *
                    (&2 * x) pow m / &(FACT m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `s:complex`] shift) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPEC `s + Cx(&m)` NORM_CGAMMA_IM_POW_2) THEN
    ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &2 - m + m = &1 / &2`] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG] THEN
    SUBGOAL_THEN
     `exp(--(&1 / &2 - &m) * log x) = exp(--(&1 / &2) * log x) * x pow m`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `x pow m = exp(&m * log x)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `c * p / f:real = (c * p) / f`] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; FACT_LT] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `&0 <= exp(--(&1 / &2) * log x) * x pow m` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &1 + Im s pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `Im s` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`norm(cgamma s) * &(FACT m)`;
                   `&2 pow m * norm(cgamma(s + Cx(&m)))`;
                   `(&1 + Im s pow 2) * exp(--(&1 / &2) * log x) * x pow m`]
      REAL_LE_RMUL) THEN
    MP_TAC(ISPECL [`norm(cgamma(s + Cx(&m))) * (&1 + Im s pow 2)`;
                   `gamma(&1 / &2) + gamma(&1 / &2 + &2)`;
                   `&2 pow m * exp(--(&1 / &2) * log x) * x pow m`]
      REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS; REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC) in
  let step = prove
   (`!x n. &0 < x
           ==> integral (:real^1)
                (\t. cgamma(Cx(&1 / &2 - &n) + ii * Cx(drop t)) *
                     Cx x cpow (--(Cx(&1 / &2 - &n) + ii * Cx(drop t)))) -
               integral (:real^1)
                (\t. cgamma(Cx(&1 / &2 - &(n + 1)) + ii * Cx(drop t)) *
                     Cx x cpow
                     (--(Cx(&1 / &2 - &(n + 1)) + ii * Cx(drop t)))) =
               Cx(&2 * pi) * (--Cx x) pow n / Cx(&(FACT n))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\s. cgamma s * Cx x cpow (--s)`;
      `&1 / &2 - &(n + 1)`; `&1 / &2 - &n`; `--Cx(&n)`;
      `(--Cx x) pow n / Cx(&(FACT n))`]
     VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RE_NEG; RE_CX; GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN
     `!z. &1 / &2 - (&n + &1) <= Re z /\ Re z <= &1 / &2 - &n /\
          ~(z = --Cx(&n))
          ==> !m. ~(z + Cx(&m) = Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `z = --Cx(&m)` SUBST_ALL_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RE_NEG; RE_CX]) THEN
      UNDISCH_TAC `~(--Cx(&m) = --Cx(&n))` THEN
      REWRITE_TAC[COMPLEX_EQ_NEG2; CX_INJ; REAL_OF_NUM_EQ] THEN
      SUBGOAL_THEN `&m < &n + &1 /\ &n < &m + &1` MP_TAC THENL
       [ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
        REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN
        GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[CONTINUOUS_ON_CPOW_NEG]];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA THEN
        REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN
        GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[HOLOMORPHIC_ON_CPOW_NEG]];
      REWRITE_TAC[COMPLEX_SUB_RNEG; COMPLEX_MUL_ASSOC] THEN
      SUBGOAL_THEN
       `(--Cx x) pow n / Cx(&(FACT n)) =
        (--Cx(&1) pow n / Cx(&(FACT n))) * Cx x cpow (--(--Cx(&n)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_NEG_NEG; CPOW_N; CX_INJ; REAL_LT_IMP_NZ] THEN
        MP_TAC(SPECL [`--Cx(&1)`; `Cx x`; `n:num`] COMPLEX_POW_MUL) THEN
        REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
        ALL_TAC] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[CGAMMA_SIMPLE_POLES] THEN
      MP_TAC(ISPECL [`\s. Cx x cpow (--s)`; `--Cx(&n)`] CONTINUOUS_AT) THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      COMPLEX_DIFFERENTIABLE_TAC THEN ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(SPECL [`x:real`; `&1 / &2 - &(n + 1)`]
        ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN) THEN
      ASM_REWRITE_TAC[nopole; GSYM REAL_OF_NUM_ADD];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(SPECL [`x:real`; `&1 / &2 - &n`]
        ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN) THEN
      ASM_REWRITE_TAC[nopole];
      ASM_SIMP_TAC[decay]]) in
  let half = prove
   (`!x. &0 < x
         ==> integral (:real^1)
              (\t. cgamma(Cx(&1 / &2) + ii * Cx(drop t)) *
                   Cx x cpow (--(Cx(&1 / &2) + ii * Cx(drop t)))) =
             Cx(&2 * pi) * cexp(--Cx x)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `J = \m. integral (:real^1)
               (\t. cgamma(Cx(&1 / &2 - &m) + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx(&1 / &2 - &m) + ii * Cx(drop t))))` THEN
    SUBGOAL_THEN
     `integral (:real^1)
       (\t. cgamma(Cx(&1 / &2) + ii * Cx(drop t)) *
            Cx x cpow (--(Cx(&1 / &2) + ii * Cx(drop t)))) =
      (J:num->complex) 0`
    SUBST1_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[REAL_SUB_RZERO]; ALL_TAC] THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. (J:num->complex) n - J(n + 1)`; `from 0`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SERIES_DIFFS THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC LIM_NULL_COMPARISON THEN
      EXISTS_TAC
       `\m. norm(Cx(((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
                     exp(--(&1 / &2) * log x)) * pi) *
                 Cx(&2 * x) pow m / Cx(&(FACT m)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `m:num` THEN
        EXPAND_TAC "J" THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`\s. cgamma s * Cx x cpow (--s)`; `&1 / &2 - &m`;
          `((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
            exp(--(&1 / &2) * log x)) *
           (&2 * x) pow m / &(FACT m)`]
         ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[bound] THEN
          MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
           [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
            REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            X_GEN_TAC `z:complex` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
            DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
            ASM_REWRITE_TAC[RE_ADD; RE_CX; nopole];
            REWRITE_TAC[CONTINUOUS_ON_CPOW_NEG]];
          DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
        MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
                    COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
        SUBGOAL_THEN
         `abs(((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
               exp(--(&1 / &2) * log x)) * pi) =
          ((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
           exp(--(&1 / &2) * log x)) * pi /\
          abs(&2 * x) = &2 * x`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [REWRITE_TAC[REAL_ABS_REFL] THEN CONJ_TAC THENL
           [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
            SIMP_TAC[PI_POS_LE; REAL_EXP_POS_LE] THEN
            MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
            MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC GAMMA_POS_LT THEN
            REAL_ARITH_TAC;
            ASM_REAL_ARITH_TAC];
          REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
        REWRITE_TAC[GSYM LIM_NULL_NORM; COMPLEX_VEC_0] THEN
        MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
        MP_TAC(SPEC `Cx(&2 * x)` CEXP_CONVERGES) THEN
        DISCH_THEN(MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
        REWRITE_TAC[COMPLEX_VEC_0]];
      SUBGOAL_THEN
       `(\n. (J:num->complex) n - J(n + 1)) =
        (\n. Cx(&2 * pi) * (--Cx x) pow n / Cx(&(FACT n)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
        EXPAND_TAC "J" THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[step];
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
        REWRITE_TAC[CEXP_CONVERGES]]]) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HAS_INTEGRAL_INTEGRABLE_INTEGRAL] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  REWRITE_TAC[CX_MUL; CX_EXP; CX_NEG] THEN
  MP_TAC(SPEC `x:real` half) THEN
  ASM_REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!a b. &0 < a /\ a <= b
          ==> integral (:real^1)
               (\t. cgamma(Cx a + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx a + ii * Cx(drop t)))) =
              integral (:real^1)
               (\t. cgamma(Cx b + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx b + ii * Cx(drop t))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\s. cgamma s * Cx x cpow (--s)`; `a:real`; `b:real`]
      VERTICAL_LINE_INTEGRAL_SHIFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[decay; ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 REAL_ARITH `&0 < a /\ a <= b ==> &0 < b`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA;
        REWRITE_TAC[CONTINUOUS_ON_CPOW_NEG]];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA;
        REWRITE_TAC[HOLOMORPHIC_ON_CPOW_NEG]]] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    STRIP_TAC THEN X_GEN_TAC `k:num` THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `c <= &1 / &2 \/ &1 / &2 <= c`) THENL
   [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Mellin inversion for exponential series: the inverse of                   *)
(* MELLIN_EXP_SERIES. The Cahen-Mellin integral is applied to each term, and *)
(* the series is integrated termwise. The Mellin transform Gamma(z) sum c n  *)
(* / (l n)^z decays like 1 / (1 + Im(z)^2) on a line of absolute             *)
(* convergence.                                                              *)
(* ------------------------------------------------------------------------- *)

let MELLIN_INVERSION_EXP_SERIES = prove
 (`!c:num->complex l s x y.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\ &0 < y /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> summable s (\n. c n * cexp(--Cx(l n * y))) /\
            (\t. cgamma(Cx x + ii * Cx(drop t)) *
                 infsum s (\n. c n / Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
                 Cx y cpow (--(Cx x + ii * Cx(drop t))))
            absolutely_integrable_on (:real^1) /\
            ((\t. cgamma(Cx x + ii * Cx(drop t)) *
                  infsum s (\n. c n / Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
                  Cx y cpow (--(Cx x + ii * Cx(drop t))))
             has_integral
             Cx(&2 * pi) * infsum s (\n. c n * cexp(--Cx(l n * y))))
            (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
    MATCH_MP_TAC REAL_SUMMABLE_EXP_SERIES THEN
    EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!n:num. n IN s ==> &0 < l n * y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. ~(x + &n = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `G = drop(integral (:real^1)
              (\t. lift(norm(cgamma(Cx x + ii * Cx(drop t))))))` THEN
  MP_TAC(ISPECL
   [`\n t. (c:num->complex) n *
           cgamma(Cx x + ii * Cx(drop t)) *
           Cx(l n * y) cpow (--(Cx x + ii * Cx(drop t)))`;
    `\t. cgamma(Cx x + ii * Cx(drop t)) *
         infsum s (\n. (c:num->complex) n /
                       Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
         Cx y cpow (--(Cx x + ii * Cx(drop t)))`;
    `(:real^1)`; `s:num->bool`] ABSOLUTELY_INTEGRABLE_SERIES) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\n. (exp(--x * log y) * G) *
            norm((c:num->complex) n) / l n rpow x` THEN
      ASM_SIMP_TAC[REAL_SUMMABLE_LMUL] THEN X_GEN_TAC `n:num` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(\t. lift(norm((c:num->complex) n *
                       cgamma(Cx x + ii * Cx(drop t)) *
                       Cx(l n * y) cpow (--(Cx x + ii * Cx(drop t)))))) =
        (\t. (norm(c n) * exp(--x * log(l n * y))) %
             lift(norm(cgamma(Cx x + ii * Cx(drop t)))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ; COMPLEX_NORM_MUL] THEN
        ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG] THEN
        REWRITE_TAC[GSYM COMPLEX_TRAD; RE] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\t. lift(norm(cgamma(Cx x + ii * Cx(drop t))))) integrable_on
        (:real^1)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN
      ASM_SIMP_TAC[LOG_MUL; rpow; real_div; GSYM REAL_EXP_NEG;
                   REAL_ADD_LDISTRIB; REAL_EXP_ADD] THEN
      REWRITE_TAC[REAL_MUL_LNEG] THEN REAL_ARITH_TAC;
      X_GEN_TAC `t:real^1` THEN
      ABBREV_TAC `z = Cx x + ii * Cx(drop t)` THEN
      SUBGOAL_THEN `Re z = x` ASSUME_TAC THENL
       [EXPAND_TAC "z" THEN REWRITE_TAC[GSYM COMPLEX_TRAD; RE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((\n. (cgamma z * Cx y cpow (--z)) *
              (c:num->complex) n / Cx(l n) cpow z) sums
         (cgamma z * Cx y cpow (--z)) *
         infsum s (\n. c n / Cx(l n) cpow z)) s`
      MP_TAC THENL
       [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[SUMS_INFSUM] THEN
        MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; rpow];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[SUMS_EQ]
       `(!n. n IN s ==> f n = g n) /\ a = b
        ==> ((f:num->complex) sums a) s ==> (g sums b) s`) THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_AC]] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[CX_MUL] THEN
      ASM_SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[CPOW_NEG; complex_div; COMPLEX_MUL_AC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_INTEGRABLE_INTEGRAL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. Cx(&2 * pi) * (c:num->complex) n * cexp(--Cx(l n * y))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`(l:num->real) n * y`; `x:real`]
      HAS_INTEGRAL_CAHEN_MELLIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE) THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[CX_MUL; CX_EXP; CX_NEG] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[SUMS_INFSUM]]);;

let MELLIN_EXP_SERIES_DECAY = prove
 (`!c:num->complex l s x.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> ?B. !z. Re z = x
                    ==> norm(cgamma z *
                             infsum s (\n. c n / Cx(l n) cpow z)) *
                        (&1 + Im z pow 2) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `x:real`] CGAMMA_DECAY_VERTICAL_STRIP_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC
   `C * real_infsum s (\n. norm((c:num->complex) n) / l n rpow x)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(p * q) * r:real = (p * r) * q`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(SPEC `Im z` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN s
        ==> norm((c:num->complex) n / Cx(l n) cpow z) =
            norm(c n) / l n rpow x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; rpow];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\n. (c:num->complex) n / Cx(l n) cpow z`;
    `\n. norm((c:num->complex) n) / l n rpow x`; `s:num->bool`] THEN
  ASM_SIMP_TAC[GSYM REAL_SUMS; REAL_SUMS_INFSUM; SUMS_INFSUM;
               REAL_LE_REFL] THEN
  MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
  ASM_SIMP_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The core of the converse theorems: the converse of Hecke's lemma          *)
(* (HECKE_MELLIN_GEN) for two exponential series. If the Mellin transform    *)
(* Gamma(z) sum a n / (l n)^z of the first series continues to an entire     *)
(* function L of finite order in vertical strips, and L(k - z) is e times    *)
(* the Mellin transform of the second series on a line of absolute           *)
(* convergence, then sum a n exp(-l n y) = e y^(-k) sum b n exp(-m n / y) (y *)
(* > 0). The line Re z = x of Mellin inversion is moved to Re z = k - x; the *)
(* first theorem has the integrals along the two lines. The last form allows *)
(* constant terms A and B, that is, simple poles of the two Mellin           *)
(* transforms at 0 and k, which contribute their residues.                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_MELLIN_CONVERSE_LINE_INTEGRALS = prove
 (`!(a:num->complex) (b:num->complex) l m s t L e k x y.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\ &0 < y /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        (!z. Re z = x
             ==> L z = cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> L(Cx k - z) =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> ((\r. L(Cx x + ii * Cx(drop r)) *
                  Cx y cpow (--(Cx x + ii * Cx(drop r))))
             has_integral
             Cx(&2 * pi) * infsum s (\n. a n * cexp(--Cx(l n * y))))
            (:real^1) /\
            ((\r. L(Cx(k - x) + ii * Cx(drop r)) *
                  Cx y cpow (--(Cx(k - x) + ii * Cx(drop r))))
             has_integral
             (e * Cx y cpow (--Cx k)) *
             Cx(&2 * pi) * infsum t (\n. b n * cexp(--Cx(m n * inv y))))
            (:real^1) /\
            (?B. !z. Re z = x \/ Re z = k - x
                     ==> norm(L z * Cx y cpow (--z)) * (&1 + Im z pow 2)
                         <= B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `l:num->real`; `s:num->bool`; `x:real`]
    MELLIN_EXP_SERIES_DECAY) THEN
  MP_TAC(ISPECL [`b:num->complex`; `m:num->real`; `t:num->bool`; `x:real`]
    MELLIN_EXP_SERIES_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bb:real` (LABEL_TAC "bb")) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ba:real` (LABEL_TAC "ba")) THEN
  MP_TAC(ISPECL [`a:num->complex`; `l:num->real`; `s:num->bool`; `x:real`;
                 `y:real`] MELLIN_INVERSION_EXP_SERIES) THEN
  MP_TAC(ISPECL [`b:num->complex`; `m:num->real`; `t:num->bool`; `x:real`;
                 `inv y:real`] MELLIN_INVERSION_EXP_SERIES) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(LABEL_TAC "ib" o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "ia" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!z. Re z = x
        ==> (L:complex->complex)(Cx k - z) * Cx y cpow (--(Cx k - z)) =
            (e * Cx y cpow (--Cx k)) *
            (cgamma z * infsum t (\n. b n / Cx(m n) cpow z)) *
            Cx(inv y) cpow (--z)`
  (LABEL_TAC "fb") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_RING `--(k - z):complex = --k + z`; CPOW_ADD] THEN
    ASM_SIMP_TAC[CPOW_CX_INV; REAL_LT_IMP_LE; CPOW_NEG; COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u z. &0 < u /\ Re z = x ==> norm(Cx u cpow (--z)) = exp(--x * log u)`
  (LABEL_TAC "nm") THENL
   [SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "ia" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(L:complex->complex)(Cx x + ii * Cx(drop r)) =
      cgamma(Cx x + ii * Cx(drop r)) *
      infsum s (\n. a n / Cx(l n) cpow (Cx x + ii * Cx(drop r)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM COMPLEX_TRAD; RE];
      REWRITE_TAC[COMPLEX_MUL_ASSOC]];
    REMOVE_THEN "ib" (MP_TAC o MATCH_MP (MESON
     [HAS_INTEGRAL_REFLECT_GEN; REFLECT_UNIV]
     `((g:real^1->complex) has_integral i) (:real^1)
      ==> ((\r. g(--r)) has_integral i) (:real^1)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `e * Cx y cpow (--Cx k)` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Cx(k - x) + ii * Cx(drop r) = Cx k - (Cx x + ii * Cx(drop(--r)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[DROP_NEG; CX_NEG; CX_SUB] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "fb" (MP_TAC o SPEC `Cx x + ii * Cx(drop(--r))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_TRAD; RE]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    EXISTS_TAC
     `abs(Ba * exp(--x * log y)) +
      abs(norm(e * Cx y cpow (--Cx k)) * Bb * exp(--x * log(inv y)))` THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `p <= a ==> p <= abs a + abs b`) THEN
      ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [COMPLEX_NORM_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(p * q) * r:real = (p * r) * q`] THEN
      USE_THEN "nm" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE];
      MATCH_MP_TAC(REAL_ARITH `p <= b ==> p <= abs a + abs b`) THEN
      SUBGOAL_THEN
       `Re(Cx k - z) = x /\ Im(Cx k - z) pow 2 = Im z pow 2`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_LZERO;
                    REAL_POW_NEG; ARITH] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "fb" (MP_TAC o SPEC `Cx k - z`) THEN
      REWRITE_TAC[COMPLEX_RING `Cx k - (Cx k - z) = z`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
       [COMPLEX_NORM_MUL] THEN
      USE_THEN "nm" (fun th -> ASM_SIMP_TAC[th; REAL_LT_INV_EQ]) THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `p * q * r:real = (p * r) * q`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REMOVE_THEN "bb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let HECKE_MELLIN_CONVERSE = prove
 (`!(a:num->complex) (b:num->complex) l m s t L e k x.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        L holomorphic_on (:complex) /\
        (!u v. ?C D. !z. u <= Re z /\ Re z <= v
                         ==> norm(L z) <= C * exp(D * abs(Im z))) /\
        (!z. Re z = x
             ==> L z = cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> L(Cx k - z) =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> !y. &0 < y
                ==> infsum s (\n. a n * cexp(--Cx(l n * y))) =
                    e * Cx y cpow (--Cx k) *
                    infsum t (\n. b n * cexp(--Cx(m n * inv y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `b:num->complex`; `l:num->real`; `m:num->real`;
    `s:num->bool`; `t:num->bool`; `L:complex->complex`; `e:complex`;
    `k:real`; `x:real`; `y:real`] HECKE_MELLIN_CONVERSE_LINE_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP INTEGRAL_UNIQUE)
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP INTEGRAL_UNIQUE)
     (X_CHOOSE_TAC `B:real`))) THEN
  SUBGOAL_THEN
   `!p q. p <= q /\ (p = x /\ q = k - x \/ p = k - x /\ q = x)
          ==> integral (:real^1)
                (\r. (L:complex->complex)(Cx p + ii * Cx(drop r)) *
                     Cx y cpow (--(Cx p + ii * Cx(drop r)))) =
              integral (:real^1)
                (\r. L(Cx q + ii * Cx(drop r)) *
                     Cx y cpow (--(Cx q + ii * Cx(drop r))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    UNDISCH_TAC
     `!u v. ?C D. !z. u <= Re z /\ Re z <= v
                      ==> norm((L:complex->complex) z) <=
                          C * exp(D * abs(Im z))` THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `D:real`) o
      SPECL [`p:real`; `q:real`]) THEN
    MP_TAC(ISPECL
     [`\z. (L:complex->complex) z * Cx y cpow (--z)`;
      `p:real`; `q:real`; `B:real`;
      `C * exp((abs p + abs q) * abs(log y))`; `D:real`]
     VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z. (L:complex->complex) z * Cx y cpow (--z)) holomorphic_on (:complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_CPOW_NEG];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_SUBSET;
                    SUBSET_UNIV];
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(c * e1) * e2:real = (c * e2) * e1`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG;
                   REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `abs(r * l) <= c ==> --r * l <= c`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^1)
      (\r. (L:complex->complex)(Cx x + ii * Cx(drop r)) *
           Cx y cpow (--(Cx x + ii * Cx(drop r)))) =
    integral (:real^1)
      (\r. L(Cx(k - x) + ii * Cx(drop r)) *
           Cx y cpow (--(Cx(k - x) + ii * Cx(drop r))))`
  MP_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `x <= k - x \/ k - x <= x`) THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(p = Cx(&0)) ==> p * u = (e * w) * p * v ==> u = e * w * v`) THEN
  REWRITE_TAC[CX_INJ] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC);;

let HECKE_MELLIN_CONVERSE_GEN = prove
 (`!(a:num->complex) (b:num->complex) l m s t X A B e k x.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\ k < x /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        X holomorphic_on (:complex) /\
        (!u v. ?C D. !z. u <= Re z /\ Re z <= v
                         ==> norm(X z) <= C * exp(D * abs(Im z))) /\
        (!z. Re z = x
             ==> X z - A / z - e * B / (Cx k - z) =
                 cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> X(Cx k - z) - A / (Cx k - z) - e * B / z =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> !y. &0 < y
                ==> infsum s (\n. a n * cexp(--Cx(l n * y))) + A =
                    e * Cx y cpow (--Cx k) *
                    (infsum t (\n. b n * cexp(--Cx(m n * inv y))) + B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = \z. (X:complex->complex) z - A / z - e * B / (Cx k - z)` THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `b:num->complex`; `l:num->real`; `m:num->real`;
    `s:num->bool`; `t:num->bool`; `P:complex->complex`; `e:complex`;
    `k:real`; `x:real`; `y:real`] HECKE_MELLIN_CONVERSE_LINE_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[COMPLEX_RING `Cx k - (Cx k - z) = z`];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ia")
   (CONJUNCTS_THEN2 (LABEL_TAC "ib") (X_CHOOSE_THEN `B0:real`
     (LABEL_TAC "bd")))) THEN
  ABBREV_TAC `Gm = exp((abs(k - x) + abs x) * abs(log y))` THEN
  SUBGOAL_THEN
   `!z. k - x <= Re z /\ Re z <= x ==> norm(Cx y cpow (--z)) <= Gm`
  (LABEL_TAC "gm") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; RE_NEG] THEN
    EXPAND_TAC "Gm" THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(r * l) <= c ==> --r * l <= c`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Gm` ASSUME_TAC THENL
   [EXPAND_TAC "Gm" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `R = (norm(A:complex) + norm(e * B:complex)) * Gm` THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_ADD; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z q. k - x <= Re z /\ Re z <= x /\
          &0 < q /\ q <= norm z /\ q <= norm(Cx k - z)
          ==> norm((A / z + e * B / (Cx k - z)) * Cx y cpow (--z)) <= R / q`
  (LABEL_TAC "qb") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; real_div] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(p * g) * i:real = (p * i) * g`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(u:complex) <= p /\ norm(v:complex) <= r
      ==> norm(u + v) <= p + r`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; real_div;
                GSYM REAL_MUL_ASSOC] THEN
    CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE]) THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e0. &0 < e0
         ==> ?h. !z. k - x <= Re z /\ Re z <= x /\ h <= abs(Im z)
                     ==> norm((X:complex->complex) z * Cx y cpow (--z)) < e0`
  (LABEL_TAC "hd") THENL
   [UNDISCH_TAC
     `!u v. ?C D. !z. u <= Re z /\ Re z <= v
                      ==> norm((X:complex->complex) z) <=
                          C * exp(D * abs(Im z))` THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `D:real`) o
      SPECL [`k - x:real`; `x:real`]) THEN
    MP_TAC(ISPECL
     [`\z. (X:complex->complex) z * Cx y cpow (--z)`;
      `k - x:real`; `x:real`;
      `&2 * B0 + R * (inv(min x (x - k)) + &1)`;
      `C * Gm:real`; `D:real`] VERTICAL_STRIP_DECAY) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `(\z. (X:complex->complex) z * Cx y cpow (--z)) holomorphic_on (:complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_CPOW_NEG];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_SUBSET;
                    SUBSET_UNIV];
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(c * g) * e:real = (c * e) * g`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `k - x <= Re z /\ Re z <= x` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `d = min x (x - k)` THEN
    SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `q = max d (abs(Im z))` THEN
    SUBGOAL_THEN
     `&0 < q /\ d <= q /\ abs(Im z) <= q /\ q <= norm z /\
      q <= norm(Cx k - z)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `Cx k - z` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
      EXPAND_TAC "q" THEN EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(X:complex->complex) z * Cx y cpow (--z) =
      P z * Cx y cpow (--z) +
      (A / z + e * B / (Cx k - z)) * Cx y cpow (--z)`
    SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(norm((P:complex->complex) z * Cx y cpow (--z)) +
       norm((A / z + e * B / (Cx k - z)) * Cx y cpow (--z))) *
      (&1 + abs(Im z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_TRIANGLE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm((P:complex->complex) z * Cx y cpow (--z)) *
        &2 * (&1 + Im z pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MP_TAC(SPEC `abs(Im z) - &1` REAL_LE_POW_2) THEN
        MP_TAC(SPEC `Im z` REAL_POW2_ABS) THEN
        MP_TAC(SPEC `Im z` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        USE_THEN "bd" (MP_TAC o SPEC `z:complex`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; REAL_ARITH_TAC]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `R / q * (&1 + abs(Im z))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [USE_THEN "qb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REAL_ARITH_TAC];
        REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
          ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
          ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (P:complex->complex) z * Cx y cpow (--z)`;
    `\z. (X:complex->complex) z * Cx y cpow (--z) -
         A * (if z = Cx(&0)
              then complex_derivative (\z. Cx y cpow (--z)) (Cx(&0))
              else (Cx y cpow (--z) - Cx y cpow (--Cx(&0))) /
                   (z - Cx(&0))) +
         (e * B) * (if z = Cx k
                    then complex_derivative (\z. Cx y cpow (--z)) (Cx k)
                    else (Cx y cpow (--z) - Cx y cpow (--Cx k)) /
                         (z - Cx k))`;
    `\i:num. if i = 1 then Cx(&0) else Cx k`;
    `\i:num. if i = 1 then --A else e * B * Cx y cpow (--Cx k)`;
    `1..2`; `k - x:real`; `x:real`] VERTICAL_LINE_INTEGRAL_SHIFT_POLES) THEN
  REWRITE_TAC[FINITE_NUMSEG; VSUM_2; ARITH_EQ] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `(\z. (X:complex->complex) z * Cx y cpow (--z) -
           A * (if z = Cx(&0)
                then complex_derivative (\z. Cx y cpow (--z)) (Cx(&0))
                else (Cx y cpow (--z) - Cx y cpow (--Cx(&0))) /
                     (z - Cx(&0))) +
           (e * B) * (if z = Cx k
                      then complex_derivative (\z. Cx y cpow (--z)) (Cx k)
                      else (Cx y cpow (--z) - Cx y cpow (--Cx k)) /
                           (z - Cx k)))
      holomorphic_on (:complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_CPOW_NEG];
          ALL_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THENL
       [MP_TAC(ISPECL [`\z. Cx y cpow (--z)`; `(:complex)`; `Cx(&0)`]
          POLE_LEMMA_OPEN);
        MP_TAC(ISPECL [`\z. Cx y cpow (--z)`; `(:complex)`; `Cx k`]
          POLE_LEMMA_OPEN)] THEN
      REWRITE_TAC[OPEN_UNIV; HOLOMORPHIC_ON_CPOW_NEG];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_SUBSET;
                    SUBSET_UNIV];
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
      REWRITE_TAC[IN_NUMSEG; ARITH] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[COMPLEX_NEG_0; CPOW_N; CX_INJ; REAL_LT_IMP_NZ;
                   complex_pow] THEN
      MAP_EVERY UNDISCH_TAC [`~(w = Cx(&0))`; `~(w = Cx k)`] THEN
      CONV_TAC COMPLEX_FIELD;
      USE_THEN "ib" (ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
      USE_THEN "ia" (ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE);
      ALL_TAC] THEN
    X_GEN_TAC `e0:real` THEN DISCH_TAC THEN
    USE_THEN "hd" (MP_TAC o SPEC `e0 / &2`) THEN
    REWRITE_TAC[REAL_HALF] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `h1:real`) THEN
    EXISTS_TAC `max h1 ((&2 * R) / e0 + &1)` THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (&2 * R) / e0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < abs(Im z)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:complex->complex) z * Cx y cpow (--z) =
      X z * Cx y cpow (--z) -
      (A / z + e * B / (Cx k - z)) * Cx y cpow (--z)`
    SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(u:complex) < e / &2 /\ norm(v:complex) <= e / &2
      ==> norm(u - v) < e`) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `R / abs(Im z)` THEN
    CONJ_TAC THENL
     [USE_THEN "qb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(SPEC `Cx k - z` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_SUB; IM_CX] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `(&2 * R) / e0 + &1 <= abs(Im z)` THEN
      ASM_SIMP_TAC[REAL_ARITH `a + &1 <= b <=> a <= b - &1`;
                   REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "ia" (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REMOVE_THEN "ib" (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(p = Cx(&0))
    ==> p * u - (e * w) * p * v = p * (--A + e * B * w)
        ==> u + A = e * w * (v + B)`) THEN
  REWRITE_TAC[CX_INJ] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for Dirichlet series: the exponents are l n = l * n, and the     *)
(* Mellin transform of sum a n exp(-l n y) is                                *)
(* Gamma(s) (sum a n / n^s) / l^s.                                           *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_SERIES_SCALE = prove
 (`!(a:num->complex) l c.
        &0 < l /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c))
        ==> real_summable (from 1) (\n. norm(a n) / (l * &n) rpow c) /\
            (!z. Re z = c
                 ==> infsum (from 1) (\n. a n / Cx(l * &n) cpow z) =
                     infsum (from 1) (\n. a n / Cx(&n) cpow z) /
                     Cx l cpow z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n IN from 1 ==> &0 < &n` ASSUME_TAC THENL
   [SIMP_TAC[IN_FROM; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
    EXISTS_TAC
     `\n. inv(l rpow c) * norm((a:num->complex) n / Cx(&n) cpow Cx c)` THEN
    ASM_SIMP_TAC[REAL_SUMMABLE_LMUL] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN REWRITE_TAC[RPOW_MUL] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; rpow] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN
   `((\n. inv(Cx l cpow z) * (a:num->complex) n / Cx(&n) cpow z) sums
     inv(Cx l cpow z) * infsum (from 1) (\n. a n / Cx(&n) cpow z))
    (from 1)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[SUMS_EQ]
   `(!n. n IN s ==> f n = g n) /\ a = b
    ==> ((f:num->complex) sums a) s ==> (g sums b) s`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[CX_MUL] THEN
    ASM_SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_LT_IMP_LE; REAL_POS] THEN
    REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_AC];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let MELLIN_INVERSION_DIRICHLET_SERIES = prove
 (`!(a:num->complex) l c y.
        &0 < l /\ &0 < c /\ &0 < y /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c))
        ==> summable (from 1) (\n. a n * cexp(--Cx(l * &n * y))) /\
            (\t. cgamma(Cx c + ii * Cx(drop t)) *
                 infsum (from 1)
                  (\n. a n / Cx(&n) cpow (Cx c + ii * Cx(drop t))) /
                 Cx l cpow (Cx c + ii * Cx(drop t)) *
                 Cx y cpow (--(Cx c + ii * Cx(drop t))))
            absolutely_integrable_on (:real^1) /\
            ((\t. cgamma(Cx c + ii * Cx(drop t)) *
                  infsum (from 1)
                   (\n. a n / Cx(&n) cpow (Cx c + ii * Cx(drop t))) /
                  Cx l cpow (Cx c + ii * Cx(drop t)) *
                  Cx y cpow (--(Cx c + ii * Cx(drop t))))
             has_integral
             Cx(&2 * pi) * infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))))
            (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `l:real`; `c:real`]
    DIRICHLET_SERIES_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. infsum (from 1)
         (\n. (a:num->complex) n / Cx(l * &n) cpow (Cx c + ii * Cx u)) =
        infsum (from 1) (\n. a n / Cx(&n) cpow (Cx c + ii * Cx u)) /
        Cx l cpow (Cx c + ii * Cx u)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_TRAD; RE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->complex`; `\n. l * &n`; `from 1`; `c:real`; `y:real`]
    MELLIN_INVERSION_EXP_SERIES) THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_FROM; REAL_LT_MUL; REAL_OF_NUM_LT; LE_1]);;

let HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES = prove
 (`!(a:num->complex) (b:num->complex) l La Lb e k c.
        &0 < l /\ &0 < c /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c)) /\
        real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx c)) /\
        La holomorphic_on (:complex) /\
        (!u v. ?C D. !s. u <= Re s /\ Re s <= v
                         ==> norm(La s) <= C * exp(D * abs(Im s))) /\
        (!s. c <= Re s
             ==> La s = cgamma s *
                        infsum (from 1) (\n. a n / Cx(&n) cpow s) /
                        Cx l cpow s) /\
        (!s. c <= Re s
             ==> Lb s = cgamma s *
                        infsum (from 1) (\n. b n / Cx(&n) cpow s) /
                        Cx l cpow s) /\
        (!s. La(Cx k - s) = e * Lb s)
        ==> !y. &0 < y
                ==> infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))) =
                    e * Cx y cpow (--Cx k) *
                    infsum (from 1) (\n. b n * cexp(--Cx(l * &n / y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `l:real`; `c:real`]
    DIRICHLET_SERIES_SCALE) THEN
  MP_TAC(ISPECL [`b:num->complex`; `l:real`; `c:real`]
    DIRICHLET_SERIES_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `b:num->complex`; `\n. l * &n`; `\n. l * &n`;
    `from 1`; `from 1`; `La:complex->complex`; `e:complex`; `k:real`;
    `c:real`] HECKE_MELLIN_CONVERSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_FROM; REAL_LT_MUL; REAL_OF_NUM_LT; LE_1; REAL_LE_REFL] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    DISCH_THEN(MP_TAC o SPEC `y:real`) THEN
    ASM_REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC]]);;

let HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES = prove
 (`!(a:num->complex) (b:num->complex) l X A B e k c.
        &0 < l /\ &0 < c /\ k < c /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c)) /\
        real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx c)) /\
        X holomorphic_on (:complex) /\
        (!u v. ?C D. !s. u <= Re s /\ Re s <= v
                         ==> norm(X s) <= C * exp(D * abs(Im s))) /\
        (!s. c <= Re s
             ==> X s - A / s - e * B / (Cx k - s) =
                 cgamma s *
                 infsum (from 1) (\n. a n / Cx(&n) cpow s) / Cx l cpow s) /\
        (!s. c <= Re s
             ==> X(Cx k - s) - A / (Cx k - s) - e * B / s =
                 e * cgamma s *
                 infsum (from 1) (\n. b n / Cx(&n) cpow s) / Cx l cpow s)
        ==> !y. &0 < y
                ==> infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))) + A =
                    e * Cx y cpow (--Cx k) *
                    (infsum (from 1) (\n. b n * cexp(--Cx(l * &n / y))) + B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `l:real`; `c:real`]
    DIRICHLET_SERIES_SCALE) THEN
  MP_TAC(ISPECL [`b:num->complex`; `l:real`; `c:real`]
    DIRICHLET_SERIES_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `b:num->complex`; `\n. l * &n`; `\n. l * &n`;
    `from 1`; `from 1`; `X:complex->complex`; `A:complex`; `B:complex`;
    `e:complex`; `k:real`; `c:real`] HECKE_MELLIN_CONVERSE_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_FROM; REAL_LT_MUL; REAL_OF_NUM_LT; LE_1; REAL_LE_REFL];
    DISCH_THEN(MP_TAC o SPEC `y:real`) THEN
    ASM_REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* A function that is bounded in vertical strips is of finite order there    *)
(* (the hypothesis of the theorems above on moving the line).                *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER = prove
 (`!f:complex->real^N.
        (!u v. bounded (IMAGE f {s | u <= Re s /\ Re s <= v}))
        ==> !u v. ?C D. !s. u <= Re s /\ Re s <= v
                            ==> norm(f s) <= C * exp(D * abs(Im s))`,
  GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `v:real`]) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&0` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID]);;
