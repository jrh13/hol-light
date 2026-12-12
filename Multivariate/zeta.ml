(* ========================================================================= *)
(* The Hurwitz zeta function, the Riemann zeta function and the L-functions  *)
(* of periodic sequences on the whole complex plane; Dirichlet series:       *)
(* absolute convergence, products and Euler products.                        *)
(* ========================================================================= *)

needs "Library/multiplicative.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/family_sums.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hurwitz zeta function zeta(s,a) = sum_{n >= 0} (n + a)^-s, the        *)
(* Riemann zeta function zeta(s) = zeta(s,1) and the L-functions of periodic *)
(* sequences on the whole complex plane.                                     *)
(*                                                                           *)
(*   hurwitz_zeta a s   for Re a > 0 and every complex s. The value at s = 1 *)
(*                      is the finite part there (the constant term of the   *)
(*                      Laurent expansion), so that                          *)
(*                      hurwitz_zeta a s - inv(s - Cx(&1)) is an entire      *)
(*                      function of s, also as a HOL function (inv(Cx(&0)) = *)
(*                      Cx(&0)).                                             *)
(*   riemann_zeta s     = hurwitz_zeta (Cx(&1)) s; its value at s = 1 is     *)
(*                      Euler's constant.                                    *)
(*   dirichlet_lfunction d c s   the L-function of a sequence c:num->complex *)
(*                      of period d, the continuation of the sum of          *)
(*                      c(n) / n^s over n >= 1: for s other than 1 it is     *)
(*                      d^-s sum_{r=1..d} c(r) zeta(s,r/d), and its value at *)
(*                      s = 1 is the finite part there, so that with the     *)
(*                      mean mu = (sum_{r=1..d} c r) / d of c over a period  *)
(*                      dirichlet_lfunction d c s - mu * inv(s - Cx(&1)) is  *)
(*                      an entire function of s.                             *)
(*   hurwitz_zeta_em p a s n   the Euler-Maclaurin approximant of order p:   *)
(*                      the partial sum up to n minus the correction terms   *)
(*                      (a+n)^-s / 2, the primitive of w^-s at a + n, and    *)
(*                      the Bernoulli terms up to B_2p.                      *)
(*                                                                           *)
(* Main results, for Re a > 0:                                               *)
(*   HURWITZ_ZETA_EM: for -2p < Re s the approximants of order p tend to     *)
(*     hurwitz_zeta a s - inv(s - Cx(&1)) as n tends to infinity             *)
(*   HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE: that function is entire;        *)
(*     HOLOMORPHIC_ON_HURWITZ_ZETA, HURWITZ_ZETA_POLE: hurwitz_zeta a is     *)
(*     holomorphic away from 1, where it has a simple pole with residue 1    *)
(*   HURWITZ_ZETA_SUMS: for Re s > 1 it is the sum of (a + n)^-s, n >= 0     *)
(*   HURWITZ_ZETA_SHIFT: zeta(s,a) = a^-s + zeta(s,a + 1)                    *)
(*   HURWITZ_ZETA_1: the finite part at 1 is the limit of                    *)
(*     sum_{i <= n} 1 / (a + i) - log(a + n)                                 *)
(*   HURWITZ_ZETA_LIM: for Re s > 0, s other than 1, it is the limit of      *)
(*     sum_{i <= n} (a + i)^-s - (a + n)^(1-s) / (1 - s)                     *)
(*   HURWITZ_ZETA_0: zeta(0,a) = 1/2 - a; HURWITZ_ZETA_NEG_NUM: for real     *)
(*     a > 0, zeta(-m,a) = -B_{m+1}(a) / (m + 1) (Bernoulli polynomials)     *)
(*   CNJ_HURWITZ_ZETA, REAL_HURWITZ_ZETA: complex conjugation                *)
(*   RIEMANN_ZETA_SUMS, HOLOMORPHIC_ON_RIEMANN_ZETA, RIEMANN_ZETA_POLE,      *)
(*   RIEMANN_ZETA_0 (= -1/2), RIEMANN_ZETA_1 (= Euler's constant),           *)
(*   RIEMANN_ZETA_NEG_NUM (zeta(-m) = -B_{m+1}(1) / (m + 1)) and             *)
(*   RIEMANN_ZETA_NEG_NUM_ALT (for m >= 1, with the Bernoulli number         *)
(*   B_{m+1}(0)), RIEMANN_ZETA_NEG_EVEN (the trivial zeros),                 *)
(*   CNJ_RIEMANN_ZETA, REAL_RIEMANN_ZETA, RIEMANN_ZETA_LIM; at the integers  *)
(*   k >= 2: RIEMANN_ZETA_NUM_SUMS, RIEMANN_ZETA_NUM_GE_1,                   *)
(*   RIEMANN_ZETA_NUM_NONZERO. In the second part of the file:               *)
(*   RIEMANN_ZETA_NONZERO_RE_GT_1: zeta has no zero with Re s > 1.           *)
(*                                                                           *)
(* For a sequence c with c(n + d) = c(n), d > 0, and its mean                *)
(* mu = (sum_{r=1..d} c r) / d over a period:                                *)
(*   DIRICHLET_LFUNCTION_SUMS: for Re s > 1 the series of c(n) / n^s over    *)
(*     n >= 1 sums to dirichlet_lfunction d c s (SERIES_RESIDUE_CLASSES      *)
(*     regroups a series by residue classes)                                 *)
(*   HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE: the function             *)
(*     dirichlet_lfunction d c s - mu * inv(s - 1) is entire; so             *)
(*     dirichlet_lfunction d c is holomorphic away from 1                    *)
(*     (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION), entire if the sum of c over a   *)
(*     period is 0 (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM), (s - 1)     *)
(*     times it tends to mu at 1 (DIRICHLET_LFUNCTION_POLE), and its value   *)
(*     at 1 is the limit of dirichlet_lfunction d c s - mu * inv(s - 1)      *)
(*     there (DIRICHLET_LFUNCTION_FINITE_PART). These need no periodicity.   *)
(*   DIRICHLET_LFUNCTION_HURWITZ, DIRICHLET_LFUNCTION_1: the formulas of the *)
(*     definition: d^-s sum_{r=1..d} c(r) zeta(s,r/d) for s other than 1;    *)
(*     at 1 the same sum with the finite parts of the Hurwitz zeta           *)
(*     functions, minus mu log d.                                            *)
(*   DIRICHLET_LFUNCTION_NEG_NUM: the value at -m is                         *)
(*     -d^m / (m + 1) sum_{r=1..d} c(r) B_{m+1}(r/d)                         *)
(*   DIRICHLET_LFUNCTION_TRIVIAL: for d = 1 and c = 1 it is riemann_zeta;    *)
(*   DIRICHLET_LFUNCTION_EQ, CNJ_DIRICHLET_LFUNCTION; it is linear in c:     *)
(*   DIRICHLET_LFUNCTION_LMUL, _RMUL, _NEG, _ADD, _SUB.                      *)
(*   DIRICHLET_LFUNCTION_UNIQUE: a function holomorphic away from 1 that is  *)
(*     the sum of the series of c(n) / n^s for Re s > 1 agrees with          *)
(*     dirichlet_lfunction d c away from 1. DIRICHLET_LFUNCTION_PERIOD: the  *)
(*     function does not depend on the period chosen, at any s (at 1         *)
(*     because the value there is the finite part); so the constant          *)
(*     sequence 1 gives riemann_zeta for every period                        *)
(*     (DIRICHLET_LFUNCTION_ONE).                                            *)
(*   DIRICHLET_LFUNCTION_DELETE_MULTIPLES: replacing c(n) by 0 at the        *)
(*     multiples of p subtracts p^-s times the L-function of n |-> c(p n),   *)
(*     for s other than 1, and at 1 if the sum of the c(p n) over a period   *)
(*     is 0 (in general the two sides differ at 1 by the mean of             *)
(*     n |-> c(p n) times log p / p); DIRICHLET_LFUNCTION_EULER_FACTOR: if   *)
(*     c(p n) = c(p) c(n) for all n, the L-function is multiplied by         *)
(*     1 - c(p) / p^s (s other than 1).                                      *)
(*                                                                           *)
(* Method. COMPLEX_EULER_MACLAURIN_ANTIDERIVATIVE for w |-> (a + w)^-s on    *)
(* [m,n] shows that the difference of two approximants is a multiple of the  *)
(* integral of B_{2p+1}(frac x) (a + x)^(-s-2p-1) over [m,n]                 *)
(* (HURWITZ_ZETA_EM_DIFF). For Re s >= 1 - 2p the increments are therefore   *)
(* O(n^-2), locally uniformly in s (HURWITZ_ZETA_EM_INCREMENT,               *)
(* HURWITZ_ZETA_EM_UNIFORM), and the approximants are entire in s, so the    *)
(* limit is holomorphic (HOLOMORPHIC_UNIFORM_SEQUENCE). Approximants of      *)
(* different orders have the same limit where both converge. At a            *)
(* nonpositive integer s the remainder vanishes identically, which gives the *)
(* values there.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Complex powers with the base in the right half-plane.                     *)
(* ------------------------------------------------------------------------- *)

let NORM_CPOW_OFFSET_LE = prove
 (`!a z x y. &0 <= Re a /\ Re z <= &0 /\ &0 < y /\ y <= x
             ==> norm((a + Cx x) cpow z) <=
                 exp(pi / &2 * abs(Im z)) * y rpow (Re z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a + Cx x`; `z:complex`] NORM_CPOW_RE_POS) THEN
  REWRITE_TAC[RE_ADD; RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  SUBGOAL_THEN `y <= norm(a + Cx x)` ASSUME_TAC THENL
   [MP_TAC(SPEC `a + Cx x` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(a + Cx x)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(--z) * l1 <= (--z) * l2 ==> z * l2 <= z * l1`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]);;

let LIM_CPOW_OFFSET = prove
 (`!a z. &0 <= Re a /\ Re z < &0
         ==> ((\n. (a + Cx(&n)) cpow z) --> Cx(&0)) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
  EXISTS_TAC `\n. Cx(exp(pi / &2 * abs(Im z))) *
                  Cx(&1) / Cx(&n) cpow Cx(--Re z)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:complex`; `z:complex`; `&n`; `&n`]
      NORM_CPOW_OFFSET_LE) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL; REAL_OF_NUM_LT; LE_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ABS_EXP; REAL_ABS_NUM] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1;
                 rpow] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID; GSYM REAL_EXP_NEG] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_1_OVER_POWER THEN
    REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Euler-Maclaurin approximants and the definition.                      *)
(* ------------------------------------------------------------------------- *)

let hurwitz_zeta_em = new_definition
 `hurwitz_zeta_em p a s n =
        vsum(0..n) (\i. (a + Cx(&i)) cpow (--s)) -
        ((a + Cx(&n)) cpow (--s) / Cx(&2) +
         (if s = Cx(&1) then clog(a + Cx(&n))
          else ((a + Cx(&n)) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)) -
         vsum(1..p) (\k. Cx(bernoulli (2 * k) (&0) / &(FACT(2 * k))) *
                         cproduct(1..2 * k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                         (a + Cx(&n)) cpow (--s - Cx(&(2 * k - 1)))))`;;

let hurwitz_zeta = new_definition
 `hurwitz_zeta a s =
        inv(s - Cx(&1)) +
        lim sequentially (hurwitz_zeta_em (@p. &1 - &2 * &p < Re s) a s)`;;

let HURWITZ_ZETA_EM_DERIVATIVES = prove
 (`!a s x k.
     &0 < Re a /\ &0 <= x
     ==> ((\w. if k = 0
               then if s = Cx(&1) then clog(a + w)
                    else ((a + w) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)
               else Cx(--(&1) pow (k - 1)) *
                    cproduct(1..k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                    (a + w) cpow (--s - Cx(&(k - 1))))
          has_complex_derivative
          (Cx(--(&1) pow k) *
           cproduct(1..k) (\i. s + Cx(&i) - Cx(&1)) *
           (a + Cx x) cpow (--s - Cx(&k)))) (at(Cx x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Re(a + Cx x) /\ ~(a + Cx x = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC;
      MESON_TAC[RE_CX; REAL_LT_REFL]];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[real_pow; CPRODUCT_CLAUSES_NUMSEG; ARITH] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_LID] THEN
    ASM_CASES_TAC `s = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
    COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_REWRITE_TAC[CPOW_NEG; CPOW_N; COMPLEX_POW_1] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_RING `Cx(&1) - s - Cx(&1) = --s`] THEN
      UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD];
    MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    REWRITE_TAC[SUC_SUB1] THEN COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_pow; CPRODUCT_CLAUSES_NUMSEG;
                ARITH_RULE `1 <= SUC j`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; CX_MUL; CX_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `--s - (j + Cx(&1)) = --s - j - Cx(&1)`] THEN
    CONV_TAC COMPLEX_RING]);;

let ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW = prove
 (`!a z k u v.
        &0 < Re a /\ &0 <= drop u
        ==> (\x. Cx(bernoulli k (frac(drop x))) * (a + Cx(drop x)) cpow z)
            absolutely_integrable_on interval[u,v]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. (a + Cx(drop x)) cpow z`;
                 `interval[u:real^1,v]`; `k:num`]
        ABSOLUTELY_INTEGRABLE_ON_MUL_BERNOULLI_FRAC) THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. (a + Cx(drop x)) cpow z) =
    (\w. w cpow z) o (\x. a + Cx(drop x))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ADD THEN REWRITE_TAC[CONTINUOUS_CONST] THEN
    MP_TAC(ISPECL [`at (x:real^1)`; `\x:real^1. x`] CONTINUOUS_CX_DROP) THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    REWRITE_TAC[complex_differentiable] THEN
    EXISTS_TAC `z * (a + Cx(drop x)) cpow (z - Cx(&1))` THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC]);;

let HURWITZ_ZETA_EM_DIFF = prove
 (`!p a s m n.
     &0 < Re a /\ m <= n
     ==> hurwitz_zeta_em p a s n - hurwitz_zeta_em p a s m =
         --(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) /
            Cx(&(FACT(2 * p + 1)))) *
         integral (interval[lift(&m),lift(&n)])
                  (\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
                       (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k w. if k = 0
           then if s = Cx(&1) then clog(a + w)
                else ((a + w) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)
           else Cx(--(&1) pow (k - 1)) *
                cproduct(1..k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                (a + w) cpow (--s - Cx(&(k - 1)))`;
    `m:num`; `n:num`; `p:num`] COMPLEX_EULER_MACLAURIN_ANTIDERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `x:real`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:complex`; `s:complex`; `x:real`; `k:num`]
      HURWITZ_ZETA_EM_DERIVATIVES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `m:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ADD_EQ_0; ARITH; ADD_SUB]];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_EQ_0; ARITH; ARITH_RULE `(2 * p + 2) - 1 = 2 * p + 1`] THEN
  REWRITE_TAC[real_pow; CPRODUCT_CLAUSES_NUMSEG; ARITH; COMPLEX_SUB_RZERO;
              COMPLEX_MUL_LID] THEN
  REWRITE_TAC[REAL_POW_NEG; EVEN_ADD; EVEN_MULT; ARITH; REAL_POW_ONE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SIMP_TAC[EVEN_SUB; EVEN_MULT; ARITH; ARITH_RULE
            `1 <= k ==> ~(2 * k = 0) /\ ~(2 * k <= 1) /\ ~(k = 0)`] THEN
  SUBGOAL_THEN
   `(\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) * Cx(-- &1) *
         cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) *
         (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1)))) =
    (\x. (Cx(-- &1) * cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) *
         Cx(bernoulli (2 * p + 1) (frac(drop x))) *
         (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
               ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW; LIFT_DROP;
               REAL_POS] THEN
  REWRITE_TAC[hurwitz_zeta_em] THEN
  REWRITE_TAC[COMPLEX_RING
   `c * (Cx(-- &1) * x - Cx(-- &1) * y) = c * y - c * x`] THEN
  REWRITE_TAC[VSUM_SUB_NUMSEG] THEN
  MP_TAC(ISPECL [`\i. (a + Cx(&i)) cpow (--s)`; `0`; `m:num`; `n:num`]
    VSUM_COMBINE_R) THEN
  MP_TAC(ISPECL [`\i. (a + Cx(&i)) cpow (--s)`; `m:num`; `n:num`]
    VSUM_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(SPEC `2 * p + 1` FACT_NZ) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let HURWITZ_ZETA_EM_INCREMENT = prove
 (`!p. ?M. &0 < M /\
           !a s n. &0 < Re a /\ 1 <= n /\ &1 - &2 * &p <= Re s
                   ==> norm(hurwitz_zeta_em p a s (n + 1) -
                            hurwitz_zeta_em p a s n) <=
                       M * norm(cproduct(1..2 * p + 1)
                                  (\i. s + Cx(&i) - Cx(&1))) *
                       exp(pi / &2 * abs(Im s)) / &n pow 2`,
  GEN_TAC THEN
  ABBREV_TAC `M = max (&(2 * p + 1) / &2) (&1) *
                  abs(bernoulli (2 * (2 * p + 1) DIV 2) (&0)) + &1` THEN
  EXISTS_TAC `M:real` THEN
  SUBGOAL_THEN `!x. abs(bernoulli (2 * p + 1) (frac x)) <= M` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "M" THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= y + &1`) THEN
    MATCH_MP_TAC BERNOULLI_BOUND THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    MP_TAC(SPEC `x:real` FLOOR_FRAC) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `a:complex`; `s:complex`; `n:num`; `n + 1`]
    HURWITZ_ZETA_EM_DIFF) THEN
  ASM_REWRITE_TAC[LE_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) *
    (M * exp(pi / &2 * abs(Im s)) / &n pow 2)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  SIMP_TAC[NORM_POS_LE; REAL_LE_DIV; REAL_POS] THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; FACT_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x * &1 <= x * y ==> x <= x * y`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE; REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `2 * p + 1` FACT_LT) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
         (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1)))`;
    `lift(&n)`; `lift(&(n + 1))`;
    `integral (interval[lift(&n),lift(&(n + 1))])
       (\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
            (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))`;
    `M * exp(pi / &2 * abs(Im s)) / &n pow 2`] HAS_INTEGRAL_BOUND) THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_OF_NUM_LE; LE_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `(n + &1) - n = &1`;
              REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
  MP_TAC(ISPECL [`a:complex`; `--s - Cx(&(2 * p) + &1)`; `x:real`; `&n`]
    NORM_CPOW_OFFSET_LE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LT; LE_1] THEN
  REWRITE_TAC[RE_SUB; RE_NEG; RE_CX; IM_SUB; IM_NEG; IM_CX] THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_ABS_NEG] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  SUBGOAL_THEN `inv(&n pow 2) = &n rpow (--(&2))` SUBST1_TAC THENL
   [SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The approximants are entire functions of s.                               *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_CPOW_PRIMITIVE = prove
 (`!w t. ~(w = Cx(&0))
         ==> (\s. if s = Cx(&1) then clog w
                  else (w cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s))
             holomorphic_on t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MP_TAC(ISPECL [`\u. (w:complex) cpow u`; `(:complex)`; `Cx(&0)`]
        POLE_LEMMA_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_derivative (\u. (w:complex) cpow u) (Cx(&0)) = clog w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MP_TAC(ISPECL [`w:complex`; `Cx(&0)`]
      HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT) THEN
    ASM_REWRITE_TAC[CPOW_N; complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CPOW_N; complex_pow; COMPLEX_SUB_RZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\s. if s = Cx(&1) then clog w
         else (w cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)) =
    (\u. if u = Cx(&0) then clog w else (w cpow u - Cx(&1)) / u) o
    (\s. Cx(&1) - s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) - s = Cx(&0) <=> s = Cx(&1)`];
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `(:complex)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID]]);;

let HOLOMORPHIC_ON_HURWITZ_ZETA_EM = prove
 (`!p a n t. &0 < Re a
             ==> (\s. hurwitz_zeta_em p a s n) holomorphic_on t`,
  let lemma = prove
   (`!t. ((--):complex->complex) holomorphic_on t`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
    MP_TAC(ISPECL [`\z:complex. z`; `t:complex->bool`]
      HOLOMORPHIC_ON_NEG) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[hurwitz_zeta_em] THEN
  SUBGOAL_THEN `~(a + Cx(&n) = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[lemma];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_div] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    REWRITE_TAC[lemma];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CPOW_PRIMITIVE] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_SUB;
             HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[lemma; HOLOMORPHIC_ON_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Local uniform convergence, and the limit.                                 *)
(* ------------------------------------------------------------------------- *)

let HURWITZ_ZETA_EM_UNIFORM = prove
 (`!p a s0.
        &0 < Re a /\ &1 - &2 * &p < Re s0
        ==> ?d l. &0 < d /\
                  (!s. s IN cball(s0,d) ==> &1 - &2 * &p < Re s) /\
                  !e. &0 < e
                      ==> ?N. !n s. N <= n /\ s IN cball(s0,d)
                                    ==> dist(hurwitz_zeta_em p a s n,l s) < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = (Re s0 - (&1 - &2 * &p)) / &2` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN cball(s0,d)
        ==> &1 - &2 * &p < Re s /\ abs(Im s) <= abs(Im s0) + d`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CBALL; dist] THEN X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `s0 - s:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; IM_SUB] THEN EXPAND_TAC "d" THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC
   (SPEC `p:num` HURWITZ_ZETA_EM_INCREMENT) THEN
  SUBGOAL_THEN
   `?B. &0 < B /\
        !s. s IN cball(s0,d)
            ==> norm(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) <= B`
  (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`\s. cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))`;
      `cball(s0:complex,d)`] COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_CBALL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_SUB;
               HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s n. hurwitz_zeta_em p a s (n + 1) - hurwitz_zeta_em p a s n`;
    `\n. (M * B * exp(pi / &2 * (abs(Im s0) + d))) * inv(&n pow 2)`;
    `\s:complex. s IN cball(s0,d)`; `from 1`]
   SERIES_COMPARISON_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE] THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN REWRITE_TAC[LE_REFL];
      EXISTS_TAC `1` THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `s:complex`] THEN
      REWRITE_TAC[IN_FROM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:complex`; `s:complex`; `n:num`]) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:complex->complex` (LABEL_TAC "*")) THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `\s. l s + hurwitz_zeta_em p a s 1`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 2` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `s:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - 1`; `s:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FROM_INTER_NUMSEG; VSUM_DIFFS_ALT] THEN
  ASM_SIMP_TAC[ARITH_RULE `N + 2 <= n ==> 1 <= n - 1 /\ n - 1 + 1 = n`] THEN
  CONV_TAC NORM_ARITH);;

let HURWITZ_ZETA_EM_STEP = prove
 (`!p a s. &0 < Re a /\ --(&2 * &p + &1) < Re s
           ==> ((\n. hurwitz_zeta_em (p + 1) a s n - hurwitz_zeta_em p a s n)
                --> Cx(&0)) sequentially`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hurwitz_zeta_em; GSYM ADD1; VSUM_CLAUSES_NUMSEG;
              ARITH_RULE `1 <= SUC p`] THEN
  REWRITE_TAC[COMPLEX_RING
   `(v - (h + x - (s + t))) - (v - (h + x - s)):complex = t`] THEN
  MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
  MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
  MATCH_MP_TAC LIM_CPOW_OFFSET THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RE_SUB; RE_NEG; RE_CX] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC p - 1 = 2 * p + 1`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  ASM_REAL_ARITH_TAC);;

let HURWITZ_ZETA_EM_MONO = prove
 (`!p q a s l.
        &0 < Re a /\ &1 - &2 * &p < Re s /\ p <= q /\
        (hurwitz_zeta_em p a s --> l) sequentially
        ==> (hurwitz_zeta_em q a s --> l) sequentially`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LE_EXISTS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:num` THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL [`p + d:num`; `a:complex`; `s:complex`]
    HURWITZ_ZETA_EM_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    MP_TAC(SPEC `d:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_ADD) THEN
  REWRITE_TAC[COMPLEX_ADD_RID; ADD1] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let HURWITZ_ZETA_EM_WEAK = prove
 (`!p a s. &0 < Re a /\ &1 - &2 * &p < Re s
           ==> (hurwitz_zeta_em p a s -->
                hurwitz_zeta a s - inv(s - Cx(&1))) sequentially`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hurwitz_zeta; COMPLEX_RING `(i + l) - i:complex = l`] THEN
  ABBREV_TAC `q = @p. &1 - &2 * &p < Re s` THEN
  SUBGOAL_THEN `&1 - &2 * &q < Re s` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. &1 - &2 * &p < Re s
        ==> ?l. (hurwitz_zeta_em p a s --> l) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:num`; `a:complex`; `s:complex`]
      HURWITZ_ZETA_EM_UNIFORM) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:real`; `l:complex->complex`] THEN STRIP_TAC THEN
    EXISTS_TAC `(l:complex->complex) s` THEN
    REWRITE_TAC[LIM_SEQUENTIALLY] THEN
    ASM_MESON_TAC[CENTRE_IN_CBALL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:complex`) THEN
  SUBGOAL_THEN `lim sequentially (hurwitz_zeta_em q a s) = l` SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `hurwitz_zeta_em q a s` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    REWRITE_TAC[lim] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `m:complex = l` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `hurwitz_zeta_em (MAX p q) a s` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THEN
  MATCH_MP_TAC HURWITZ_ZETA_EM_MONO THENL
   [EXISTS_TAC `p:num`; EXISTS_TAC `q:num`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HURWITZ_ZETA_EM = prove
 (`!p a s. &0 < Re a /\ --(&2 * &p) < Re s
           ==> (hurwitz_zeta_em p a s -->
                hurwitz_zeta a s - inv(s - Cx(&1))) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p + 1`; `a:complex`; `s:complex`] HURWITZ_ZETA_EM_WEAK) THEN
  MP_TAC(SPECL [`p:num`; `a:complex`; `s:complex`] HURWITZ_ZETA_EM_STEP) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_SUB) THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation: the function minus its pole is entire.             *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE = prove
 (`!a. &0 < Re a
       ==> (\s. hurwitz_zeta a s - inv(s - Cx(&1))) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. (\s. hurwitz_zeta a s - inv(s - Cx(&1))) holomorphic_on
        {s | Re s > &1 - &2 * &p}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
    EXISTS_TAC `\n s. hurwitz_zeta_em p a s n` THEN
    ASM_SIMP_TAC[OPEN_HALFSPACE_RE_GT; HOLOMORPHIC_ON_HURWITZ_ZETA_EM] THEN
    X_GEN_TAC `s0:complex` THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:complex`; `s0:complex`]
      HURWITZ_ZETA_EM_UNIFORM) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:real`; `l:complex->complex`] THEN STRIP_TAC THEN
    EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN
    SUBGOAL_THEN
     `!s. s IN cball(s0,d)
          ==> (l:complex->complex) s = hurwitz_zeta a s - inv(s - Cx(&1))`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
      EXISTS_TAC `hurwitz_zeta_em p a s` THEN
      ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; HURWITZ_ZETA_EM_WEAK] THEN
      REWRITE_TAC[LIM_SEQUENTIALLY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; GSYM dist] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:complex`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(SPEC `&1 - Re z` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(SPEC `p:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

let HOLOMORPHIC_ON_HURWITZ_ZETA = prove
 (`!a t. &0 < Re a /\ ~(Cx(&1) IN t) ==> (hurwitz_zeta a) holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hurwitz_zeta a =
    \s. (hurwitz_zeta a s - inv(s - Cx(&1))) + inv(s - Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE; SUBSET_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]]);;

let COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA = prove
 (`!a s. &0 < Re a /\ ~(s = Cx(&1))
         ==> (hurwitz_zeta a) complex_differentiable at s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:complex`; `(:complex) DELETE Cx(&1)`]
    HOLOMORPHIC_ON_HURWITZ_ZETA) THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DELETE; OPEN_UNIV;
           complex_differentiable] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE; IN_UNIV]);;

let CONTINUOUS_AT_HURWITZ_ZETA = prove
 (`!a s. &0 < Re a /\ ~(s = Cx(&1)) ==> (hurwitz_zeta a) continuous at s`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
           COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA]);;

let CONTINUOUS_ON_HURWITZ_ZETA = prove
 (`!a t. &0 < Re a /\ ~(Cx(&1) IN t) ==> (hurwitz_zeta a) continuous_on t`,
  SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_HURWITZ_ZETA]);;

let HURWITZ_ZETA_POLE = prove
 (`!a. &0 < Re a
       ==> ((\s. (s - Cx(&1)) * hurwitz_zeta a s) --> Cx(&1)) (at(Cx(&1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\s. (s - Cx(&1)) * (hurwitz_zeta a s - inv(s - Cx(&1))) + Cx(&1)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `a:complex` HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN REWRITE_TAC[CONTINUOUS_AT] THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [SPEC `hurwitz_zeta a (Cx(&1)) - inv(Cx(&1) - Cx(&1))` (COMPLEX_RING
     `!x. Cx(&1) = (Cx(&1) - Cx(&1)) * x + Cx(&1)`)] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID]);;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series, the shift, and the values at 1 and 0.               *)
(* ------------------------------------------------------------------------- *)

let HURWITZ_ZETA_SUMS = prove
 (`!a s. &0 < Re a /\ &1 < Re s
         ==> ((\n. (a + Cx(&n)) cpow (--s)) sums hurwitz_zeta a s) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`0`; `a:complex`; `s:complex`] HURWITZ_ZETA_EM_WEAK) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  MP_TAC(SPECL [`a:complex`; `--s`] LIM_CPOW_OFFSET) THEN
  MP_TAC(SPECL [`a:complex`; `Cx(&1) - s`] LIM_CPOW_OFFSET) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RE_NEG; RE_SUB; RE_CX] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. hurwitz_zeta_em 0 a s n +
          (a + Cx(&n)) cpow (--s) / Cx(&2) +
          ((a + Cx(&n)) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s))
     --> (hurwitz_zeta a s - inv(s - Cx(&1))) +
         Cx(&0) / Cx(&2) + (Cx(&0) - Cx(&1)) / (Cx(&1) - s)) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THEN
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LIM_SUB THEN
    ASM_REWRITE_TAC[LIM_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_REWRITE_TAC[hurwitz_zeta_em; VSUM_CLAUSES_NUMSEG; ARITH;
                    COMPLEX_VEC_0] THEN
    SPEC_TAC(`vsum (0..n) (\i. (a + Cx (&i)) cpow --s)`,`v:complex`) THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD]);;

let HURWITZ_ZETA_EM_SHIFT = prove
 (`!p a s n. hurwitz_zeta_em p a s (n + 1) =
             a cpow (--s) + hurwitz_zeta_em p (a + Cx(&1)) s n`,
  REWRITE_TAC[FUN_EQ_THM; hurwitz_zeta_em] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP VSUM_CLAUSES_LEFT (ARITH_RULE `0 <= n + 1`)] THEN
  REWRITE_TAC[VSUM_OFFSET; COMPLEX_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
  REWRITE_TAC[COMPLEX_RING `a + n + Cx(&1) = (a + Cx(&1)) + n`] THEN
  CONV_TAC COMPLEX_RING);;

let HURWITZ_ZETA_SHIFT = prove
 (`!a s. &0 < Re a
         ==> hurwitz_zeta a s = a cpow (--s) + hurwitz_zeta (a + Cx(&1)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&1 - Re s` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  SUBGOAL_THEN `&1 - &2 * &p < Re s` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `hurwitz_zeta a s - inv(s - Cx(&1)) =
    a cpow (--s) + (hurwitz_zeta (a + Cx(&1)) s - inv(s - Cx(&1)))`
  MP_TAC THENL
   [ALL_TAC;
    SPEC_TAC(`inv(s - Cx(&1))`,`i:complex`) THEN CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `\n. hurwitz_zeta_em p a s (n + 1)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `hurwitz_zeta_em p a s` SEQ_OFFSET) THEN
    ASM_SIMP_TAC[HURWITZ_ZETA_EM_WEAK];
    REWRITE_TAC[HURWITZ_ZETA_EM_SHIFT] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST; ETA_AX] THEN
    MATCH_MP_TAC HURWITZ_ZETA_EM_WEAK THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC]);;

let HURWITZ_ZETA_1 = prove
 (`!a. &0 < Re a
       ==> ((\n. vsum(0..n) (\i. inv(a + Cx(&i))) - clog(a + Cx(&n)))
            --> hurwitz_zeta a (Cx(&1))) sequentially`,
  let lemma = prove
   (`!z. z cpow (--Cx(&1)) = inv z`,
    GEN_TAC THEN REWRITE_TAC[CPOW_NEG; CPOW_N; COMPLEX_POW_1] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_INV_0]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `a:complex`; `Cx(&1)`] HURWITZ_ZETA_EM) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; RE_CX; REAL_LT_01] THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_INV_0; COMPLEX_SUB_RZERO] THEN
  MP_TAC(SPECL [`a:complex`; `--Cx(&1)`] LIM_CPOW_OFFSET) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RE_NEG; RE_CX] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx(&2))` o MATCH_MP LIM_COMPLEX_RMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_ADD) THEN
  REWRITE_TAC[COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[hurwitz_zeta_em; VSUM_CLAUSES_NUMSEG; ARITH; COMPLEX_VEC_0;
              lemma; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let HURWITZ_ZETA_0 = prove
 (`!a. &0 < Re a ==> hurwitz_zeta a (Cx(&0)) = Cx(&1) / Cx(&2) - a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hurwitz_zeta a (Cx(&0)) - inv(Cx(&0) - Cx(&1)) =
    hurwitz_zeta_em 1 a (Cx(&0)) 0`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `hurwitz_zeta_em 1 a (Cx(&0))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HURWITZ_ZETA_EM THEN
      ASM_REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    MP_TAC(SPECL [`1`; `a:complex`; `Cx(&0)`; `0`; `n:num`]
      HURWITZ_ZETA_EM_DIFF) THEN
    ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[CPRODUCT_CLAUSES_LEFT; ARITH] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
                complex_div; COMPLEX_NEG_0];
    ALL_TAC] THEN
  REWRITE_TAC[hurwitz_zeta_em; VSUM_SING_NUMSEG; COMPLEX_ADD_RID] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; CPRODUCT_SING_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH; COMPLEX_NEG_0;
              COMPLEX_SUB_RZERO] THEN
  ASM_REWRITE_TAC[CPOW_N; complex_pow; COMPLEX_POW_1] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The values at the negative integers.                                      *)
(* ------------------------------------------------------------------------- *)

let HURWITZ_ZETA_TERMINATING = prove
 (`!p a s. &0 < Re a /\ --(&2 * &p) < Re s /\
           cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) = Cx(&0)
           ==> hurwitz_zeta a s = inv(s - Cx(&1)) + hurwitz_zeta_em p a s 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hurwitz_zeta a s - inv(s - Cx(&1)) = hurwitz_zeta_em p a s 0`
  MP_TAC THENL
   [ALL_TAC;
    SPEC_TAC(`inv(s - Cx(&1))`,`i:complex`) THEN CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `hurwitz_zeta_em p a s` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; HURWITZ_ZETA_EM] THEN
  MATCH_MP_TAC LIM_EVENTUALLY THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(SPECL [`p:num`; `a:complex`; `s:complex`; `0`; `n:num`]
    HURWITZ_ZETA_EM_DIFF) THEN
  ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_NEG_0]);;

let VSUM_BERNOULLI_EVEN = prove
 (`!g:num->complex p.
        vsum(1..p) (\k. Cx(bernoulli (2 * k) (&0) / &(FACT(2 * k))) *
                        g(2 * k)) =
        vsum(2..2 * p + 1) (\j. Cx(bernoulli j (&0) / &(FACT j)) * g j)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH] THEN
    SIMP_TAC[VSUM_TRIV_NUMSEG; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC p + 1 = SUC(SUC(2 * p + 1))`] THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`;
                  ARITH_RULE `2 <= SUC(SUC(2 * p + 1)) /\
                              2 <= SUC(2 * p + 1)`] THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * p + 1) = 2 * SUC p`] THEN
  SUBGOAL_THEN `bernoulli (SUC(2 * SUC p)) (&0) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN CONJ_TAC THENL
     [REWRITE_TAC[ODD; ODD_MULT; ARITH]; ARITH_TAC];
    REWRITE_TAC[real_div; REAL_MUL_LZERO; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID; GSYM COMPLEX_ADD_ASSOC; COMPLEX_VEC_0]]);;

let CPRODUCT_NEG_NUM_SHIFT = prove
 (`!m j. cproduct(1..j) (\i. --Cx(&m) + Cx(&i) - Cx(&1)) =
         if j <= m then Cx(--(&1) pow j * &(FACT m) / &(FACT(m - j)))
         else Cx(&0)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH; LE_0; SUB_0; real_pow] THEN
    AP_TERM_TAC THEN MP_TAC(SPEC `m:num` FACT_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC j`] THEN
  ASM_CASES_TAC `SUC j <= m` THENL
   [ASM_SIMP_TAC[ARITH_RULE `SUC j <= m ==> j <= m`] THEN
    SUBGOAL_THEN `m - j = SUC(m - SUC j)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[FACT; real_pow; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUC;
                GSYM CX_NEG; GSYM CX_ADD; GSYM CX_SUB; GSYM CX_MUL] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `&m = &(m - SUC j) + &j + &1` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `m - SUC j` FACT_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MP_TAC(SPEC `m - SUC j` REAL_POS) THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `j:num = m` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    CONV_TAC COMPLEX_RING]);;

let HURWITZ_ZETA_NEG_NUM = prove
 (`!a m. &0 < a
         ==> hurwitz_zeta (Cx a) (--Cx(&m)) =
             --Cx(bernoulli (m + 1) a / &(m + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m + 1`; `Cx a`; `--Cx(&m)`] HURWITZ_ZETA_TERMINATING) THEN
  ASM_REWRITE_TAC[RE_CX; RE_NEG; CPRODUCT_NEG_NUM_SHIFT] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH_RULE `~(2 * (m + 1) + 1 <= m)`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(--Cx(&m) = Cx(&1)) /\ ~(Cx a = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hurwitz_zeta_em; VSUM_SING_NUMSEG; COMPLEX_ADD_RID;
                  COMPLEX_NEG_NEG] THEN
  MP_TAC(ISPECL
   [`\j. cproduct(1..j - 1) (\i. --Cx(&m) + Cx(&i) - Cx(&1)) *
         Cx a cpow (Cx(&m) - Cx(&(j - 1)))`; `m + 1`]
   VSUM_BERNOULLI_EVEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CPRODUCT_NEG_NUM_SHIFT] THEN
  MP_TAC(ISPECL
   [`\j. Cx(bernoulli j (&0) / &(FACT j)) *
         (if j - 1 <= m
          then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
          else Cx(&0)) *
         Cx a cpow (Cx(&m) - Cx(&(j - 1)))`;
    `2`; `m + 1`; `2 * (m + 1) + 1`] VSUM_COMBINE_R) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `vsum ((m + 1) + 1..2 * (m + 1) + 1)
     (\j. Cx(bernoulli j (&0) / &(FACT j)) *
         (if j - 1 <= m
          then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
          else Cx(&0)) *
         Cx a cpow (Cx(&m) - Cx(&(j - 1)))) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(m + 1) + 1 <= j ==> ~(j - 1 <= m)`] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    REWRITE_TAC[COMPLEX_ADD_RID]] THEN
  SUBGOAL_THEN
   `vsum (2..m + 1)
     (\j. Cx(bernoulli j (&0) / &(FACT j)) *
         (if j - 1 <= m
          then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
          else Cx(&0)) *
         Cx a cpow (Cx(&m) - Cx(&(j - 1)))) =
    Cx(sum (2..m + 1)
     (\j. bernoulli j (&0) / &(FACT j) *
          (-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1)))) *
          a pow (m - (j - 1))))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_CX; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= m + 1 ==> j - 1 <= m`] THEN
    REWRITE_TAC[CX_MUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM CX_SUB; REAL_OF_NUM_SUB;
                 ARITH_RULE `j <= m + 1 ==> j - 1 <= m`] THEN
    ASM_REWRITE_TAC[CPOW_N; CX_POW];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - --x = x + Cx(&1)`] THEN
  REWRITE_TAC[GSYM CX_ADD; REAL_OF_NUM_ADD] THEN
  ASM_REWRITE_TAC[CPOW_N; GSYM CX_POW] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_SUB; GSYM CX_ADD; GSYM CX_DIV;
              GSYM CX_INV; CX_INJ] THEN
  SUBGOAL_THEN
   `sum (2..m + 1)
     (\j. bernoulli j (&0) / &(FACT j) *
          (-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1)))) *
          a pow (m - (j - 1))) =
    sum (2..m + 1)
     (\j. --(&(binom(m + 1,j)) * bernoulli j (&0) * a pow ((m + 1) - j)) /
          &(m + 1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE
     `2 <= j /\ j <= m + 1 ==> m - (j - 1) = (m + 1) - j`] THEN
    ASM_CASES_TAC `bernoulli j (&0) = &0` THENL
     [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `-- &1 pow (j - 1) = -- &1` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE; EVEN_SUB; ARITH] THEN
      UNDISCH_TAC `~(bernoulli j (&0) = &0)` THEN
      REWRITE_TAC[BERNOULLI_NUMBER_EQ_0; GSYM NOT_EVEN] THEN
      ASM_CASES_TAC `EVEN j` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`(m + 1) - j`; `j:num`] BINOM_FACT) THEN
    ASM_SIMP_TAC[SUB_ADD] THEN
    REWRITE_TAC[GSYM ADD1; FACT] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_SUC] THEN
    MAP_EVERY (MP_TAC o C SPEC FACT_NZ) [`SUC m - j`; `j:num`; `m:num`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV)
   [BERNOULLI_EXPANSION] THEN
  REWRITE_TAC[MATCH_MP SUM_CLAUSES_LEFT (ARITH_RULE `0 <= m + 1`)] THEN
  REWRITE_TAC[MATCH_MP SUM_CLAUSES_LEFT (ARITH_RULE `0 + 1 <= m + 1`)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[binom; BINOM_1; SUB_0; ADD_SUB; CONJUNCT1 bernoulli] THEN
  REWRITE_TAC[BERNOULLI_CONV `bernoulli 1 (&0)`] THEN
  REWRITE_TAC[real_div; SUM_RMUL; SUM_NEG] THEN
  SPEC_TAC(`sum (2..m + 1)
     (\j. &(binom (m + 1,j)) * bernoulli j (&0) * a pow ((m + 1) - j))`,
    `s:real`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_POW_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `m:num` REAL_POS) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Riemann zeta function.                                                *)
(* ------------------------------------------------------------------------- *)

let riemann_zeta = new_definition
 `riemann_zeta s = hurwitz_zeta (Cx(&1)) s`;;

let RIEMANN_ZETA_SUMS = prove
 (`!s. &1 < Re s
       ==> ((\n. Cx(&1) / Cx(&n) cpow s) sums riemann_zeta s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Cx(&1)`; `s:complex`] HURWITZ_ZETA_SUMS) THEN
  ASM_REWRITE_TAC[RE_CX; REAL_LT_01; riemann_zeta] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `1 = 0 + 1`] THEN
  REWRITE_TAC[GSYM SUMS_REINDEX] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[CPOW_NEG; complex_div; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
  REWRITE_TAC[COMPLEX_ADD_SYM]);;

let HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE = prove
 (`(\s. riemann_zeta s - inv(s - Cx(&1))) holomorphic_on (:complex)`,
  REWRITE_TAC[riemann_zeta] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE THEN
  REWRITE_TAC[RE_CX; REAL_LT_01]);;

let HOLOMORPHIC_ON_RIEMANN_ZETA = prove
 (`!t. ~(Cx(&1) IN t) ==> riemann_zeta holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `riemann_zeta = hurwitz_zeta (Cx(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; riemann_zeta]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA THEN
  ASM_REWRITE_TAC[RE_CX; REAL_LT_01]);;

let COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA = prove
 (`!s. ~(s = Cx(&1)) ==> riemann_zeta complex_differentiable at s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `riemann_zeta = hurwitz_zeta (Cx(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; riemann_zeta]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA THEN
  ASM_REWRITE_TAC[RE_CX; REAL_LT_01]);;

let CONTINUOUS_AT_RIEMANN_ZETA = prove
 (`!s. ~(s = Cx(&1)) ==> riemann_zeta continuous at s`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
           COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA]);;

let CONTINUOUS_ON_RIEMANN_ZETA = prove
 (`!t. ~(Cx(&1) IN t) ==> riemann_zeta continuous_on t`,
  SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_RIEMANN_ZETA]);;

let RIEMANN_ZETA_POLE = prove
 (`((\s. (s - Cx(&1)) * riemann_zeta s) --> Cx(&1)) (at(Cx(&1)))`,
  REWRITE_TAC[riemann_zeta] THEN MATCH_MP_TAC HURWITZ_ZETA_POLE THEN
  REWRITE_TAC[RE_CX; REAL_LT_01]);;

let RIEMANN_ZETA_0 = prove
 (`riemann_zeta(Cx(&0)) = --(Cx(&1) / Cx(&2))`,
  SIMP_TAC[riemann_zeta; HURWITZ_ZETA_0; RE_CX; REAL_LT_01] THEN
  CONV_TAC COMPLEX_RING);;

let RIEMANN_ZETA_1 = prove
 (`riemann_zeta(Cx(&1)) = Cx euler_mascheroni`,
  REWRITE_TAC[riemann_zeta] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `\n. vsum(0..n) (\i. inv(Cx(&1) + Cx(&i))) -
                  clog(Cx(&1) + Cx(&n))` THEN
  SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; HURWITZ_ZETA_1; RE_CX; REAL_LT_01] THEN
  MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET EULER_MASCHERONI)) THEN
  REWRITE_TAC[REALLIM_COMPLEX; o_DEF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[CX_SUB] THEN BINOP_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
     [ARITH_RULE `1 = 0 + 1`] THEN
    REWRITE_TAC[SUM_OFFSET] THEN
    SIMP_TAC[GSYM VSUM_CX; FINITE_NUMSEG] THEN
    REWRITE_TAC[CX_INV; GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
    REWRITE_TAC[COMPLEX_ADD_SYM];
    REWRITE_TAC[GSYM CX_ADD; REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[ARITH_RULE `1 + n = n + 1`] THEN
    MATCH_MP_TAC CX_LOG THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC]);;

let RIEMANN_ZETA_NEG_NUM = prove
 (`!m. riemann_zeta(--Cx(&m)) = --Cx(bernoulli (m + 1) (&1) / &(m + 1))`,
  SIMP_TAC[riemann_zeta; HURWITZ_ZETA_NEG_NUM; REAL_LT_01]);;

let RIEMANN_ZETA_NEG_NUM_ALT = prove
 (`!m. 1 <= m
       ==> riemann_zeta(--Cx(&m)) = --Cx(bernoulli (m + 1) (&0) / &(m + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RIEMANN_ZETA_NEG_NUM; BERNOULLI_1] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> ~(m + 1 = 1)`]);;

let RIEMANN_ZETA_NEG_EVEN = prove
 (`!n. 1 <= n ==> riemann_zeta(--Cx(&(2 * n))) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RIEMANN_ZETA_NEG_NUM; BERNOULLI_1] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(2 * n + 1 = 1)`] THEN
  SUBGOAL_THEN `bernoulli (2 * n + 1) (&0) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN
    REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ASM_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_LZERO; COMPLEX_NEG_0]]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation, and real values at real arguments.                   *)
(* ------------------------------------------------------------------------- *)

let CNJ_HURWITZ_ZETA_EM = prove
 (`!p a s n. &0 < Re a
             ==> cnj(hurwitz_zeta_em p a s n) =
                 hurwitz_zeta_em p (cnj a) (cnj s) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i z. cnj((a + Cx(&i)) cpow z) = (cnj a + Cx(&i)) cpow (cnj z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`a + Cx(&i)`; `z:complex`] CNJ_CPOW) THEN
    REWRITE_TAC[CNJ_ADD; CNJ_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
    MP_TAC(SPEC `i:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cnj(clog(a + Cx(&n))) = clog(cnj a + Cx(&n))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `a + Cx(&n)` CNJ_CLOG) THEN
    REWRITE_TAC[CNJ_ADD; CNJ_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[hurwitz_zeta_em; CNJ_SUB; CNJ_ADD; CNJ_DIV; CNJ_MUL; CNJ_CX] THEN
  SIMP_TAC[CNJ_VSUM; CNJ_CPRODUCT; FINITE_NUMSEG] THEN
  ASM_REWRITE_TAC[CNJ_SUB; CNJ_ADD; CNJ_DIV; CNJ_MUL; CNJ_CX; CNJ_NEG] THEN
  REWRITE_TAC[CNJ_EQ_CX] THEN
  REWRITE_TAC[MESON[]
   `cnj(if b then x else y) = if b then cnj x else cnj y`] THEN
  SIMP_TAC[CNJ_CPRODUCT; FINITE_NUMSEG] THEN
  ASM_REWRITE_TAC[CNJ_SUB; CNJ_ADD; CNJ_DIV; CNJ_MUL; CNJ_CX; CNJ_NEG]);;

let CNJ_HURWITZ_ZETA = prove
 (`!a s. &0 < Re a
         ==> cnj(hurwitz_zeta a s) = hurwitz_zeta (cnj a) (cnj s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--Re s` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  SUBGOAL_THEN `--(&2 * &p) < Re s` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `cnj(hurwitz_zeta a s - inv(s - Cx(&1))) =
    hurwitz_zeta (cnj a) (cnj s) - inv(cnj s - Cx(&1))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[CNJ_SUB; CNJ_INV; CNJ_CX] THEN
    SPEC_TAC(`inv(cnj s - Cx(&1))`,`i:complex`) THEN
    CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `hurwitz_zeta_em p (cnj a) (cnj s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a:complex`; `s:complex`] HURWITZ_ZETA_EM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM LIM_CNJ]) THEN
    ASM_SIMP_TAC[CNJ_HURWITZ_ZETA_EM; ETA_AX];
    MATCH_MP_TAC HURWITZ_ZETA_EM THEN ASM_REWRITE_TAC[RE_CNJ]]);;

let REAL_HURWITZ_ZETA = prove
 (`!a s. real a /\ &0 < Re a /\ real s ==> real(hurwitz_zeta a s)`,
  REWRITE_TAC[REAL_CNJ] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CNJ_HURWITZ_ZETA] THEN ASM_MESON_TAC[]);;

let CNJ_RIEMANN_ZETA = prove
 (`!s. cnj(riemann_zeta s) = riemann_zeta(cnj s)`,
  SIMP_TAC[riemann_zeta; CNJ_HURWITZ_ZETA; RE_CX; REAL_LT_01; CNJ_CX]);;

let REAL_RIEMANN_ZETA = prove
 (`!s. real s ==> real(riemann_zeta s)`,
  SIMP_TAC[riemann_zeta; REAL_HURWITZ_ZETA; REAL_CX; RE_CX; REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Regrouping a series by residue classes.                                   *)
(* ------------------------------------------------------------------------- *)

let VSUM_RESIDUE_CLASSES = prove
 (`!f:num->real^N d n.
        vsum(1..(n + 1) * d) f =
        vsum(1..d) (\r. vsum(0..n) (\m. f(r + m * d)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; VSUM_SING_NUMSEG; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(SUC n + 1) * d = (n + 1) * d + d`] THEN
  SIMP_TAC[VSUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`] THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SIMP_TAC[VSUM_ADD; FINITE_NUMSEG] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) * d + 1 = 1 + (n + 1) * d`;
              ARITH_RULE `(n + 1) * d + d = d + (n + 1) * d`] THEN
  REWRITE_TAC[VSUM_OFFSET] THEN
  REWRITE_TAC[ADD1]);;

let SERIES_RESIDUE_CLASSES = prove
 (`!f:num->real^N d l.
        ~(d = 0) /\ summable (from 1) f /\
        (!r. 1 <= r /\ r <= d ==> ((\m. f(r + m * d)) sums l r) (from 0))
        ==> (f sums vsum(1..d) l) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [summable]) THEN
  DISCH_THEN(X_CHOOSE_TAC `s:real^N`) THEN
  SUBGOAL_THEN `vsum(1..d) l:real^N = s` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `\n. vsum(1..(n + 1) * d) (f:num->real^N)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_RESIDUE_CLASSES] THEN MATCH_MP_TAC LIM_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `r:num` THEN
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
    REWRITE_TAC[sums; FROM_0; INTER_UNIV];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [sums]) THEN
    REWRITE_TAC[FROM_INTER_NUMSEG] THEN
    DISCH_THEN(MP_TAC o SPEC `\n. (n + 1) * d` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ_ALT] LIM_SUBSEQUENCE)) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LT_MULT_RCANCEL; LT_ADD_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* L-functions of periodic sequences.                                        *)
(* ------------------------------------------------------------------------- *)

let dirichlet_lfunction = new_definition
 `dirichlet_lfunction d (c:num->complex) s =
        vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) / Cx(&d) cpow s -
        (if s = Cx(&1) then vsum(1..d) c / Cx(&d) * Cx(log(&d))
         else Cx(&0))`;;

let DIRICHLET_LFUNCTION_HURWITZ = prove
 (`!d c s. ~(s = Cx(&1))
           ==> dirichlet_lfunction d c s =
               vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) /
               Cx(&d) cpow s`,
  SIMP_TAC[dirichlet_lfunction; COMPLEX_SUB_RZERO]);;

let DIRICHLET_LFUNCTION_1 = prove
 (`!d c. dirichlet_lfunction d c (Cx(&1)) =
         vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) (Cx(&1))) /
         Cx(&d) -
         vsum(1..d) c / Cx(&d) * Cx(log(&d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dirichlet_lfunction; CPOW_N] THEN
  ASM_CASES_TAC `Cx(&d) = Cx(&0)` THEN ASM_REWRITE_TAC[COMPLEX_POW_1]);;

let PERIODIC_OFFSET_MULT = prove
 (`!c:num->A d. (!n. c(n + d) = c n) ==> !m r. c(r + m * d) = c r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ADD_ASSOC]);;

let PERIODIC_NORM_BOUND = prove
 (`!c:num->real^N d.
        ~(d = 0) /\ (!n. c(n + d) = c n)
        ==> !n. 1 <= n ==> norm(c n) <= sum(1..d) (\r. norm(c r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:num->real^N) n = c(1 + (n - 1) MOD d)` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PERIODIC_OFFSET_MULT) THEN
    DISCH_THEN(MP_TAC o SPECL [`(n - 1) DIV d`; `1 + (n - 1) MOD d`]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`n - 1`; `d:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= n` THEN
    SPEC_TAC(`(n - 1) DIV d * d`,`q:num`) THEN
    SPEC_TAC(`(n - 1) MOD d`,`r:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{1 + (n - 1) MOD d}`; `1..d`;
                 `\r. norm((c:num->real^N) r)`] SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[SUM_SING; FINITE_NUMSEG; NORM_POS_LE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SING_SUBSET; IN_NUMSEG] THEN
  MP_TAC(SPECL [`n - 1`; `d:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(n - 1) MOD d`,`r:num`) THEN ARITH_TAC);;

let DIRICHLET_LFUNCTION_SUMS = prove
 (`!d c s. ~(d = 0) /\ (!n. c(n + d) = c n) /\ &1 < Re s
           ==> ((\n. c n / Cx(&n) cpow s) sums dirichlet_lfunction d c s)
               (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 < Re(Cx(&1))` THEN REWRITE_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_lfunction d c s =
    vsum(1..d) (\r. c r / Cx(&d) cpow s * hurwitz_zeta (Cx(&r / &d)) s)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIRICHLET_LFUNCTION_HURWITZ] THEN
    REWRITE_TAC[complex_div] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_RESIDUE_CLASSES THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
    EXISTS_TAC `\n. Cx(sum(1..d) (\r. norm((c:num->complex) r))) *
                    inv(Cx(&n) cpow Cx(Re s))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
      MATCH_MP_TAC SUMMABLE_ZETA THEN ASM_REWRITE_TAC[RE_CX];
      REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
      REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; REAL_CX; RE_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; REAL_EXP_POS_LE; SUM_POS_LE_NUMSEG;
               NORM_POS_LE];
      EXISTS_TAC `1` THEN REWRITE_TAC[IN_FROM; GE] THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
      ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
      REWRITE_TAC[real_div; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN
      ASM_MESON_TAC[PERIODIC_NORM_BOUND]];
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Cx(&r / &d)`; `s:complex`] HURWITZ_ZETA_SUMS) THEN
    ASM_SIMP_TAC[RE_CX; REAL_LT_DIV; REAL_OF_NUM_LT; LE_1] THEN
    DISCH_THEN(MP_TAC o SPEC `c(r:num) / Cx(&d) cpow s` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERIODIC_OFFSET_MULT th]) THEN
    SUBGOAL_THEN
     `Cx(&(r + m * d)) = Cx(&d) * (Cx(&r / &d) + Cx(&m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; CX_INJ] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
      UNDISCH_TAC `~(d = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(Cx(&d) * (Cx(&r / &d) + Cx(&m))) cpow s =
      Cx(&d) cpow s * (Cx(&r / &d) + Cx(&m)) cpow s`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPOW_MUL_REAL THEN
      REWRITE_TAC[GSYM CX_ADD; REAL_CX; RE_CX; REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN
      SIMP_TAC[REAL_LE_DIV; REAL_POS];
      REWRITE_TAC[CPOW_NEG; complex_div; COMPLEX_INV_MUL;
                  COMPLEX_MUL_ASSOC]]]);;

let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE = prove
 (`!d c. ~(d = 0)
         ==> (\s. dirichlet_lfunction d c s -
                  vsum(1..d) c / Cx(&d) * inv(s - Cx(&1)))
             holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. dirichlet_lfunction d c s -
         vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) =
    (\s. vsum(1..d) (\r. c r * (hurwitz_zeta (Cx(&r / &d)) s -
                               inv(s - Cx(&1)))) / Cx(&d) cpow s -
         vsum(1..d) c / Cx(&d) *
         (if s = Cx(&1) then clog(Cx(&d))
          else (Cx(&d) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; dirichlet_lfunction] THEN
    X_GEN_TAC `s:complex` THEN REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; VSUM_COMPLEX_RMUL; ETA_AX] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LE_1] THEN
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_INV_0; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&d) cpow (Cx(&1) - s) = Cx(&d) / Cx(&d) cpow s`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[CPOW_SUB; CPOW_N; CX_INJ; REAL_OF_NUM_EQ;
                      COMPLEX_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&d) cpow s = Cx(&0)) /\ ~(Cx(&d) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `r:num` THEN
      STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE THEN
      ASM_SIMP_TAC[RE_CX; REAL_LT_DIV; REAL_OF_NUM_LT; LE_1];
      MP_TAC(ISPECL [`Cx(&d)`; `\s:complex. s`; `(:complex)`]
        HOLOMORPHIC_ON_CPOW_RIGHT) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID];
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_PRIMITIVE THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]]);;

let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION = prove
 (`!d c t. ~(d = 0) /\ ~(Cx(&1) IN t)
           ==> (dirichlet_lfunction d c) holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `dirichlet_lfunction d c =
    \s. (dirichlet_lfunction d c s -
         vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) +
        vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_RING `(a - b) + b:complex = a`];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE; SUBSET_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
             HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]]);;

let COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION = prove
 (`!d c s. ~(d = 0) /\ ~(s = Cx(&1))
           ==> (dirichlet_lfunction d c) complex_differentiable at s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`d:num`; `c:num->complex`; `(:complex) DELETE Cx(&1)`]
    HOLOMORPHIC_ON_DIRICHLET_LFUNCTION) THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DELETE; OPEN_UNIV;
           complex_differentiable] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE; IN_UNIV]);;

let CONTINUOUS_AT_DIRICHLET_LFUNCTION = prove
 (`!d c s. ~(d = 0) /\ ~(s = Cx(&1))
           ==> (dirichlet_lfunction d c) continuous at s`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
           COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION]);;

let CONTINUOUS_ON_DIRICHLET_LFUNCTION = prove
 (`!d c t. ~(d = 0) /\ ~(Cx(&1) IN t)
           ==> (dirichlet_lfunction d c) continuous_on t`,
  SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
           HOLOMORPHIC_ON_DIRICHLET_LFUNCTION]);;

let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM = prove
 (`!d c t. ~(d = 0) /\ vsum(1..d) c = Cx(&0)
           ==> (dirichlet_lfunction d c) holomorphic_on t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`]
    HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE) THEN
  ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                  ETA_AX]);;

let DIRICHLET_LFUNCTION_FINITE_PART = prove
 (`!d c. ~(d = 0)
         ==> ((\s. dirichlet_lfunction d c s -
                   vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) -->
              dirichlet_lfunction d c (Cx(&1))) (at(Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`]
    HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
  REWRITE_TAC[CONTINUOUS_AT; COMPLEX_SUB_REFL; COMPLEX_INV_0;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]);;

let DIRICHLET_LFUNCTION_POLE = prove
 (`!d c. ~(d = 0)
         ==> ((\s. (s - Cx(&1)) * dirichlet_lfunction d c s) -->
              vsum(1..d) c / Cx(&d)) (at(Cx(&1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\s. (s - Cx(&1)) *
        (dirichlet_lfunction d c s -
         vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) +
        vsum(1..d) c / Cx(&d)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SPEC_TAC(`vsum(1..d) c / Cx(&d)`,`w:complex`) THEN
    SPEC_TAC(`dirichlet_lfunction d c s`,`z:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `c:num->complex` o
    MATCH_MP DIRICHLET_LFUNCTION_FINITE_PART) THEN
  GEN_REWRITE_TAC LAND_CONV
   [SPEC `dirichlet_lfunction d c (Cx(&1))`
     (COMPLEX_RING `!x. y = (Cx(&1) - Cx(&1)) * x + y`)] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID]);;

let DIRICHLET_LFUNCTION_TRIVIAL = prove
 (`dirichlet_lfunction 1 (\n. Cx(&1)) = riemann_zeta`,
  REWRITE_TAC[FUN_EQ_THM; dirichlet_lfunction; riemann_zeta] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; CPOW_1; COMPLEX_DIV_1; LOG_1;
              COMPLEX_MUL_RZERO; COND_ID; COMPLEX_SUB_RZERO] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_MUL_LID]);;

let DIRICHLET_LFUNCTION_NEG_NUM = prove
 (`!d c m. ~(d = 0)
           ==> dirichlet_lfunction d c (--Cx(&m)) =
               --(Cx(&d) pow m / Cx(&(m + 1))) *
               vsum(1..d) (\r. c r * Cx(bernoulli (m + 1) (&r / &d)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(--Cx(&m) = Cx(&1))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIRICHLET_LFUNCTION_HURWITZ] THEN
  SUBGOAL_THEN
   `vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) (--Cx(&m))) =
    vsum(1..d) (\r. --inv(Cx(&(m + 1))) *
                    c r * Cx(bernoulli (m + 1) (&r / &d)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[HURWITZ_ZETA_NEG_NUM; REAL_LT_DIV; REAL_OF_NUM_LT; LE_1] THEN
    REWRITE_TAC[CX_DIV; complex_div; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG;
                COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  ASM_REWRITE_TAC[CPOW_NEG; CPOW_N; CX_INJ; REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_INV; COMPLEX_MUL_LNEG;
              COMPLEX_MUL_RNEG; COMPLEX_MUL_AC]);;

let CNJ_DIRICHLET_LFUNCTION = prove
 (`!d c s. ~(d = 0)
           ==> cnj(dirichlet_lfunction d c s) =
               dirichlet_lfunction d (\n. cnj(c n)) (cnj s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[dirichlet_lfunction; CNJ_SUB; CNJ_DIV; CNJ_EQ_CX] THEN
  BINOP_TAC THENL
   [BINOP_TAC THENL
     [SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[IN_NUMSEG; CNJ_MUL] THEN X_GEN_TAC `r:num` THEN
      STRIP_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[CNJ_HURWITZ_ZETA; RE_CX; REAL_LT_DIV; REAL_OF_NUM_LT;
                   LE_1; CNJ_CX];
      W(MP_TAC o PART_MATCH (lhand o rand) CNJ_CPOW o lhand o snd) THEN
      ASM_SIMP_TAC[RE_CX; IM_CX; REAL_OF_NUM_LT; LE_1; CNJ_CX]];
    COND_CASES_TAC THEN
    SIMP_TAC[CNJ_MUL; CNJ_DIV; CNJ_CX; CNJ_VSUM; FINITE_NUMSEG]]);;

let DIRICHLET_LFUNCTION_EQ = prove
 (`!d c c' s. (!r. 1 <= r /\ r <= d ==> c r = c' r)
              ==> dirichlet_lfunction d c s = dirichlet_lfunction d c' s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_lfunction] THEN
  SUBGOAL_THEN
   `vsum(1..d) c = vsum(1..d) c' /\
    vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) =
    vsum(1..d) (\r. c' r * hurwitz_zeta (Cx(&r / &d)) s)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_NUMSEG]);;

let DIRICHLET_LFUNCTION_LMUL = prove
 (`!d a c s. dirichlet_lfunction d (\n. a * c n) s =
             a * dirichlet_lfunction d c s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dirichlet_lfunction] THEN
  SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG;
           ETA_AX] THEN
  COND_CASES_TAC THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let DIRICHLET_LFUNCTION_RMUL = prove
 (`!d a c s. dirichlet_lfunction d (\n. c n * a) s =
             dirichlet_lfunction d c s * a`,
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[DIRICHLET_LFUNCTION_LMUL]);;

let DIRICHLET_LFUNCTION_NEG = prove
 (`!d c s. dirichlet_lfunction d (\n. --(c n)) s =
           --(dirichlet_lfunction d c s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:num`; `--Cx(&1)`; `c:num->complex`; `s:complex`]
    DIRICHLET_LFUNCTION_LMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let DIRICHLET_LFUNCTION_ADD = prove
 (`!d c c' s. dirichlet_lfunction d (\n. c n + c' n) s =
              dirichlet_lfunction d c s + dirichlet_lfunction d c' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dirichlet_lfunction] THEN
  SIMP_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD; FINITE_NUMSEG; ETA_AX] THEN
  COND_CASES_TAC THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let DIRICHLET_LFUNCTION_SUB = prove
 (`!d c c' s. dirichlet_lfunction d (\n. c n - c' n) s =
              dirichlet_lfunction d c s - dirichlet_lfunction d c' s`,
  REWRITE_TAC[complex_sub; DIRICHLET_LFUNCTION_ADD;
              DIRICHLET_LFUNCTION_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the continuation, the period, and Euler factors.            *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_LFUNCTION_UNIQUE = prove
 (`!d c f.
        ~(d = 0) /\ (!n. c(n + d) = c n) /\
        f holomorphic_on ((:complex) DELETE Cx(&1)) /\
        (!s. &1 < Re s ==> ((\n. c n / Cx(&n) cpow s) sums f s) (from 1))
        ==> !s. ~(s = Cx(&1)) ==> f s = dirichlet_lfunction d c s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  SUBGOAL_THEN
   `!s. s IN (:complex) DELETE Cx(&1)
        ==> f s - dirichlet_lfunction d c s = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_DELETE; IN_UNIV; COMPLEX_SUB_0]] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`{s | Re s > &1}`; `Cx(&2)`] THEN
  SIMP_TAC[OPEN_DELETE; OPEN_UNIV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONNECTED_OPEN_DELETE THEN
    REWRITE_TAC[DIMINDEX_2; LE_REFL; OPEN_UNIV; CONNECTED_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
    ASM_REWRITE_TAC[IN_DELETE];
    REWRITE_TAC[SUBSET; IN_DELETE; IN_UNIV; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_DELETE; IN_UNIV; CX_INJ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
    SIMP_TAC[INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM; real_gt; COMPLEX_SUB_0] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\n. c n / Cx(&n) cpow s`; `from 1`] THEN
    ASM_SIMP_TAC[DIRICHLET_LFUNCTION_SUMS]]);;

let VSUM_PERIODIC_MULT = prove
 (`!c:num->real^N d m.
        (!n. c(n + d) = c n) ==> vsum(1..m * d) c = &m % vsum(1..d) c`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; VSUM_CLAUSES_NUMSEG; ARITH;
                    VECTOR_MUL_LZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
   `~(m = 0) ==> m = (m - 1) + 1`)) THEN
  REWRITE_TAC[VSUM_RESIDUE_CLASSES] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERIODIC_OFFSET_MULT th]) THEN
  REWRITE_TAC[VSUM_CONST_NUMSEG; SUB_0; VSUM_LMUL]);;

let DIRICHLET_LFUNCTION_PERIOD = prove
 (`!d e c s.
        ~(d = 0) /\ ~(e = 0) /\
        (!n. c(n + d) = c n) /\ (!n. c(n + e) = c n)
        ==> dirichlet_lfunction d c s = dirichlet_lfunction e c s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. ~(z = Cx(&1))
        ==> dirichlet_lfunction d c z = dirichlet_lfunction e c z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:num`; `c:num->complex`; `dirichlet_lfunction d c`]
      DIRICHLET_LFUNCTION_UNIQUE) THEN
    ASM_SIMP_TAC[DIRICHLET_LFUNCTION_SUMS] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
    ASM_REWRITE_TAC[IN_DELETE];
    ALL_TAC] THEN
  ASM_CASES_TAC `s = Cx(&1)` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `vsum(1..d) c / Cx(&d) = vsum(1..e) c / Cx(&e)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:num->complex`; `e:num`; `d:num`]
      VSUM_PERIODIC_MULT) THEN
    MP_TAC(ISPECL [`c:num->complex`; `d:num`; `e:num`]
      VSUM_PERIODIC_MULT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBST1_TAC(SPECL [`e:num`; `d:num`] MULT_SYM) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_CMUL] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0)) /\ ~(Cx(&e) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at(Cx(&1))` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\s. dirichlet_lfunction e c s -
        vsum(1..e) c / Cx(&e) * inv(s - Cx(&1))` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_AT; DIRICHLET_LFUNCTION_FINITE_PART] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\s. dirichlet_lfunction d c s -
        vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC DIRICHLET_LFUNCTION_FINITE_PART THEN ASM_REWRITE_TAC[]]);;

let DIRICHLET_LFUNCTION_ONE = prove
 (`!d. ~(d = 0) ==> dirichlet_lfunction d (\n. Cx(&1)) = riemann_zeta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `s:complex` THEN
  REWRITE_TAC[GSYM DIRICHLET_LFUNCTION_TRIVIAL] THEN
  MATCH_MP_TAC DIRICHLET_LFUNCTION_PERIOD THEN ASM_REWRITE_TAC[ARITH_EQ]);;

let VSUM_MULTIPLES = prove
 (`!f:num->real^N p d.
        ~(p = 0)
        ==> vsum(1..p * d) (\n. if p divides n then f n else vec 0) =
            vsum(1..d) (\r. f(p * r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{n | n IN 1..p * d /\ p divides n} = IMAGE (\r. p * r) (1..d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; divides] THEN
    X_GEN_TAC `n:num` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `r:num` SUBST_ALL_TAC)) THEN
      EXISTS_TAC `r:num` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_CASES_TAC `r = 0` THENL
         [UNDISCH_TAC `1 <= p * r` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          ARITH_TAC;
          ASM_ARITH_TAC];
        UNDISCH_TAC `(p:num) * r <= p * d` THEN
        ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
      DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN CONJ_TAC THENL
       [ALL_TAC; MESON_TAC[]] THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      ASM_ARITH_TAC];
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] VSUM_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL]]);;

let DIRICHLET_LFUNCTION_DELETE_MULTIPLES = prove
 (`!d p c s.
        ~(d = 0) /\ ~(p = 0) /\
        (~(s = Cx(&1)) \/ vsum(1..d) (\n. c(p * n)) = Cx(&0))
        ==> dirichlet_lfunction (p * d)
              (\n. if p divides n then Cx(&0) else c n) s =
            dirichlet_lfunction (p * d) c s -
            dirichlet_lfunction d (\n. c(p * n)) s / Cx(&p) cpow s`,
  let lemma = prove
   (`!d p c s.
        ~(d = 0) /\ ~(p = 0)
        ==> vsum(1..p * d)
              (\r. (if p divides r then Cx(&0) else c r) *
                   hurwitz_zeta (Cx(&r / &(p * d))) s) /
            Cx(&(p * d)) cpow s =
            vsum(1..p * d)
              (\r. c r * hurwitz_zeta (Cx(&r / &(p * d))) s) /
            Cx(&(p * d)) cpow s -
            vsum(1..d) (\r. c(p * r) * hurwitz_zeta (Cx(&r / &d)) s) /
            Cx(&d) cpow s / Cx(&p) cpow s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `Cx(&(p * d)) cpow s = Cx(&p) cpow s * Cx(&d) cpow s`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
      MATCH_MP_TAC CPOW_MUL_REAL THEN
      REWRITE_TAC[REAL_CX; RE_CX; REAL_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. (c:num->complex) n * hurwitz_zeta (Cx(&n / &(p * d))) s`;
      `p:num`; `d:num`] VSUM_MULTIPLES) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    SUBGOAL_THEN `!r. &(p * r) / &(p * d) = &r / &d`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&d = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(prove
     (`!a b c p d. a = b - c ==> a / (p * d) = b / (p * d) - c / d / p`,
      REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING)) THEN
    REWRITE_TAC[GSYM VSUM_SUB_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[dirichlet_lfunction] THEN ASM_SIMP_TAC[lemma] THEN
  SUBGOAL_THEN
   `vsum(1..p * d) (\n. if p divides n then Cx(&0) else c n) =
    vsum(1..p * d) c - vsum(1..d) (\n. c(p * n))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:num->complex`; `p:num`; `d:num`] VSUM_MULTIPLES) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM VSUM_SUB_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `s = Cx(&1)` THEN ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
  CONV_TAC COMPLEX_RING);;

let DIRICHLET_LFUNCTION_EULER_FACTOR = prove
 (`!d p c s.
        ~(d = 0) /\ ~(p = 0) /\ (!n. c(n + d) = c n) /\
        (!n. c(p * n) = c p * c n) /\ ~(s = Cx(&1))
        ==> dirichlet_lfunction (p * d)
              (\n. if p divides n then Cx(&0) else c n) s =
            (Cx(&1) - c p / Cx(&p) cpow s) * dirichlet_lfunction d c s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DIRICHLET_LFUNCTION_DELETE_MULTIPLES;
               DIRICHLET_LFUNCTION_LMUL] THEN
  SUBGOAL_THEN
   `dirichlet_lfunction (p * d) c s = dirichlet_lfunction d c s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIRICHLET_LFUNCTION_PERIOD THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    ASM_MESON_TAC[PERIODIC_OFFSET_MULT];
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The zeta function at the integers k >= 2: it is the sum of the inverse    *)
(* k-th powers, a real number that is at least 1.                            *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_ZETA_NUM_SUMS = prove
 (`!k. 2 <= k
       ==> ((\n. inv(Cx(&n) pow k)) sums riemann_zeta(Cx(&k))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&k)` RIEMANN_ZETA_SUMS) THEN
  REWRITE_TAC[RE_CX; REAL_OF_NUM_LT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CPOW_N; CX_INJ; REAL_OF_NUM_EQ; LE_1] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LID]);;

let REAL_SUMS_RIEMANN_ZETA_NUM = prove
 (`!k. 2 <= k
       ==> ((\n. inv(&n pow k)) real_sums Re(riemann_zeta(Cx(&k))))
           (from 1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RIEMANN_ZETA_NUM_SUMS) THEN
  MP_TAC(SPEC `Cx(&k)` REAL_RIEMANN_ZETA) THEN
  REWRITE_TAC[REAL_CX] THEN GEN_REWRITE_TAC LAND_CONV [REAL] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_INV; CX_POW]);;

let RIEMANN_ZETA_NUM_GE_1 = prove
 (`!k. 2 <= k ==> &1 <= Re(riemann_zeta(Cx(&k)))`,
  GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_SUMS_RIEMANN_ZETA_NUM) THEN
  MP_TAC(ISPECL [`\n. inv(&n pow k)`; `from 1`; `{1}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_REFL; SUM_SING;
              REAL_POW_ONE; REAL_INV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
  ASM_MESON_TAC[REAL_SUMS_SUMMABLE]);;

let RIEMANN_ZETA_NUM_NONZERO = prove
 (`!k. 2 <= k ==> ~(riemann_zeta(Cx(&k)) = Cx(&0))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RIEMANN_ZETA_NUM_GE_1) THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The functions for 0 < Re s as limits of the partial sums minus the        *)
(* integral term (the approximants of order 0).                              *)
(* ------------------------------------------------------------------------- *)

let HURWITZ_ZETA_LIM = prove
 (`!a s. &0 < Re a /\ &0 < Re s /\ ~(s = Cx(&1))
         ==> ((\n. vsum(0..n) (\i. (a + Cx(&i)) cpow (--s)) -
                   (a + Cx(&n)) cpow (Cx(&1) - s) / (Cx(&1) - s))
              --> hurwitz_zeta a s) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `a:complex`; `s:complex`] HURWITZ_ZETA_EM) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:complex`; `--s`] LIM_CPOW_OFFSET) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RE_NEG] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `((\n. hurwitz_zeta_em 0 a s n +
          (a + Cx(&n)) cpow (--s) / Cx(&2) + inv(s - Cx(&1)))
     --> (hurwitz_zeta a s - inv(s - Cx(&1))) +
         Cx(&0) / Cx(&2) + inv(s - Cx(&1))) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_REWRITE_TAC[hurwitz_zeta_em; VSUM_CLAUSES_NUMSEG; ARITH;
                    COMPLEX_VEC_0] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    CONV_TAC COMPLEX_RING]);;

let RIEMANN_ZETA_LIM = prove
 (`!s. &0 < Re s /\ ~(s = Cx(&1))
       ==> ((\n. vsum(1..n) (\m. Cx(&1) / Cx(&m) cpow s) -
                 Cx(&n) cpow (Cx(&1) - s) / (Cx(&1) - s))
            --> riemann_zeta s) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `1` THEN
  MP_TAC(SPECL [`Cx(&1)`; `s:complex`] HURWITZ_ZETA_LIM) THEN
  ASM_REWRITE_TAC[RE_CX; REAL_LT_01; riemann_zeta] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV)
   [ARITH_RULE `1 = 0 + 1`] THEN
  REWRITE_TAC[VSUM_OFFSET; GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
  REWRITE_TAC[CPOW_NEG; complex_div; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[COMPLEX_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet series: absolute convergence, products and Euler products.      *)
(*                                                                           *)
(* A Dirichlet series with coefficients a(n) is the series of the terms      *)
(* a n / Cx(&n) cpow s over (from 1), and its absolute convergence at s is   *)
(* written real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s)).           *)
(*                                                                           *)
(*   REAL_SUMMABLE_DIRICHLET_SERIES_BOUND: if |a(n)| <= C n^j then the       *)
(*     series converges absolutely for Re s > j + 1.                         *)
(*   DIRICHLET_SERIES_MUL: the product of two absolutely convergent          *)
(*     Dirichlet series is the Dirichlet series of the convolution, the sum  *)
(*     over the divisors d of n of a(d) b(n / d), which again converges      *)
(*     absolutely.                                                           *)
(*   DIRICHLET_SERIES_DIVISOR_SUM: for Re s > j + 1 the series with the      *)
(*     coefficients divisor_sum j n, the sums of the j-th powers of the      *)
(*     divisors, sums to riemann_zeta s * riemann_zeta(s - j).               *)
(*   DIRICHLET_SERIES_MOBIUS: for Re s > 1 the series with the coefficients  *)
(*     mobius n converges absolutely and sums to 1 / riemann_zeta s; hence   *)
(*     RIEMANN_ZETA_NONZERO_RE_GT_1: riemann_zeta has no zero with Re s > 1. *)
(*   EULER_PRODUCT_FINITE: for a multiplicative function u with u(1) = 1     *)
(*     and absolutely convergent sum, and a finite set P of primes, the      *)
(*     unordered sum of u over the positive numbers all of whose prime       *)
(*     factors are in P is the product over p in P of the sums of the        *)
(*     u(p^r), r >= 0 (SUMMABLE_PRIME_POWERS: these sums exist).             *)
(*   EULER_PRODUCT_MULTIPLICATIVE: hence the products over the primes        *)
(*     p <= n of these local factors tend to the sum of u over n >= 1.       *)
(*   SERIES_HECKE_RECURRENCE: a local factor of degree two: if b(0) = 1,     *)
(*     b(1) = c and b(r + 1) = c b(r) - d b(r - 1) for r >= 1, and the       *)
(*     series of the b(r) x^r has the sum g, then (1 - c x + d x^2) g = 1.   *)
(*   REAL_SUMMABLE_DIRICHLET_SERIES_MONO, SUMMABLE_DIRICHLET_SERIES_ABSCONV, *)
(*   DIRICHLET_SERIES_ABSCONV_IMP_BOUND: a Dirichlet series that converges   *)
(*     absolutely at s converges absolutely at every w with Re s <= Re w,    *)
(*     and its terms satisfy |a(m)| <= B m^(Re s).                           *)
(*   DIRICHLET_SERIES_DILATION: if a(m) is replaced by a(m / d) for the      *)
(*     multiples m of d and by 0 for the other m, the sum of the series is   *)
(*     divided by d^s.                                                       *)
(*   SUMS_HECKE_RECURRENCE_PRIME_POWERS: Euler factors for sequences with a  *)
(*     recursion of Hecke type. If c 1 = 1, c satisfies the recursion        *)
(*     c(p^(r+2)) = c p c(p^(r+1)) - w p c(p^r) at the prime p, and the      *)
(*     Dirichlet series of c converges absolutely at s, then the series of   *)
(*     the c(p^r) / p^(r s) has the sum                                      *)
(*     1 / (1 - c p / p^s + w p / p^(2 s)), and the denominator is not 0     *)
(*     (SERIES_HECKE_RECURRENCE_PRIME_POWERS: any sum of this series is      *)
(*     inverse to the denominator).                                          *)
(*   EULER_PRODUCT_HECKE_RECURRENCE: if moreover c is multiplicative and     *)
(*     satisfies the recursion at all primes, the products of these local    *)
(*     factors over the primes p <= n tend to the sum of the Dirichlet       *)
(*     series; EULER_PRODUCT_HECKE_RECURRENCE_COPRIME is the product over    *)
(*     the primes not dividing q, for the series over the n coprime to q,    *)
(*     if c is multiplicative and has the recursion away from q.             *)
(*                                                                           *)
(* The Euler product is proved with unordered sums                           *)
(* (Multivariate/family_sums.ml) by induction on the finite set of primes:   *)
(* the numbers with prime factors in P and a further prime p are uniquely    *)
(* p^r m with m a number with prime factors in P.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A Dirichlet series whose coefficients are O(n^j) converges absolutely for *)
(* Re s > j + 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let REAL_SUMMABLE_DIRICHLET_SERIES_BOUND = prove
 (`!(a:num->complex) C j s.
        (!n. 1 <= n ==> norm(a n) <= C * &n rpow j) /\ j + &1 < Re s
        ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. abs C * inv(&n rpow (Re s - j))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_ZETA THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[GE; IN_FROM] THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NORM; COMPLEX_NORM_DIV] THEN
  ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX; REAL_ABS_NUM;
               RPOW_SUB; REAL_INV_DIV] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `c * x <= d * x ==> y <= c * x ==> y <= d * x`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The product of two absolutely convergent Dirichlet series is the series   *)
(* of the Dirichlet convolution of the coefficients (the unordered sum over  *)
(* the pairs (d,e) is grouped by the product d e); the series of the divisor *)
(* power sums is zeta(s) zeta(s - j).                                        *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_SERIES_MUL = prove
 (`!(a:num->complex) b s.
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s)) /\
        real_summable (from 1) (\n. norm(b n / Cx(&n) cpow s))
        ==> real_summable (from 1)
              (\n. norm(vsum {d | d divides n} (\d. a d * b(n DIV d)) /
                        Cx(&n) cpow s)) /\
            ((\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) /
                  Cx(&n) cpow s) sums
             infsum (from 1) (\n. a n / Cx(&n) cpow s) *
             infsum (from 1) (\n. b n / Cx(&n) cpow s)) (from 1)`,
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
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN
  REWRITE_TAC[GSYM FAMILY_SUMMABLE_SERIES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`from 1`; `from 1`;
    `\n. (a:num->complex) n / Cx(&n) cpow s`;
    `\n. (b:num->complex) n / Cx(&n) cpow s`;
    `infsum (from 1) (\n. (a:num->complex) n / Cx(&n) cpow s)`;
    `infsum (from 1) (\n. (b:num->complex) n / Cx(&n) cpow s)`]
   FAMILY_SUMS_COMPLEX_MUL) THEN
  ASM_SIMP_TAC[GSYM FAMILY_SUM_INFSUM; FAMILY_SUMS_FAMILY_SUM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\x:num#num. ((a:num->complex)(FST x) / Cx(&(FST x)) cpow s) *
                ((b:num->complex)(SND x) / Cx(&(SND x)) cpow s)` o
   MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] FAMILY_SUMS_EQ)) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
    `\x:num#num. ((a:num->complex)(FST x) / Cx(&(FST x)) cpow s) *
                 ((b:num->complex)(SND x) / Cx(&(SND x)) cpow s)`]
   FAMILY_SUMS_PARTITION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[FAMILY_SUMS_SUMMABLE]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\n. vsum {d | d divides n} (\d. (a:num->complex) d * b(n DIV d)) /
        Cx(&n) cpow s` o
   MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] FAMILY_SUMS_EQ)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MP_TAC(SPEC `n:num` lemma) THEN
    ASM_SIMP_TAC[LE_1; FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[complex_div] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; o_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `e:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIV_MULT; LE_1] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_POS] THEN
    REWRITE_TAC[COMPLEX_INV_MUL; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMS_SUMMABLE];
    ASM_SIMP_TAC[FAMILY_SUMS_SERIES]]);;

let DIRICHLET_SERIES_DIVISOR_SUM = prove
 (`!j s. &j + &1 < Re s
         ==> real_summable (from 1)
               (\n. norm(Cx(&(divisor_sum j n)) / Cx(&n) cpow s)) /\
             ((\n. Cx(&(divisor_sum j n)) / Cx(&n) cpow s) sums
              riemann_zeta s * riemann_zeta(s - Cx(&j))) (from 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(&n) pow j`; `\n:num. Cx(&1)`; `s:complex`]
    DIRICHLET_SERIES_MUL) THEN
  REWRITE_TAC[COMPLEX_MUL_RID] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THENL
     [MAP_EVERY EXISTS_TAC [`&1`; `&j:real`];
      MAP_EVERY EXISTS_TAC [`&1`; `&0`]] THEN
    REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM; RPOW_POW;
                REAL_MUL_LID; REAL_LE_REFL; real_pow] THEN
    MP_TAC(SPEC `j:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infsum (from 1) (\n. Cx(&n) pow j / Cx(&n) cpow s) =
    riemann_zeta(s - Cx(&j)) /\
    infsum (from 1) (\n. Cx(&1) / Cx(&n) cpow s) = riemann_zeta s`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THENL
     [MP_TAC(SPEC `s - Cx(&j)` RIEMANN_ZETA_SUMS) THEN
      REWRITE_TAC[RE_SUB; RE_CX] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CPOW_SUB; CPOW_N; CX_INJ; REAL_OF_NUM_EQ; LE_1] THEN
      REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV;
                  COMPLEX_MUL_LID] THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      MATCH_MP_TAC RIEMANN_ZETA_SUMS THEN
      MP_TAC(SPEC `j:num` REAL_POS) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN from 1
        ==> vsum {d | d divides n} (\d. Cx(&d) pow j) / Cx(&n) cpow s =
            Cx(&(divisor_sum j n)) / Cx(&n) cpow s`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FROM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_OF_NUM_DIVISOR_SUM; LE_1; GSYM VSUM_CX; CX_POW];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RATOR_CONV o RAND_CONV)
   [COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMMABLE_EQ) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The series of the Moebius function is 1 / zeta(s) for Re s > 1 (its       *)
(* product with the series of zeta is the series of the sums of mobius over  *)
(* the divisors of n, which are 0 except for n = 1); so zeta has no zero     *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_SERIES_MOBIUS,RIEMANN_ZETA_NONZERO_RE_GT_1 =
 (CONJ_PAIR o prove)
 (`(!s. &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(Cx(mobius n) / Cx(&n) cpow s)) /\
            ((\n. Cx(mobius n) / Cx(&n) cpow s) sums inv(riemann_zeta s))
            (from 1)) /\
   (!s. &1 < Re s ==> ~(riemann_zeta s = Cx(&0)))`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_summable (from 1) (\n. norm(Cx(mobius n) / Cx(&n) cpow s)) /\
    real_summable (from 1) (\n. norm(Cx(&1) / Cx(&n) cpow s))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    ASM_REWRITE_TAC[RPOW_POW; real_pow; REAL_MUL_LID; REAL_ADD_LID;
                    COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_ABS_MOBIUS;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infsum (from 1) (\n. Cx(mobius n) / Cx(&n) cpow s) * riemann_zeta s =
    Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. Cx(mobius n)`; `\n:num. Cx(&1)`; `s:complex`]
      DIRICHLET_SERIES_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `infsum (from 1) (\n. Cx(&1) / Cx(&n) cpow s) = riemann_zeta s`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[RIEMANN_ZETA_SUMS];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THEN
    MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{1}` THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_REFL; IN_SING;
                VSUM_SING; VSUM_CX; COMPLEX_VEC_0] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
       [ASM_REWRITE_TAC[CPOW_0; complex_div; COMPLEX_INV_0;
                        COMPLEX_MUL_RZERO];
        ASM_SIMP_TAC[REWRITE_RULE[ETA_AX] DIVISORSUM_MOBIUS; LE_1;
                     complex_div; COMPLEX_MUL_LZERO]];
      SIMP_TAC[REWRITE_RULE[ETA_AX] DIVISORSUM_MOBIUS; LE_REFL; CPOW_1;
               COMPLEX_DIV_1]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `inv(riemann_zeta s) =
      infsum (from 1) (\n. Cx(mobius n) / Cx(&n) cpow s)`
    SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    REWRITE_TAC[SUMS_INFSUM] THEN
    UNDISCH_TAC
     `real_summable (from 1) (\n. norm(Cx(mobius n) / Cx(&n) cpow s))` THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF; SERIES_LIFT_ABSCONV_IMP_CONV];
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Euler products. For a multiplicative function u with absolutely           *)
(* convergent sum, the product over a finite set P of primes of the sums of  *)
(* u(p^r) over r is the unordered sum of u over the numbers all of whose     *)
(* prime factors are in P (in the proof these numbers are grouped by the     *)
(* exponent of one prime), and the products over the primes p <= n tend to   *)
(* the sum of u.                                                             *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_PRIME_POWERS = prove
 (`!u:num->real^N p.
        real_summable (from 1) (\n. norm(u n)) /\ prime p
        ==> summable (from 0) (\r. u(p EXP r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN
  REWRITE_TAC[GSYM FAMILY_SUMMABLE_SERIES] THEN STRIP_TAC THEN
  MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
  REWRITE_TAC[GSYM FAMILY_SUMMABLE_SERIES] THEN
  MP_TAC(ISPECL [`\r. p EXP r`; `from 0`; `u:num->real^N`]
    FAMILY_SUMMABLE_REINDEX) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[EQ_EXP] THEN ASM_MESON_TAC[PRIME_0; PRIME_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_FROM] THEN
  ASM_SIMP_TAC[LE_1; EXP_EQ_0; PRIME_IMP_NZ]);;

let EULER_PRODUCT_FINITE = prove
 (`!u:num->complex P.
        (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
        real_summable (from 1) (\n. norm(u n)) /\
        FINITE P /\ (!p. p IN P ==> prime p)
        ==> (u family_sums
             cproduct P (\p. infsum (from 0) (\r. u(p EXP r))))
            {n | ~(n = 0) /\ !p. prime p /\ p divides n ==> p IN P}`,
  let lemma = prove
   (`!P q r. prime q /\ ~(q IN P)
             ==> {n | (~(n = 0) /\
                       !p. prime p /\ p divides n ==> p IN q INSERT P) /\
                      index q n = r} =
                 IMAGE (\m. q EXP r * m)
                       {m | ~(m = 0) /\
                            !p. prime p /\ p divides m ==> p IN P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_INSERT] THEN
    X_GEN_TAC `n:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `q:num`] INDEX_DECOMPOSITION_PRIME) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(n = 0)` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (is_forall o concl)) THEN
        ASM_SIMP_TAC[DIVIDES_LMUL] THEN
        DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
        ASM_MESON_TAC[PRIME_COPRIME_EQ]];
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~(q divides m:num)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        MP_TAC(SPECL [`p:num`; `q EXP r`; `m:num`] PRIME_DIVPROD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        DISJ1_TAC THEN ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
        MATCH_MP_TAC INDEX_UNIQUE THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[]]]) in
  GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ c ==> d ==> e ==> f`;
              RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (from 1) (u:num->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `{n | ~(n = 0) /\ !p. ~(prime p /\ p divides n)} = {1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `n:num` THEN EQ_TAC THENL
       [MESON_TAC[PRIME_FACTOR];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_EQ; DIVIDES_ONE] THEN
        MESON_TAC[PRIME_1]];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[FAMILY_SUMS_SING]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `P:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  ABBREV_TAC
   `B = {n | ~(n = 0) /\ !p. prime p /\ p divides n ==> p IN P}` THEN
  ABBREV_TAC
   `B' = {n | ~(n = 0) /\
              !p. prime p /\ p divides n ==> p IN q INSERT P}` THEN
  ABBREV_TAC
   `G = cproduct P (\p. infsum (from 0) (\r. (u:num->complex)(p EXP r)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `family_summable B' (u:num->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "B'" THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; IN_FROM; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. family_sum {n | n IN B' /\ index q n = r} u =
        (u:num->complex)(q EXP r) * G`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:num` THEN
    MP_TAC(SPECL [`P:num->bool`; `q:num`; `r:num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "B'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EQ_MULT_LCANCEL; EXP_EQ_0; PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `family_sum B (\m. (u:num->complex)(q EXP r) * u m)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUM_EQ THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COPRIME_LEXP] THEN
      DISJ1_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`index q`; `B':num->bool`; `(:num)`; `u:num->complex`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  REWRITE_TAC[GSYM FROM_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\r. (u:num->complex)(q EXP r)) sums
     infsum (from 0) (\r. u(q EXP r))) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUMS_INFSUM] THEN MATCH_MP_TAC SUMMABLE_PRIME_POWERS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `G:complex` o MATCH_MP SERIES_COMPLEX_RMUL) THEN
  UNDISCH_TAC
   `((\r. (u:num->complex)(q EXP r) * G) sums family_sum B' u) (from 0)` THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_UNIQUE) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let EULER_PRODUCT_MULTIPLICATIVE = prove
 (`!u:num->complex.
        (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
        real_summable (from 1) (\n. norm(u n))
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                           (\p. infsum (from 0) (\r. u(p EXP r))))
             --> infsum (from 1) u) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (from 1) (u:num->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_INFSUM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
  ABBREV_TAC `l = family_sum (from 1) (u:num->complex)` THEN
  REWRITE_TAC[family_sums] THEN DISCH_TAC THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x <= e / &2 ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:A`] FAMILY_SUMS_DIST_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`{m | ~(m = 0) /\
          !p. prime p /\ p divides m ==> p IN {p | prime p /\ p <= n}}`;
    `u:num->complex`; `t:num->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EULER_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `1 <= m /\ m <= N` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; IN_FROM]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    X_GEN_TAC `v:num->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      SUBSET_TRANS)) THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; IN_FROM; LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* The generating function of a sequence with b(0) = 1, b(1) = c and         *)
(* b(r + 1) = c b(r) - d b(r - 1): its sum is 1 / (1 - c x + d x^2).         *)
(* ------------------------------------------------------------------------- *)

let SERIES_HECKE_RECURRENCE = prove
 (`!b c d x g.
        b 0 = Cx(&1) /\ b 1 = c /\
        (!r. 1 <= r ==> b(r + 1) = c * b r - d * b(r - 1)) /\
        ((\r. b r * x pow r) sums g) (from 0)
        ==> (Cx(&1) - c * x + d * x pow 2) * g = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S")))) THEN
  SUBGOAL_THEN
   `!n. (Cx(&1) - c * x + d * x pow 2) * vsum(0..n) (\r. b r * x pow r) =
        Cx(&1) - b(n + 1) * x pow (n + 1) + d * b n * x pow (n + 2)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [ASM_REWRITE_TAC[ARITH] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n` o check (is_forall o concl)) THEN
    REWRITE_TAC[ARITH_RULE `1 <= SUC n`; ADD1; ARITH_RULE `(n + 1) - 1 = n`;
                ARITH_RULE `(n + 1) + 1 = n + 2`;
                ARITH_RULE `(n + 1) + 2 = n + 3`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `n + 2 = (n + 1) + 1 /\ n + 3 = (n + 1) + 2`;
                COMPLEX_POW_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. (Cx(&1) - c * x + d * x pow 2) * vsum(0..n) (\r. b r * x pow r)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
    USE_THEN "S" (MP_TAC o REWRITE_RULE[sums; FROM_INTER_NUMSEG]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((\n. (b:num->complex) n * x pow n) --> Cx(&0)) sequentially`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC SERIES_TERMS_TOZERO THEN
    MAP_EVERY EXISTS_TAC [`g:complex`; `0`] THEN USE_THEN "S" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. Cx(&1) - b(n + 1) * x pow (n + 1) + d * b n * x pow (n + 2)) -->
     Cx(&1) - Cx(&0) + Cx(&0)) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(ISPECL [`\n. (b:num->complex) n * x pow n`; `Cx(&0)`; `1`]
        SEQ_OFFSET) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\n. d * (b:num->complex) n * x pow (n + 2)) =
        (\n. (d * x pow 2) * (b n * x pow n))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Absolute convergence: if the Dirichlet series of a converges absolutely   *)
(* at s, it does so at every w with Re s <= Re w, and the terms a(m) are     *)
(* O(m^(Re s)).                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_SUMMABLE_DIRICHLET_SERIES_MONO = prove
 (`!a:num->complex s w.
        real_summable (from 1) (\m. norm(a m / Cx(&m) cpow s)) /\
        Re s <= Re w
        ==> real_summable (from 1) (\m. norm(a m / Cx(&m) cpow w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\m. norm((a:num->complex) m / Cx(&m) cpow s)` THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN
  REWRITE_TAC[GE; IN_FROM] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &m /\ &1 <= &m` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; LE_1]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NORM; COMPLEX_NORM_DIV] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS]);;

let SUMMABLE_DIRICHLET_SERIES_ABSCONV = prove
 (`!a:num->complex s w.
        real_summable (from 1) (\m. norm(a m / Cx(&m) cpow s)) /\
        Re s <= Re w
        ==> summable (from 1) (\m. a m / Cx(&m) cpow w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SUMMABLE_DIRICHLET_SERIES_MONO) THEN
  REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN
  REWRITE_TAC[SERIES_LIFT_ABSCONV_IMP_CONV]);;

let DIRICHLET_SERIES_ABSCONV_IMP_BOUND = prove
 (`!a:num->complex c.
        real_summable (from 1) (\m. norm(a m / Cx(&m) cpow Cx c))
        ==> ?B. !m. 1 <= m ==> norm(a m) <= B * &m rpow c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SUMMABLE_IMP_BOUNDED) THEN
  REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_FROM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NORM; COMPLEX_NORM_DIV] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; rpow; REAL_LE_LDIV_EQ;
               REAL_EXP_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* If a(m) is replaced by a(m / d) for the multiples m of d and by 0 for the *)
(* other m, the sum of the Dirichlet series is divided by d^s.               *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_SERIES_DILATION = prove
 (`!a:num->complex l d s.
        ~(d = 0) /\ ((\m. a m / Cx(&m) cpow s) sums l) (from 1)
        ==> ((\m. (if d divides m then a(m DIV d) else Cx(&0)) /
                  Cx(&m) cpow s) sums
             l / Cx(&d) cpow s) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l / Cx(&d) cpow s = inv(Cx(&d) cpow s) * l` SUBST1_TAC THENL
   [REWRITE_TAC[complex_div] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM SERIES_RESTRICT] THEN REWRITE_TAC[GSYM FROM_0] THEN
  MP_TAC(ISPECL
   [`\j. if j IN from 1
         then inv(Cx(&d) cpow s) * (a:num->complex) j / Cx(&j) cpow s
         else vec 0`;
    `inv(Cx(&d) cpow s) * l:complex`; `d:num`] SERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FROM_0; SERIES_RESTRICT] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_FROM] THEN
  ASM_CASES_TAC `(d:num) divides m` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_VEC_0; COND_ID]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= q /\ 1 <= d * q` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_POS] THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Euler products for sequences with a recursion of Hecke type (as in        *)
(* SERIES_HECKE_RECURRENCE). For a sequence c with c 1 = 1 and the recursion *)
(* c(p^(r+2)) = c p c(p^(r+1)) - w p c(p^r), the series of the               *)
(* c(p^r) / p^(r s) has the sum 1 / (1 - c p / p^s + w p / p^(2 s)), if it   *)
(* converges; so the Dirichlet series of a multiplicative sequence with the  *)
(* recursion at all primes is the limit of the products of these factors     *)
(* over the primes p <= n, where it converges absolutely. For a sequence     *)
(* that is multiplicative and has the recursion away from q the same holds   *)
(* for the series over the numbers coprime to q and the primes not dividing  *)
(* q.                                                                        *)
(* ------------------------------------------------------------------------- *)

let SERIES_HECKE_RECURRENCE_PRIME_POWERS = prove
 (`!w c s p g.
        c 1 = Cx(&1) /\
        (!r. c(p EXP (r + 2)) = c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
        ((\r. c(p EXP r) / Cx(&(p EXP r)) cpow s) sums g) (from 0)
        ==> (Cx(&1) - c p / Cx(&p) cpow s +
             w p / Cx(&p) cpow (Cx(&2) * s)) * g = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CPOW_NUM_EXP; complex_div; GSYM COMPLEX_POW_INV;
              COMPLEX_MUL_2; CPOW_ADD; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_2] THEN STRIP_TAC THEN
  MATCH_MP_TAC SERIES_HECKE_RECURRENCE THEN
  EXISTS_TAC `\r. (c:num->complex)(p EXP r)` THEN
  ASM_REWRITE_TAC[EXP; EXP_1] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r - 1`) THEN
  ASM_SIMP_TAC[ARITH_RULE
   `1 <= r ==> (r - 1) + 2 = r + 1 /\ (r - 1) + 1 = r`]);;

let SUMS_HECKE_RECURRENCE_PRIME_POWERS = prove
 (`!w c s p.
        prime p /\ c 1 = Cx(&1) /\
        (!r. c(p EXP (r + 2)) = c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
        real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
        ==> ((\r. c(p EXP r) / Cx(&(p EXP r)) cpow s) sums
             inv(Cx(&1) - c p / Cx(&p) cpow s +
                 w p / Cx(&p) cpow (Cx(&2) * s))) (from 0) /\
            ~(Cx(&1) - c p / Cx(&p) cpow s +
              w p / Cx(&p) cpow (Cx(&2) * s) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. (c:num->complex) n / Cx(&n) cpow s`; `p:num`]
    SUMMABLE_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SUMS_INFSUM] THEN
  SPEC_TAC(`infsum (from 0) (\r. c(p EXP r) / Cx(&(p EXP r)) cpow s)`,
           `g:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`w:num->complex`; `c:num->complex`; `s:complex`; `p:num`; `g:complex`]
   SERIES_HECKE_RECURRENCE_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (COMPLEX_FIELD
   `y * g = Cx(&1) ==> inv y = g /\ ~(y = Cx(&0))`)) THEN
  ASM_REWRITE_TAC[]);;

let EULER_PRODUCT_HECKE_RECURRENCE = prove
 (`!w c s.
        c 1 = Cx(&1) /\
        (!a b. coprime(a,b) ==> c(a * b) = c a * c b) /\
        (!p r. prime p
               ==> c(p EXP (r + 2)) =
                   c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
        real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                    (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                             w p / Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1) (\n. c n / Cx(&n) cpow s)) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\n. (c:num->complex) n / Cx(&n) cpow s`
    EULER_PRODUCT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[CPOW_1; COMPLEX_DIV_1] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_POS] THEN
    REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(SPECL [`w:num->complex`; `c:num->complex`; `s:complex`; `p:num`]
    SUMS_HECKE_RECURRENCE_PRIME_POWERS) THEN
  ASM_SIMP_TAC[]);;

let EULER_PRODUCT_HECKE_RECURRENCE_COPRIME = prove
 (`!w q c s.
        c 1 = Cx(&1) /\
        (!a b. coprime(a,b) /\ coprime(a,q) ==> c(a * b) = c a * c b) /\
        (!p r. prime p /\ coprime(p,q)
               ==> c(p EXP (r + 2)) =
                   c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
        real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
        ==> ((\n. cproduct {p | prime p /\ p <= n /\ coprime(p,q)}
                    (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                             w p / Cx(&p) cpow (Cx(&2) * s))))
             --> infsum (from 1)
                   (\n. if coprime(n,q) then c n / Cx(&n) cpow s
                        else Cx(&0))) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`\p. if coprime(p,q) then (w:num->complex) p else Cx(&0)`;
    `\n. if coprime(n,q) then (c:num->complex) n else Cx(&0)`;
    `s:complex`] EULER_PRODUCT_HECKE_RECURRENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_1] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN DISCH_TAC THEN
      REWRITE_TAC[COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime(a:num,q)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN DISCH_TAC THEN
      REWRITE_TAC[COPRIME_LEXP; ADD_EQ_0; ARITH_EQ] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO];
      MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\n. norm((c:num->complex) n / Cx(&n) cpow s)` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN
      DISCH_TAC THEN REWRITE_TAC[REAL_ABS_NORM] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                  NORM_POS_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ABS_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cproduct {p | prime p /\ p <= n /\ coprime(p,q)}
        (\p. inv(Cx(&1) -
                 (if coprime(p,q) then (c:num->complex) p else Cx(&0)) /
                 Cx(&p) cpow s +
                 (if coprime(p,q) then (w:num->complex) p else Cx(&0)) /
                 Cx(&p) cpow (Cx(&2) * s)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `p:num` THEN
      ASM_CASES_TAC `coprime(p:num,q)` THEN ASM_REWRITE_TAC[] THENL
       [CONV_TAC TAUT;
        REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                    COMPLEX_ADD_RID; COMPLEX_INV_1]];
      MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_ELIM_THM]];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]]);;
