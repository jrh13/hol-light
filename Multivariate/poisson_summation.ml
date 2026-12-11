(* ========================================================================= *)
(* Poisson summation on the line, the Fourier transform of the Gaussian,     *)
(* and the transformation formula of the Gaussian theta series with a real   *)
(* shift, in an even and an odd form.                                        *)
(*                                                                           *)
(* For t > 0 and every real a,                                               *)
(*                                                                           *)
(*   sum_{n in Z} exp(-pi t (n + a)^2)                                       *)
(*     = t^(-1/2) sum_{n in Z} exp(-pi n^2 / t) exp(2 pi i n a),             *)
(*   sum_{n in Z} (n + a) exp(-pi t (n + a)^2)                               *)
(*     = -i t^(-3/2) sum_{n in Z} n exp(-pi n^2 / t) exp(2 pi i n a).        *)
(*                                                                           *)
(* These are proved as real series over the natural numbers, pairing n >= 0  *)
(* with -n - 1 on the left and n with -n on the right:                       *)
(*                                                                           *)
(*   THETA_INVERSION_EVEN                                                    *)
(*     sum_{n >= 0} (exp(-pi t (n + a)^2) + exp(-pi t (n + 1 - a)^2))        *)
(*       = t^(-1/2) (1 + 2 sum_{n >= 1} exp(-pi n^2 / t) cos(2 pi n a))      *)
(*   THETA_INVERSION_ODD                                                     *)
(*     sum_{n >= 0} ((n + a) exp(-pi t (n + a)^2) -                          *)
(*                   (n + 1 - a) exp(-pi t (n + 1 - a)^2))                   *)
(*       = 2 t^(-3/2) sum_{n >= 1} n exp(-pi n^2 / t) sin(2 pi n a)          *)
(*   THETA_INVERSION (the case a = 0 of the even form)                       *)
(*     1 + 2 sum_{n >= 1} exp(-pi t n^2)                                     *)
(*       = t^(-1/2) (1 + 2 sum_{n >= 1} exp(-pi n^2 / t))                    *)
(*                                                                           *)
(* each with the summability of the series on the right.                     *)
(*                                                                           *)
(* General results on the way:                                               *)
(*                                                                           *)
(*   PERIODIZATION_CONTINUOUS, PERIODIZATION_INTEGRAL: if f is continuous    *)
(*     and |f(x)| <= C / (1 + x^2), then g(x) = sum_{n in Z} f(x + n) is     *)
(*     continuous with period 1, and the integral of g over a period is the  *)
(*     integral of f over the line.                                          *)
(*   POISSON_SUMMATION_EXPLICIT, POISSON_SUMMATION: for such f, if the       *)
(*     numbers c(k) = integral of f(x) cos(2 pi k (x - a)) over the line     *)
(*     are summable over k >= 1, then                                        *)
(*       sum_{n >= 0} (f(a + n) + f(a - n - 1)) = c(0) + 2 sum_{k >= 1} c(k) *)
(*     that is, sum_{n in Z} f(a + n) = sum_{k in Z} f^(k) exp(2 pi i k a)   *)
(*     with the terms for k and -k taken together.                           *)
(*   GAUSSIAN_INTEGRAL_COMPLEX_SHIFT, GAUSSIAN_MOMENT_COMPLEX_SHIFT: for     *)
(*     c > 0 and every complex w, the integrals over the real line of        *)
(*     exp(-c (x + w)^2) and (x + w) exp(-c (x + w)^2) are sqrt(pi / c)      *)
(*     and 0.                                                                *)
(*   GAUSSIAN_REAL_INTEGRALS: the integrals over the line of                 *)
(*     exp(-c x^2) cos(b x) and x exp(-c x^2) sin(b x), which are            *)
(*     sqrt(pi / c) exp(-b^2 / (4 c)) and b / (2 c) times that, and of       *)
(*     exp(-c x^2) sin(b x) and x exp(-c x^2) cos(b x), which are 0.         *)
(*   GAUSSIAN_FOURIER_TRANSFORM: for t > 0 and real k, the integral over     *)
(*     the line of exp(-pi t x^2) cos(2 pi k x) is exp(-pi k^2 / t) / sqrt t *)
(*     (GAUSSIAN_FOURIER_INTEGRALS has the sine transform and the first      *)
(*     moment as well).                                                      *)
(*   The fundamental theorem of calculus over the whole line, for a function *)
(*   with limits at both ends, and the integral pi of 1 / (1 + x^2) over the *)
(*   line, which are used for these, are in Multivariate/integration.ml and  *)
(*   Multivariate/realanalysis.ml.                                           *)
(*                                                                           *)
(* Method. The Gaussian exp(-c z^2) has a primitive G on the plane. For a    *)
(* complex w, the function x |-> G(x + w) - G(x) of a real variable has the  *)
(* derivative exp(-c (x + w)^2) - exp(-c x^2), and it tends to 0 at both     *)
(* ends since it is the integral of the Gaussian over the segment from x to  *)
(* x + w. So the two integrals over the line agree (Cauchy's theorem in the  *)
(* form of the fundamental theorem of calculus on the line), and the         *)
(* integral over the real axis is GAUSSIAN_INTEGRAL of Multivariate/gamma.ml *)
(* rescaled. The real and imaginary parts at w = i y are the cosine and sine *)
(* transforms. Poisson summation: the periodization g of f converges         *)
(* uniformly on bounded sets, and its Fourier coefficients unfold to         *)
(* integrals of f over the line by dominated convergence. By Fejer's theorem *)
(* (FOURIER_FEJER_CESARO_SUMMABLE_SIMPLE of 100/fourier.ml, rescaled from    *)
(* period 2 pi to period 1) the Cesaro means of the Fourier series of g at 0 *)
(* tend to g(0), and where the series itself converges its sum is the same   *)
(* limit. This is applied to x |-> f(a + x), with f the Gaussian or its      *)
(* first moment for the theta series.                                        *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
prioritize_real();;
needs "100/fourier.ml";;

prioritize_num(); prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Cesaro means, and the function 1 / (1 + x^2).                             *)
(* ------------------------------------------------------------------------- *)

let REALLIM_CESARO = prove
 (`!a l m k. (a ---> l) sequentially
             ==> ((\n. inv(&n + k) * sum(m..n) a) ---> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TENDSTO_REAL] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `k:real`] o MATCH_MP LIM_CESARO) THEN
  SIMP_TAC[o_DEF; LIFT_CMUL; LIFT_SUM; FINITE_NUMSEG]);;

let REAL_SUMMABLE_INV_ONE_PLUS_SQUARE = prove
 (`!k. real_summable (from k) (\n. inv(&1 + &n pow 2))`,
  GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. inv(&n pow 2)` THEN
  SIMP_TAC[REAL_SUMMABLE_ZETA_INTEGER; LE_REFL] THEN
  EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GE; IN_FROM] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Functions with |f(x)| <= C / (1 + x^2), and their periodization.          *)
(* ------------------------------------------------------------------------- *)

let INV_ONE_PLUS_SQUARE_SHIFT = prove
 (`!x y. inv(&1 + (x + y) pow 2) <=
         (&2 + &2 * x pow 2) * inv(&1 + y pow 2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&0 < &1 + (x + y) pow 2 /\ &0 < &1 + y pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MP_TAC(SPEC `&2 * x + y:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `x * (x + y):real` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let QUADRATIC_DECAY_SHIFT_BOUND = prove
 (`!f C. (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> &0 <= C /\
             !r x y. abs x <= r
                     ==> abs(f(x + y)) <=
                         (&2 * C * (&1 + r pow 2)) * inv(&1 + y pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + y:real`) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[real_div; REAL_ARITH
   `(&2 * C * (&1 + r pow 2)) * i = C * (&2 + &2 * r pow 2) * i`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 + &2 * x pow 2) * inv(&1 + y pow 2)` THEN
  REWRITE_TAC[INV_ONE_PLUS_SQUARE_SHIFT] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&2 + &2 * a <= &2 + &2 * b <=> a <= b`] THEN
    REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    REWRITE_TAC[REAL_LE_POW_2]]);;

let QUADRATIC_DECAY_TERM_BOUND = prove
 (`!f C. (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> !r x n. abs x <= r
                     ==> abs(f(x + &n) + f(x - (&n + &1))) <=
                         (&4 * C * (&1 + r pow 2)) * inv(&1 + &n pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`r:real`; `x:real`; `--(&n + &1)`] th) THEN
    MP_TAC(SPECL [`r:real`; `x:real`; `&n`] th)) THEN
  ASM_REWRITE_TAC[GSYM real_sub] THEN
  SUBGOAL_THEN
   `(&2 * C * (&1 + r pow 2)) * inv(&1 + (--(&n + &1)) pow 2) <=
    (&2 * C * (&1 + r pow 2)) * inv(&1 + &n pow 2)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
      REWRITE_TAC[REAL_LE_POW_2];
      REWRITE_TAC[REAL_POW_NEG; ARITH; REAL_LE_LADD] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
      REAL_ARITH_TAC]]);;

let ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY = prove
 (`!f C. f real_measurable_on (:real) /\
         (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> f absolutely_real_integrable_on (:real)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC
    REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x. C * inv(&1 + x pow 2)` THEN
  ASM_REWRITE_TAC[GSYM real_div] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
  REWRITE_TAC[real_integrable_on] THEN
  MESON_TAC[HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE]);;

let PERIODIZATION_CONTINUOUS = prove
 (`!f C. f real_continuous_on (:real) /\
         (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> ?g. g real_continuous_on (:real) /\
                 (!x. g(x + &1) = g x) /\
                 (!x. ((\n. f(x + &n) + f(x - (&n + &1))) real_sums g x)
                      (from 0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "term" o MATCH_MP QUADRATIC_DECAY_TERM_BOUND) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "shift") o
    MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
  EXISTS_TAC `\x. real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1)))` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `c /\ (c ==> a /\ b) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. (&4 * C * (&1 + abs x pow 2)) * inv(&1 + &n pow 2)` THEN
    SIMP_TAC[REAL_SUMMABLE_LMUL; REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
    EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "sums")] THEN
  CONJ_TAC THENL
   [SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV;
             IN_UNIV] THEN
    X_GEN_TAC `a:real` THEN
    SUBGOAL_THEN
     `(\x. real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1))))
      real_continuous_on real_interval(a - &1,a + &1)`
    MP_TAC THENL
     [ALL_TAC;
      SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT;
               REAL_OPEN_REAL_INTERVAL] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REAL_CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC `\N x. sum(0..N) (\n. f(x + &n) + f(x - (&n + &1)))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_SUB;
               REAL_CONTINUOUS_ON_ID; REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x n. (f:real->real)(x + &n) + f(x - (&n + &1))`;
      `\n. (&4 * C * (&1 + (abs a + &1) pow 2)) * inv(&1 + &n pow 2)`;
      `\x. x IN real_interval(a - &1,a + &1)`; `from 0`]
     REAL_SERIES_COMPARISON_UNIFORM) THEN
    REWRITE_TAC[FROM_INTER_NUMSEG] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM real_summable] THEN
      SIMP_TAC[REAL_SUMMABLE_LMUL; REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:real->real` (LABEL_TAC "u")) THEN
    SUBGOAL_THEN
     `!x. x IN real_interval(a - &1,a + &1)
          ==> real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1))) = l x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
      REWRITE_TAC[real_sums; FROM_INTER_NUMSEG; REALLIM_SEQUENTIALLY] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      REMOVE_THEN "u" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    REMOVE_THEN "u" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
  SUBGOAL_THEN
   `((\n. (f(x + (&n + &1)) - f(x + &n)) +
          (f(x - &n) - f(x - (&n + &1)))) real_sums &0) (from 0)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_SERIES_FROM] THEN
    SUBGOAL_THEN
     `!N. sum(0..N) (\n. (f(x + (&n + &1)) - f(x + &n)) +
                         (f(x - &n) - f(x - (&n + &1)))) =
          f(x + (&N + &1)) - f(x - (&N + &1))`
     (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; GSYM REAL_OF_NUM_SUC] THEN
      REWRITE_TAC[REAL_ADD_RID; REAL_SUB_RZERO] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\N. (&2 * &2 * C * (&1 + abs x pow 2)) *
                    inv(&1 + &(N + 1) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      USE_THEN "shift" (fun th ->
        MP_TAC(SPECL [`abs x`; `x:real`; `&N + &1`] th) THEN
        MP_TAC(SPECL [`abs x`; `x:real`; `--(&N + &1)`] th)) THEN
      REWRITE_TAC[REAL_LE_REFL; GSYM real_sub; REAL_POW_NEG; ARITH] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      MP_TAC(SPEC `0` REAL_SUMMABLE_INV_ONE_PLUS_SQUARE) THEN
      REWRITE_TAC[real_summable] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:real` (MP_TAC o SPEC `1` o
        MATCH_MP REAL_SEQ_OFFSET o MATCH_MP REAL_SERIES_TERMS_TOZERO)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "sums" (MP_TAC o SPEC `x:real`) THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_ADD) THEN
  REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[REAL_ARITH `(x + &1) + n:real = x + (n + &1)`;
              REAL_ARITH `(x + &1) - (n + &1):real = x - n`] THEN
  REAL_ARITH_TAC);;

let PERIODIZATION_INTEGRAL = prove
 (`!f g C i.
        (!x. abs(f x) <= C / (&1 + x pow 2)) /\
        (!x. ((\n. f(x + &n) + f(x - (&n + &1))) real_sums g x) (from 0)) /\
        (f has_real_integral i) (:real)
        ==> (g has_real_integral i) (real_interval[--(&1 / &2),&1 / &2])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sums") (LABEL_TAC "int"))) THEN
  FIRST_ASSUM(LABEL_TAC "term" o MATCH_MP QUADRATIC_DECAY_TERM_BOUND) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
  SUBGOAL_THEN `!a b. f real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV; real_integrable_on] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. ((\x. f(x + c)) has_real_integral
         real_integral (real_interval[c - &1 / &2,c + &1 / &2]) f)
        (real_interval[--(&1 / &2),&1 / &2])`
  (LABEL_TAC "off") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`f:real->real`;
      `real_integral (real_interval[c - &1 / &2,c + &1 / &2]) f`;
      `c - &1 / &2`; `c + &1 / &2`; `c:real`] HAS_REAL_INTEGRAL_OFFSET) THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL] THEN
    REWRITE_TAC[REAL_ARITH `(c - &1 / &2) - c = --(&1 / &2) /\
                            (c + &1 / &2) - c = &1 / &2`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c. a <= b /\ b <= c
            ==> real_integral (real_interval[a,b]) f +
                real_integral (real_interval[b,c]) f =
                real_integral (real_interval[a,c]) f`
  (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. sum(0..N)
          (\n. real_integral (real_interval[&n - &1 / &2,&n + &1 / &2]) f +
               real_integral
                (real_interval[--(&n + &1) - &1 / &2,
                               --(&n + &1) + &1 / &2]) f) =
        real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f`
  (LABEL_TAC "tel") THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    REWRITE_TAC[REAL_ARITH
     `(t + &1) - &1 / &2 = t + &1 / &2 /\
      --((t + &1) + &1) - &1 / &2 = --((t + &1) + &3 / &2) /\
      --((t + &1) + &1) + &1 / &2 = --(t + &3 / &2) /\
      --(&0 + &1) - &1 / &2 = --(&0 + &3 / &2) /\
      --(&0 + &1) + &1 / &2 = &0 - &1 / &2`]
    THENL
     [USE_THEN "comb" (MP_TAC o SPECL
       [`--(&0 + &3 / &2)`; `&0 - &1 / &2`; `&0 + &1 / &2`]) THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; REAL_ARITH_TAC];
      USE_THEN "comb" (MP_TAC o SPECL
       [`--((&N + &1) + &3 / &2)`; `--(&N + &3 / &2)`; `&N + &1 / &2`]) THEN
      USE_THEN "comb" (MP_TAC o SPECL
       [`--((&N + &1) + &3 / &2)`; `&N + &1 / &2`;
        `(&N + &1) + &1 / &2`]) THEN
      MP_TAC(SPEC `N:num` REAL_POS) THEN
      SIMP_TAC[REAL_ARITH
       `&0 <= t
        ==> --((t + &1) + &3 / &2) <= t + &1 / &2 /\
            t + &1 / &2 <= (t + &1) + &1 / &2 /\
            --((t + &1) + &3 / &2) <= --(t + &3 / &2) /\
            --(t + &3 / &2) <= t + &1 / &2`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. ((\x. sum(0..N) (\n. f(x + &n) + f(x - (&n + &1))))
         has_real_integral
         real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f)
        (real_interval[--(&1 / &2),&1 / &2])`
  (LABEL_TAC "part") THENL
   [GEN_TAC THEN USE_THEN "tel" (SUBST1_TAC o SYM o SPEC `N:num`) THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "off" (MP_TAC o SPEC `--(&n + &1)`) THEN
    REWRITE_TAC[GSYM real_sub];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\N x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1)))`;
    `g:real->real`;
    `\x:real. (&4 * C * (&1 + (&1 / &2) pow 2)) *
              real_infsum (from 0) (\n. inv(&1 + &n pow 2))`;
    `real_interval[--(&1 / &2),&1 / &2]`] REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`N:num`; `x:real`] THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `sum(0..N) (\n. (&4 * C * (&1 + (&1 / &2) pow 2)) *
                       inv(&1 + &n pow 2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
          ASM_REWRITE_TAC[REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          MP_TAC(ISPECL [`\n. inv(&1 + &n pow 2)`; `from 0`; `N:num`]
            REAL_PARTIAL_SUMS_LE_INFSUM) THEN
          REWRITE_TAC[FROM_INTER_NUMSEG;
                      REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
          DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
          REWRITE_TAC[REAL_LE_INV_EQ] THEN
          MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
          REWRITE_TAC[REAL_LE_POW_2]]];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      USE_THEN "sums" (MP_TAC o SPEC `x:real`) THEN
      REWRITE_TAC[REAL_SERIES_FROM]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[--(&1 / &2),&1 / &2]) g = i`
   (fun th -> ASM_MESON_TAC[th; REAL_INTEGRABLE_INTEGRAL]) THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\N. real_integral (real_interval[--(&1 / &2),&1 / &2])
         (\x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1))))` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN
   `!N. real_integral (real_interval[--(&1 / &2),&1 / &2])
         (\x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1)))) =
        real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_MESON_TAC[REAL_INTEGRAL_UNIQUE]; ALL_TAC] THEN
  USE_THEN "int" MP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [HAS_REAL_INTEGRAL_ALT] THEN
  REWRITE_TAC[IN_UNIV; ETA_AX] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `B:real` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fourier series at 0 of a continuous function of period 1.             *)
(* ------------------------------------------------------------------------- *)

let FOURIER_FEJER_CESARO_UNIT_PERIOD = prove
 (`!g. g real_continuous_on (:real) /\ (!x. g(x + &1) = g x)
       ==> ((\n. sum(0..n)
                  (\m. real_integral (real_interval[--(&1 / &2),&1 / &2]) g +
                       &2 * sum(1..m)
                             (\k. real_integral
                                    (real_interval[--(&1 / &2),&1 / &2])
                                    (\x. g x * cos(&2 * pi * &k * x)))) /
                 (&n + &1))
            ---> g(&0)) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h real_continuous_on (:real)
        ==> real_integral (real_interval[--pi,pi]) (\u. h(u / (&2 * pi))) =
            (&2 * pi) * real_integral (real_interval[--(&1 / &2),&1 / &2]) h`
  (LABEL_TAC "str") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL
     [`h:real->real`;
      `real_integral (real_interval[--(&1 / &2),&1 / &2]) h`;
      `--(&1 / &2)`; `&1 / &2`; `inv(&2 * pi)`] HAS_REAL_INTEGRAL_STRETCH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL;
                 REAL_INTERVAL_EQ_EMPTY; REAL_LT_IMP_LE; REAL_ABS_INV;
                 REAL_ARITH `~(&1 / &2 < --(&1 / &2))`;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    REWRITE_TAC[REAL_ARITH `inv a * x:real = x / a`;
                REAL_ARITH `(&2 * pi) * --(&1 / &2) = --pi /\
                            (&2 * pi) * &1 / &2 = pi`];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL [`\u. (g:real->real)(u / (&2 * pi))`; `&0`]
    FOURIER_FEJER_CESARO_SUMMABLE_SIMPLE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[real_div] THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_RMUL; REAL_CONTINUOUS_ON_ID] THEN
      ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x + &2 * pi) / (&2 * pi) = x / (&2 * pi) + &1`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD;
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP REAL_SEQ_OFFSET) THEN
  REWRITE_TAC[ADD_SUB; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[REAL_ARITH `&0 / x = &0`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FOURIER_SUM_0_INTEGRALS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[real_div] THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_RMUL; REAL_CONTINUOUS_ON_ID] THEN
    ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`] THEN
  SUBGOAL_THEN
   `!k. real_integral (real_interval[--pi,pi])
          (\x. cos(&k * x) * g(x / (&2 * pi))) =
        (&2 * pi) *
        real_integral (real_interval[--(&1 / &2),&1 / &2])
          (\x. g x * cos(&2 * pi * &k * x))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    USE_THEN "str" (MP_TAC o SPEC `\x. (g:real->real) x *
                                       cos(&2 * pi * &k * x)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON_COS];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real` THEN
    SUBGOAL_THEN `&2 * pi * &k * u / (&2 * pi) = &k * u` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[REAL_MUL_SYM]];
    ALL_TAC] THEN
  USE_THEN "str" (MP_TAC o SPEC `g:real->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let FOURIER_COSINE_SERIES_UNIT_PERIOD = prove
 (`!g l. g real_continuous_on (:real) /\ (!x. g(x + &1) = g x) /\
         ((\k. real_integral (real_interval[--(&1 / &2),&1 / &2])
                             (\x. g x * cos(&2 * pi * &k * x)))
          real_sums l) (from 1)
         ==> g(&0) =
             real_integral (real_interval[--(&1 / &2),&1 / &2]) g + &2 * l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. sum(0..n)
         (\m. real_integral (real_interval[--(&1 / &2),&1 / &2]) g +
              &2 * sum(1..m)
                    (\k. real_integral
                           (real_interval[--(&1 / &2),&1 / &2])
                           (\x. g x * cos(&2 * pi * &k * x)))) /
        (&n + &1)` THEN
  ASM_SIMP_TAC[FOURIER_FEJER_CESARO_UNIT_PERIOD;
               TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
   [REAL_ARITH `x / y:real = inv y * x`] THEN
  MATCH_MP_TAC REALLIM_CESARO THEN
  MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC[GSYM REAL_SERIES_FROM]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation.                                                        *)
(* ------------------------------------------------------------------------- *)

let POISSON_SUMMATION_EXPLICIT = prove
 (`!f C a c.
        f real_continuous_on (:real) /\
        (!x. abs(f x) <= C / (&1 + x pow 2)) /\
        (!k. ((\x. f x * cos(&2 * pi * &k * (x - a))) has_real_integral c k)
             (:real)) /\
        real_summable (from 1) c
        ==> ((\n. f(a + &n) + f(a - (&n + &1))) real_sums
             (c 0 + &2 * real_infsum (from 1) c)) (from 0)`,
  let lemma1 = prove
   (`!k n x. cos(&2 * pi * &k * (x + &n)) = cos(&2 * pi * &k * x) /\
             cos(&2 * pi * &k * (x - (&n + &1))) = cos(&2 * pi * &k * x)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[REAL_ARITH
     `&2 * pi * k * (x + n) = &2 * pi * k * x + (&2 * pi) * (k * n) /\
      &2 * pi * k * (x - m) = &2 * pi * k * x - (&2 * pi) * (k * m)`] THEN
    REWRITE_TAC[COS_ADD; COS_SUB] THEN
    SIMP_TAC[COS_INTEGER_2PI; SIN_INTEGER_2PI; INTEGER_CLOSED] THEN
    REAL_ARITH_TAC)
  and lemma2 = prove
   (`!f i a. ((\x. f(a + x)) has_real_integral i) (:real) <=>
             (f has_real_integral i) (:real)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV] THEN
    SUBGOAL_THEN `lift o (\x. f(a + x)) o drop =
                  (\x. (lift o f o drop)(lift a + x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_ADD; LIFT_DROP];
      REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; TRANSLATION_UNIV]]) in
  let lemma3 = prove
   (`!f C c.
          f real_continuous_on (:real) /\
          (!x. abs(f x) <= C / (&1 + x pow 2)) /\
          (!k. ((\x. f x * cos(&2 * pi * &k * x)) has_real_integral c k)
               (:real)) /\
          real_summable (from 1) c
          ==> ((\n. f(&n) + f(--(&n + &1))) real_sums
               (c 0 + &2 * real_infsum (from 1) c)) (from 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:real->real`; `C:real`] PERIODIZATION_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sums")))) THEN
    SUBGOAL_THEN
     `!k. ((\x. g x * cos(&2 * pi * &k * x)) has_real_integral c k)
          (real_interval[--(&1 / &2),&1 / &2])`
    (LABEL_TAC "gint") THENL
     [GEN_TAC THEN MATCH_MP_TAC PERIODIZATION_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC
       [`\x. (f:real->real) x * cos(&2 * pi * &k * x)`; `C:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_ABS_MUL] THEN
        TRANS_TAC REAL_LE_TRANS `abs((f:real->real) x) * &1` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN
          REWRITE_TAC[REAL_ABS_POS; COS_BOUND];
          ASM_REWRITE_TAC[REAL_MUL_RID]];
        X_GEN_TAC `x:real` THEN
        REWRITE_TAC[lemma1; GSYM REAL_ADD_RDISTRIB] THEN
        MATCH_MP_TAC REAL_SERIES_RMUL THEN
        USE_THEN "sums" (MATCH_ACCEPT_TAC o SPEC `x:real`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `g(&0) = c 0 + &2 * real_infsum (from 1) c`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`g:real->real`; `real_infsum (from 1) c`]
        FOURIER_COSINE_SERIES_UNIT_PERIOD) THEN
      USE_THEN "gint" (fun th ->
        REWRITE_TAC[MATCH_MP REAL_INTEGRAL_UNIQUE (SPEC_ALL th)]) THEN
      ASM_REWRITE_TAC[ETA_AX; REAL_SUMS_INFSUM] THEN
      DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      USE_THEN "gint" (MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COS_0; REAL_MUL_RID;
                  ETA_AX];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "sums" (MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[REAL_ADD_LID; REAL_ARITH `&0 - x = --x`]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:real->real)(a + x)`; `&2 * C * (&1 + a pow 2)`;
                 `c:num->real`] lemma3) THEN
  ASM_REWRITE_TAC[GSYM real_sub] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_ID;
             REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    X_GEN_TAC `x:real` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`abs a`; `a:real`; `x:real`] o CONJUNCT2 o
      MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
    REWRITE_TAC[REAL_LE_REFL; REAL_POW2_ABS; real_div];
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL
     [`\x. (f:real->real) x * cos(&2 * pi * &k * (x - a))`;
      `(c:num->real) k`; `a:real`] lemma2) THEN
    ASM_REWRITE_TAC[REAL_ADD_SUB]]);;

let POISSON_SUMMATION = prove
 (`!f C a.
        f real_continuous_on (:real) /\
        (!x. abs(f x) <= C / (&1 + x pow 2)) /\
        real_summable (from 1)
          (\k. real_integral (:real) (\x. f x * cos(&2 * pi * &k * (x - a))))
        ==> ((\n. f(a + &n) + f(a - (&n + &1))) real_sums
             real_integral (:real) f +
             &2 * real_infsum (from 1)
                    (\k. real_integral (:real)
                           (\x. f x * cos(&2 * pi * &k * (x - a)))))
            (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real->real`; `C:real`; `a:real`;
    `\k. real_integral (:real) (\x. f x * cos(&2 * pi * &k * (x - a)))`]
   POISSON_SUMMATION_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COS_0; REAL_MUL_RID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY THEN
  EXISTS_TAC `C:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[REAL_CLOSED_UNIV] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL) THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_ID;
               REAL_CONTINUOUS_ON_CONST];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON_COS]];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `abs((f:real->real) x) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; COS_BOUND];
      ASM_REWRITE_TAC[REAL_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian integral along horizontal lines in the complex plane.        *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_INTEGRAL_GAUSSIAN = prove
 (`!c. &0 < c
       ==> ((\x. exp(--(c * x pow 2))) has_real_integral sqrt(pi / c))
           (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC GAUSSIAN_INTEGRAL THEN
  REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`sqrt c`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_NEG_0; VECTOR_ADD_RID; DIMINDEX_1;
              REAL_POW_1] THEN
  SUBGOAL_THEN `IMAGE (\x:real^1. inv(sqrt c) % x) (:real^1) = (:real^1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^1` THEN
    EXISTS_TAC `sqrt c % y:real^1` THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 VECTOR_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; REAL_POW_MUL] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
    REWRITE_TAC[GSYM LIFT_CMUL; SQRT_DIV; real_div] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    REWRITE_TAC[REAL_MUL_AC]]);;

let GAUSSIAN_HLINE_DECAY = prove
 (`!c y e. &0 < c /\ &0 < e
           ==> ?B. !z. B <= abs(Re z) /\ abs(Im z) <= y
                       ==> norm(cexp(--(Cx c * z pow 2))) < e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `&1 + abs(y pow 2 - log e / c)` THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_POW_2] THEN
  SUBGOAL_THEN `e = exp(log e)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN
  SUBGOAL_THEN `Im z pow 2 <= y pow 2 /\ abs(Re z) <= Re z pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(log e) / c < Re z pow 2 - Im z pow 2` MP_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC]);;

let GAUSSIAN_HLINE_LIMITS = prove
 (`!c w. &0 < c
         ==> ((\x. cexp(--(Cx c * (Cx x + w) pow 2))) --> Cx(&0))
             at_posinfinity /\
             ((\x. cexp(--(Cx c * (Cx x + w) pow 2))) --> Cx(&0))
             at_neginfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LIM_AT_POSINFINITY; LIM_AT_NEGINFINITY; dist;
              COMPLEX_SUB_RZERO] THEN
  CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `abs(Im w)`; `e:real`] GAUSSIAN_HLINE_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THENL
   [EXISTS_TAC `abs B + abs(Re w)`; EXISTS_TAC `--(abs B + abs(Re w))`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC);;

let GAUSSIAN_MOMENT_COMPLEX_SHIFT = prove
 (`!c w. &0 < c
         ==> ((\x. (Cx(drop x) + w) *
                   cexp(--(Cx c * (Cx(drop x) + w) pow 2)))
              has_integral Cx(&0)) (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. --inv(Cx(&2 * c)) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))`;
    `\x:real^1. (Cx(drop x) + w) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))`;
    `Cx(&0)`; `Cx(&0)`] HAS_INTEGRAL_DERIVATIVE_UNIV) THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LIM_NULL_COMPLEX_LMUL; GAUSSIAN_HLINE_LIMITS] THEN
  X_GEN_TAC `x:real^1` THEN
  MP_TAC(INST
   [`\z:complex. --inv(Cx(&2 * c)) * cexp(--(Cx c * (z + w) pow 2))`,
    `f:complex->complex`;
    `(Cx(drop x) + w) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))`,
    `f':complex`;
    `x:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CX_MUL] THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

let GAUSSIAN_INTEGRAL_COMPLEX_SHIFT = prove
 (`!c w. &0 < c
         ==> ((\x. cexp(--(Cx c * (Cx(drop x) + w) pow 2)))
              has_integral Cx(sqrt(pi / c))) (:real^1)`,
  let lemma = prove
   (`!x w z. z IN segment[Cx x,Cx x + w]
             ==> abs(Re z - x) <= abs(Re w) /\ abs(Im z) <= abs(Im w)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_SEGMENT] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE_CX; IM_CX] THEN
    REWRITE_TAC[REAL_ARITH `((&1 - u) * x + u * (x + r)) - x = u * r`;
                REAL_MUL_RZERO; REAL_ADD_LID; REAL_ABS_MUL] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. cexp(--(Cx c * z pow 2))`; `(:complex)`;
                 `{}:complex->bool`] HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  REWRITE_TAC[CONVEX_UNIV; FINITE_EMPTY; INTERIOR_UNIV; DIFF_EMPTY;
              IN_UNIV; WITHIN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
      GEN_TAC] THEN
    COMPLEX_DIFFERENTIABLE_TAC;
    DISCH_THEN(X_CHOOSE_TAC `g:complex->complex`)] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?B. !x. B <= abs x
                    ==> norm((g:complex->complex)(Cx x + w) - g(Cx x)) < e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:real`; `abs(Im w)`; `e / (norm(w:complex) + &1)`]
      GAUSSIAN_HLINE_DECAY) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; NORM_POS_LE;
                 REAL_ARITH `&0 <= x ==> &0 < x + &1`] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    EXISTS_TAC `abs B + abs(Re w)` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`g:complex->complex`; `\z. cexp(--(Cx c * z pow 2))`;
                   `linepath(Cx x,Cx x + w)`; `(:complex)`]
      PATH_INTEGRAL_PRIMITIVE) THEN
    ASM_REWRITE_TAC[WITHIN_UNIV; IN_UNIV; VALID_PATH_LINEPATH; SUBSET_UNIV;
                    PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
    DISCH_THEN(MP_TAC o SPEC `e / (norm(w:complex) + &1)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_BOUND_LINEPATH)) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; NORM_POS_LE;
                 REAL_ARITH `&0 <= x ==> &0 <= x + &1`] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_THEN(MP_TAC o MATCH_MP lemma) THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_ADD_SUB] THEN
    MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
    REWRITE_TAC[REAL_ARITH `a / b * c:real = (a * c) / b`] THEN
    SIMP_TAC[REAL_LT_LDIV_EQ; NORM_POS_LE;
             REAL_ARITH `&0 <= x ==> &0 < x + &1`] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^1. (g:complex->complex)(Cx(drop x) + w) - g(Cx(drop x))`;
    `\x:real^1. cexp(--(Cx c * (Cx(drop x) + w) pow 2)) -
                cexp(--(Cx c * Cx(drop x) pow 2))`;
    `Cx(&0)`; `Cx(&0)`] HAS_INTEGRAL_DERIVATIVE_UNIV) THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
      CONJ_TAC THENL
       [MP_TAC(INST
         [`\z:complex. (g:complex->complex)(z + w)`,`f:complex->complex`;
          `cexp(--(Cx c * (Cx(drop x) + w) pow 2))`,`f':complex`;
          `x:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(ISPECL
         [`\z:complex. z + w`; `g:complex->complex`; `Cx(&1)`;
          `cexp(--(Cx c * (Cx(drop x) + w) pow 2))`; `Cx(drop x)`]
         COMPLEX_DIFF_CHAIN_AT) THEN
        ASM_REWRITE_TAC[o_DEF; COMPLEX_MUL_RID] THEN
        DISCH_THEN MATCH_MP_TAC THEN COMPLEX_DIFF_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID];
        MP_TAC(INST
         [`g:complex->complex`,`f:complex->complex`;
          `cexp(--(Cx c * Cx(drop x) pow 2))`,`f':complex`;
          `x:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[LIM_AT_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `B:real` THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[LIM_AT_NEGINFINITY; dist; COMPLEX_SUB_RZERO] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `--B:real` THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_GAUSSIAN) THEN
  REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_LINEAR o C CONJ CXDROP_LINEAR) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; CX_EXP; CX_NEG; CX_MUL; CX_POW; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_ADD) THEN
  REWRITE_TAC[COMPLEX_SUB_ADD2; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Fourier transforms of the Gaussian and of its first moment.               *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_REAL_INTEGRALS = prove
 (`!c b. &0 < c
         ==> ((\x. exp(--(c * x pow 2)) * cos(b * x))
              has_real_integral
              sqrt(pi / c) * exp(--(b pow 2 / (&4 * c)))) (:real) /\
             ((\x. exp(--(c * x pow 2)) * sin(b * x))
              has_real_integral &0) (:real) /\
             ((\x. x * exp(--(c * x pow 2)) * sin(b * x))
              has_real_integral
              b / (&2 * c) * sqrt(pi / c) * exp(--(b pow 2 / (&4 * c))))
             (:real) /\
             ((\x. x * exp(--(c * x pow 2)) * cos(b * x))
              has_real_integral &0) (:real)`,
  let lemma0 = prove
   (`!f:real^1->complex l.
          (f has_integral l) (:real^1)
          ==> ((\x. Re(f(lift x))) has_real_integral Re l) (:real) /\
              ((\x. Im(f(lift x))) has_real_integral Im l) (:real)`,
    REWRITE_TAC[GSYM IMAGE_LIFT_UNIV; HAS_REAL_INTEGRAL_RE_IM])
  and lemma1 = prove
   (`!z w. Re(z * w) = Re z * Re w - Im z * Im w /\
           Im(z * w) = Re z * Im w + Im z * Re w`,
    REWRITE_TAC[complex_mul; RE; IM])
  and lemma2 = prove
   (`!c x y. Re(cexp(--(Cx c * (Cx x + ii * Cx y) pow 2))) =
             exp(c * y pow 2) * exp(--(c * x pow 2)) * cos(&2 * c * y * x) /\
             Im(cexp(--(Cx c * (Cx x + ii * Cx y) pow 2))) =
             --(exp(c * y pow 2) * exp(--(c * x pow 2)) *
                sin(&2 * c * y * x))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RE_CEXP; IM_CEXP; RE_NEG; IM_NEG; RE_MUL_CX; IM_MUL_CX;
                RE_POW_2; IM_POW_2; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II; REAL_NEG_0; REAL_ADD_LID; REAL_ADD_RID;
                COS_NEG; SIN_NEG] THEN
    REWRITE_TAC[REAL_ARITH `c * &2 * x * y:real = &2 * c * y * x`;
                REAL_ARITH `--(c * (x pow 2 - y pow 2)):real =
                            c * y pow 2 + --(c * x pow 2)`;
                REAL_EXP_ADD] THEN
    REAL_ARITH_TAC) in
  let lemma3 = prove
   (`!c y. &0 < c
           ==> ((\x. exp(--(c * x pow 2)) * cos(&2 * c * y * x))
                has_real_integral sqrt(pi / c) * exp(--(c * y pow 2)))
               (:real) /\
               ((\x. exp(--(c * x pow 2)) * sin(&2 * c * y * x))
                has_real_integral &0) (:real) /\
               ((\x. x * exp(--(c * x pow 2)) * sin(&2 * c * y * x))
                has_real_integral y * sqrt(pi / c) * exp(--(c * y pow 2)))
               (:real) /\
               ((\x. x * exp(--(c * x pow 2)) * cos(&2 * c * y * x))
                has_real_integral &0) (:real)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:real`; `ii * Cx y`] GAUSSIAN_MOMENT_COMPLEX_SHIFT) THEN
    MP_TAC(SPECL [`c:real`; `ii * Cx y`] GAUSSIAN_INTEGRAL_COMPLEX_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP lemma0) THEN
    REWRITE_TAC[LIFT_DROP; RE_CX; IM_CX; lemma2] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "s")) THEN
    DISCH_THEN(MP_TAC o MATCH_MP lemma0) THEN
    REWRITE_TAC[LIFT_DROP; RE_CX; IM_CX; lemma1; lemma2;
                RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II; REAL_NEG_0;
                REAL_ADD_LID; REAL_ADD_RID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mc") (LABEL_TAC "ms")) THEN
    SUBGOAL_THEN `exp(--(c * y pow 2)) * exp(c * y pow 2) = &1`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "c" (MP_TAC o SPEC `exp(--(c * y pow 2))` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL);
      USE_THEN "s" (MP_TAC o SPEC `--exp(--(c * y pow 2))` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL);
      USE_THEN "c" (MP_TAC o SPEC `y:real` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
      USE_THEN "ms" MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
      ONCE_REWRITE_TAC[CONJ_SYM] THEN
      DISCH_THEN(MP_TAC o SPEC `exp(--(c * y pow 2))` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL o MATCH_MP HAS_REAL_INTEGRAL_SUB);
      USE_THEN "s" (MP_TAC o SPEC `y:real` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
      USE_THEN "mc" MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o SPEC `exp(--(c * y pow 2))` o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL o MATCH_MP HAS_REAL_INTEGRAL_ADD)] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `b / (&2 * c)`] lemma3) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. &2 * c * b / (&2 * c) * x = b * x) /\
    c * (b / (&2 * c)) pow 2 = b pow 2 / (&4 * c)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [GEN_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD);;

let GAUSSIAN_FOURIER_INTEGRALS = prove
 (`!t k. &0 < t
         ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral exp(--(pi * k pow 2 / t)) / sqrt t) (:real) /\
             ((\x. exp(--(pi * t * x pow 2)) * sin(&2 * pi * k * x))
              has_real_integral &0) (:real) /\
             ((\x. x * exp(--(pi * t * x pow 2)) * sin(&2 * pi * k * x))
              has_real_integral k / t * exp(--(pi * k pow 2 / t)) / sqrt t)
             (:real) /\
             ((\x. x * exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral &0) (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pi * t`; `&2 * pi * k`] GAUSSIAN_REAL_INTEGRALS) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(&2 * pi * k) pow 2 / (&4 * pi * t) = pi * k pow 2 / t /\
    (&2 * pi * k) / (&2 * pi * t) = k / t /\
    sqrt(pi / (pi * t)) = inv(sqrt t)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM SQRT_INV] THEN REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; AP_TERM_TAC] THEN
    MP_TAC PI_POS THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_ARITH `inv s * e:real = e / s`]]);;

let GAUSSIAN_FOURIER_TRANSFORM = prove
 (`!t k. &0 < t
         ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral exp(--(pi * k pow 2 / t)) / sqrt t) (:real)`,
  SIMP_TAC[GAUSSIAN_FOURIER_INTEGRALS]);;

let GAUSSIAN_SHIFT_INTEGRALS = prove
 (`!t k a. &0 < t
           ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * (x - a)))
                has_real_integral
                cos(&2 * pi * k * a) * exp(--(pi * k pow 2 / t)) / sqrt t)
               (:real) /\
               ((\x. x * exp(--(pi * t * x pow 2)) *
                     cos(&2 * pi * k * (x - a)))
                has_real_integral
                sin(&2 * pi * k * a) *
                k / t * exp(--(pi * k pow 2 / t)) / sqrt t) (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:real`; `k:real`] GAUSSIAN_FOURIER_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (CONJUNCTS_THEN2 (LABEL_TAC "s")
   (CONJUNCTS_THEN2 (LABEL_TAC "ms") (LABEL_TAC "mc")))) THEN
  REWRITE_TAC[COS_SUB; REAL_ARITH
   `&2 * pi * k * (x - a) = &2 * pi * k * x - &2 * pi * k * a`] THEN
  CONJ_TAC THENL
   [USE_THEN "s" (MP_TAC o SPEC `sin(&2 * pi * k * a)` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    USE_THEN "c" (MP_TAC o SPEC `cos(&2 * pi * k * a)` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL);
    USE_THEN "ms" (MP_TAC o SPEC `sin(&2 * pi * k * a)` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    USE_THEN "mc" (MP_TAC o SPEC `cos(&2 * pi * k * a)` o
      MATCH_MP HAS_REAL_INTEGRAL_LMUL)] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_ADD) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let GAUSSIAN_DECAY = prove
 (`!c x. &0 < c
         ==> exp(--(c * x pow 2)) <= (&1 + inv c) / (&1 + x pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c * x pow 2 /\ &0 < &1 + x pow 2 /\ &0 <= inv c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_LT_IMP_LE;
                 REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&1 + c * x pow 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
    SUBGOAL_THEN `inv(c:real) * c * x pow 2 = x pow 2` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID];
      ASM_REAL_ARITH_TAC]]);;

let GAUSSIAN_MOMENT_DECAY = prove
 (`!c x. &0 < c
         ==> abs(x * exp(--(c * x pow 2))) <=
             (&1 + &2 / c) pow 2 / (&1 + x pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c / &2`; `x:real`] GAUSSIAN_DECAY) THEN
  ASM_REWRITE_TAC[REAL_HALF; REAL_INV_DIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 + x pow 2 /\ abs x <= &1 + x pow 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `abs x - &1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_POW2_ABS) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(c * x pow 2)) =
    exp(--(c / &2 * x pow 2)) * exp(--(c / &2 * x pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP]] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&1 + x pow 2) * (&1 + &2 / c) / (&1 + x pow 2) *
    (&1 + &2 / c) / (&1 + x pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < &1 + x pow 2` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Theta inversion.                                                          *)
(* ------------------------------------------------------------------------- *)

let THETA_INVERSION_EVEN = prove
 (`!t a. &0 < t
         ==> real_summable (from 1)
               (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a)) /\
             ((\n. exp(--(pi * t * (&n + a) pow 2)) +
                   exp(--(pi * t * (&n + &1 - a) pow 2)))
              real_sums
              inv(sqrt t) *
              (&1 + &2 * real_infsum (from 1)
                 (\n. exp(--(pi * &n pow 2 / t)) *
                      cos(&2 * pi * &n * a)))) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. (&1 + inv(pi / t)) * inv(&1 + &n pow 2)` THEN
    SIMP_TAC[REAL_SUMMABLE_LMUL; REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
    EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    TRANS_TAC REAL_LE_TRANS `exp(--(pi * &n pow 2 / t)) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE; COS_BOUND];
      REWRITE_TAC[REAL_MUL_RID; GSYM real_div] THEN
      MP_TAC(SPECL [`pi / t`; `&n`] GAUSSIAN_DECAY) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; PI_POS] THEN
      REWRITE_TAC[REAL_ARITH `pi / t * x = pi * x / t`]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\n. cos(&2 * pi * &n * a) * exp(--(pi * &n pow 2 / t)) / sqrt t) =
    (\n. inv(sqrt t) *
         exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_div; REAL_MUL_AC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. exp(--(pi * t * x pow 2))`; `&1 + inv(pi * t)`; `a:real`;
    `\n. cos(&2 * pi * &n * a) * exp(--(pi * &n pow 2 / t)) / sqrt t`]
   POISSON_SUMMATION_EXPLICIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GAUSSIAN_SHIFT_INTEGRALS; REAL_SUMMABLE_LMUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
      REWRITE_TAC[REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN
      GEN_TAC THEN DISCH_TAC THEN REAL_DIFFERENTIABLE_TAC;
      X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_ABS_EXP] THEN
      MP_TAC(SPECL [`pi * t`; `x:real`] GAUSSIAN_DECAY) THEN
      ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; GSYM REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INFSUM_LMUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BINOP_TAC THEN
    REPEAT AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COS_0; real_div;
                REAL_NEG_0; REAL_EXP_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
    REAL_ARITH_TAC]);;

let THETA_INVERSION_ODD = prove
 (`!t a. &0 < t
         ==> real_summable (from 1)
               (\n. &n * exp(--(pi * &n pow 2 / t)) * sin(&2 * pi * &n * a)) /\
             ((\n. (&n + a) * exp(--(pi * t * (&n + a) pow 2)) -
                   (&n + &1 - a) * exp(--(pi * t * (&n + &1 - a) pow 2)))
              real_sums
              &2 * inv(t * sqrt t) *
              real_infsum (from 1)
                 (\n. &n * exp(--(pi * &n pow 2 / t)) *
                      sin(&2 * pi * &n * a))) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. (&1 + &2 / (pi / t)) pow 2 * inv(&1 + &n pow 2)` THEN
    SIMP_TAC[REAL_SUMMABLE_LMUL; REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
    EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    TRANS_TAC REAL_LE_TRANS `abs(&n * exp(--(pi * &n pow 2 / t))) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; SIN_BOUND];
      REWRITE_TAC[REAL_MUL_RID; GSYM real_div] THEN
      MP_TAC(SPECL [`pi / t`; `&n`] GAUSSIAN_MOMENT_DECAY) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; PI_POS] THEN
      REWRITE_TAC[REAL_ARITH `pi / t * x = pi * x / t`]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\n. sin(&2 * pi * &n * a) *
         &n / t * exp(--(pi * &n pow 2 / t)) / sqrt t) =
    (\n. inv(t * sqrt t) *
         &n * exp(--(pi * &n pow 2 / t)) * sin(&2 * pi * &n * a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_div; REAL_INV_MUL; REAL_MUL_AC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. x * exp(--(pi * t * x pow 2))`; `(&1 + &2 / (pi * t)) pow 2`;
    `a:real`;
    `\n. sin(&2 * pi * &n * a) *
         &n / t * exp(--(pi * &n pow 2 / t)) / sqrt t`]
   POISSON_SUMMATION_EXPLICIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GAUSSIAN_SHIFT_INTEGRALS; REAL_SUMMABLE_LMUL;
                 GSYM REAL_MUL_ASSOC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
      REWRITE_TAC[REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN
      GEN_TAC THEN DISCH_TAC THEN REAL_DIFFERENTIABLE_TAC;
      X_GEN_TAC `x:real` THEN
      MP_TAC(SPECL [`pi * t`; `x:real`] GAUSSIAN_MOMENT_DECAY) THEN
      ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; GSYM REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INFSUM_LMUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(a + &n) pow 2 = (&n + a) pow 2 /\
      (a - (&n + &1)) pow 2 = (&n + &1 - a) pow 2`
     (fun th -> REWRITE_TAC[th])
    THENL [REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; SIN_0; REAL_ADD_LID]]);;

let THETA_INVERSION = prove
 (`!t. &0 < t
       ==> real_summable (from 1) (\n. exp(--(pi * t * &n pow 2))) /\
           real_summable (from 1) (\n. exp(--(pi * &n pow 2 / t))) /\
           &1 + &2 * real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2))) =
           inv(sqrt t) *
           (&1 + &2 * real_infsum (from 1) (\n. exp(--(pi * &n pow 2 / t))))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_summable (from 1) (\n. exp(--(pi * t * &n pow 2)))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`inv t:real`; `&0`] THETA_INVERSION_EVEN) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[REAL_MUL_RZERO; COS_0; REAL_MUL_RID; real_div;
                REAL_INV_INV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `((\n. exp(--(pi * t * &n pow 2)) + exp(--(pi * t * (&n + &1) pow 2)))
     real_sums
     (&1 + &2 * real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2)))))
    (from 0)`
  (LABEL_TAC "s") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
    SPEC_TAC(`real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2)))`,
             `l:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. exp(--(pi * t * &n pow 2))`; `l:real`; `1`; `0`]
      REAL_SUMS_OFFSET_REV) THEN
    MP_TAC(ISPECL [`1`; `\n. exp(--(pi * t * &n pow 2))`; `l:real`; `0`]
      REAL_SUMS_REINDEX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; ARITH] THEN
    REWRITE_TAC[IMP_IMP; SUM_SING_NUMSEG] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_ADD o
      ONCE_REWRITE_RULE[CONJ_SYM]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `&0`] THETA_INVERSION_EVEN) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; COS_0; REAL_MUL_RID; REAL_ADD_RID;
                  REAL_SUB_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "s" MP_TAC THEN REWRITE_TAC[IMP_IMP; REAL_SERIES_UNIQUE]);;
