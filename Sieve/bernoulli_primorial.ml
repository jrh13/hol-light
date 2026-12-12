(* ========================================================================= *)
(* Bernoulli numbers and polynomials scaled by the primorial: integrality,   *)
(* power sums along an arithmetic progression, and sizes.                    *)
(*                                                                           *)
(* primorial n is the product of the primes p <= n, bernoulli k x is the     *)
(* Bernoulli polynomial B_k(x) of Multivariate/realanalysis.ml, and B_k is   *)
(* the Bernoulli number bernoulli k (&0), so that B_1 = -1/2.                *)
(*                                                                           *)
(*   INTEGER_PRIMORIAL_MUL_BERNOULLI: primorial (k + 1) B_i is an integer    *)
(*     for i <= k.                                                           *)
(*   INTEGER_PRIMORIAL_MUL_POW_MUL_BERNOULLI: for an integer x and m > 0,    *)
(*     primorial (k + 1) m^k B_k(x / m) is an integer.                       *)
(*   BERNOULLI_PROGRESSION_SECOND_ORDER: for N > 0 and all n, a and u,       *)
(*     primorial (n + 1) (n + 1) (a^n + (a + N)^n + ... + (a + (u - 1) N)^n) *)
(*     - (n + 1) (primorial (n + 1) N^n B_n(a / N)) u is u^2 times an        *)
(*     integer.                                                              *)
(*   BERNOULLI_NUMBER_ABS_LE_FACT, BERNOULLI_ABS_LE_FACT: |B_n| <= n! and    *)
(*     |B_n(x)| <= (n + 1)! for 0 <= x <= 1.                                 *)
(*                                                                           *)
(* These are the arithmetic facts behind Voronoi's congruence.               *)
(* INTEGER_PRIMORIAL_MUL_BERNOULLI is proved directly, not from the theorem  *)
(* of von Staudt and Clausen.                                                *)
(*                                                                           *)
(* Method. (n + 1)! B_n is an integer, by induction from the recursion       *)
(* sum_{k <= n} C(n + 1, k) B_k = 0 (INTEGER_FACT_MUL_BERNOULLI), so only    *)
(* primes p <= n + 1 divide the denominator of B_n. Call x p-integral        *)
(* (pintegral p x) if m x is an integer for some m prime to p. The formula   *)
(* for the sum of the n-th powers of 0, ..., p - 1 gives                     *)
(*                                                                           *)
(*   p B_n = sum_{a < p} a^n                                                 *)
(*           - sum_{k < n} C(n, k) (p B_k) p^(n - k) / (n - k + 1)           *)
(*                                                                           *)
(* (PRIME_MUL_BERNOULLI_EQ), and p^j / (j + 1) is p-integral for a prime p,  *)
(* because the power of p in j + 1 divides p^j, as p^(j + 1) > j + 1         *)
(* (PINTEGRAL_POW_DIV). Hence p B_n is p-integral, by induction on n         *)
(* (PINTEGRAL_PRIME_MUL_BERNOULLI). If d x is an integer, d has only prime   *)
(* factors p <= n, and p x is p-integral for every prime p, then             *)
(* primorial n x is an integer (INTEGER_PRIMORIAL_MUL_LEMMA).                *)
(*                                                                           *)
(* For the values at rational points,                                        *)
(* m^k B_k(x / m) = sum_{i <= k} C(k, i) B_i x^(k - i) m^i                   *)
(* (BERNOULLI_SCALED_EXPANSION).                                             *)
(*                                                                           *)
(* For the progression, let P = primorial (n + 1). The polynomial            *)
(*                                                                           *)
(*   f(t) = P N^(n + 1) (B_(n+1)(t / N) - B_(n+1))                           *)
(*        = sum_{i <= n} c_i t^(n - i + 1),  c_i = C(n + 1, i) (P B_i) N^i,  *)
(*                                                                           *)
(* has integer coefficients. By B_(n+1)(x + 1) - B_(n+1)(x) = (n + 1) x^n,   *)
(* f(a + u N) - f(a) is P (n + 1) N times the power sum                      *)
(* (BERNOULLI_PROGRESSION_SUM). For a polynomial f with integer coefficients *)
(* and integers a and h, f(a + h) - f(a) is h f'(a) modulo h^2               *)
(* (INTEGER_POLYNOMIAL_SECOND_ORDER), and here                               *)
(* f'(a) = (n + 1) P N^n B_n(a / N), because                                 *)
(* (n - i + 1) C(n + 1, i) = (n + 1) C(n, i). With h = u N, dividing by N    *)
(* gives the congruence (BERNOULLI_PROGRESSION_SECOND_ORDER).                *)
(*                                                                           *)
(* For the sizes, |B_n| <= n! by induction from the same recursion, since    *)
(* sum_{k < n} C(n + 1, k) k! <= (n + 1)!; the bound on [0,1] then follows   *)
(* from BERNOULLI_BOUND. Also primorial n <= n! (PRIMORIAL_LE_FACT).         *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;
needs "Library/prime.ml";;
needs "Library/binomial.ml";;
needs "Library/floor.ml";;

(* ------------------------------------------------------------------------- *)
(* The primorial.                                                            *)
(* ------------------------------------------------------------------------- *)

let primorial = new_definition
 `primorial n = nproduct {p | prime p /\ p <= n} (\p. p)`;;

let FINITE_PRIMORIAL_PRIMES = prove
 (`!n. FINITE {p | prime p /\ p <= n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  SIMP_TAC[]);;

let PRIMORIAL_CLAUSES = prove
 (`primorial 0 = 1 /\
   (!n. primorial(SUC n) =
        if prime(SUC n) then SUC n * primorial n else primorial n)`,
  REWRITE_TAC[primorial] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `{p | prime p /\ p <= 0} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LE] THEN
      MESON_TAC[PRIME_0];
      REWRITE_TAC[NPRODUCT_CLAUSES]];
    GEN_TAC THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `{p | prime p /\ p <= SUC n} = SUC n INSERT {p | prime p /\ p <= n}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LE] THEN
        ASM_MESON_TAC[];
        SIMP_TAC[NPRODUCT_CLAUSES; FINITE_PRIMORIAL_PRIMES; IN_ELIM_THM] THEN
        REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`]];
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; LE] THEN ASM_MESON_TAC[]]]);;

let PRIMORIAL_NZ = prove
 (`!n. ~(primorial n = 0)`,
  GEN_TAC THEN REWRITE_TAC[primorial] THEN
  SIMP_TAC[NPRODUCT_EQ_0; FINITE_PRIMORIAL_PRIMES; IN_ELIM_THM] THEN
  MESON_TAC[PRIME_0]);;

let PRIME_DIVIDES_PRIMORIAL = prove
 (`!p n. prime p /\ p <= n ==> p divides primorial n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[primorial] THEN
  MP_TAC(ISPECL [`\p:num. p`; `{p | prime p /\ p <= n}`; `p:num`]
    NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_PRIMORIAL_PRIMES; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]);;

let PRIME_DIVIDES_PRIMORIAL_EQ = prove
 (`!p n. prime p ==> (p divides primorial n <=> p <= n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[PRIME_DIVIDES_PRIMORIAL]] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[PRIMORIAL_CLAUSES; DIVIDES_ONE] THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; LE] THEN
  ASM_MESON_TAC[]);;

let PRIMORIAL_DIVIDES_PRIMORIAL_LE = prove
 (`!m n. m <= n ==> primorial m divides primorial n`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN REWRITE_TAC[PRIMORIAL_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[DIVIDES_LMUL]);;

let PRIMORIAL_LE_FACT = prove
 (`!n. primorial n <= FACT n`,
  GEN_TAC THEN REWRITE_TAC[primorial; GSYM NPRODUCT_FACT] THEN
  MATCH_MP_TAC NPRODUCT_SUBSET_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; IN_DIFF] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[PRIME_IMP_NZ; LE_1]);;

(* ------------------------------------------------------------------------- *)
(* Real numbers x such that m x is an integer for some m prime to p: the     *)
(* rational numbers whose denominator is prime to p.                         *)
(* ------------------------------------------------------------------------- *)

let pintegral = new_definition
 `pintegral p x <=> ?m. ~(m = 0) /\ coprime(m,p) /\ integer(&m * x)`;;

let PINTEGRAL_INTEGER = prove
 (`!p x. integer x ==> pintegral p x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pintegral] THEN EXISTS_TAC `1` THEN
  ASM_REWRITE_TAC[ARITH_EQ; COPRIME_1; REAL_MUL_LID]);;

let PINTEGRAL_ADD = prove
 (`!p x y. pintegral p x /\ pintegral p y ==> pintegral p (x + y)`,
  REWRITE_TAC[pintegral] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `m * n:num` THEN
  ASM_REWRITE_TAC[MULT_EQ_0; COPRIME_LMUL; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `(&m * &n) * (x + y:real) = &n * (&m * x) + &m * (&n * y)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let PINTEGRAL_MUL = prove
 (`!p x y. pintegral p x /\ pintegral p y ==> pintegral p (x * y)`,
  REWRITE_TAC[pintegral] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `m * n:num` THEN
  ASM_REWRITE_TAC[MULT_EQ_0; COPRIME_LMUL; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `(&m * &n) * (x * y:real) = (&m * x) * (&n * y)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let PINTEGRAL_POW = prove
 (`!p x n. pintegral p x ==> pintegral p (x pow n)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[real_pow; PINTEGRAL_MUL; PINTEGRAL_INTEGER; INTEGER_CLOSED]);;

let PINTEGRAL_NEG = prove
 (`!p x. pintegral p x ==> pintegral p (--x)`,
  REWRITE_TAC[pintegral; REAL_MUL_RNEG] THEN
  MESON_TAC[INTEGER_CLOSED]);;

let PINTEGRAL_SUB = prove
 (`!p x y. pintegral p x /\ pintegral p y ==> pintegral p (x - y)`,
  SIMP_TAC[real_sub; PINTEGRAL_ADD; PINTEGRAL_NEG]);;

let PINTEGRAL_SUM = prove
 (`!p f s. FINITE s /\ (!i:A. i IN s ==> pintegral p (f i))
           ==> pintegral p (sum s f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PINTEGRAL_INTEGER; INTEGER_CLOSED; FORALL_IN_INSERT;
           PINTEGRAL_ADD]);;

let PINTEGRAL_POW_DIV = prove
 (`!p j. prime p ==> pintegral p (&p pow j / &(j + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pintegral] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`j + 1`; `p:num`] FACTORIZATION_INDEX) THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN EXISTS_TAC `u:num` THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `j + 1 = p EXP a * 0` THEN REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num) <= j` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `p EXP (j + 1) <= j + 1` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_LE_IMP THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
      TRANS_TAC DIVIDES_TRANS `p EXP a` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
      REWRITE_TAC[NOT_LE] THEN
      TRANS_TAC LTE_TRANS `2 EXP (j + 1)` THEN
      REWRITE_TAC[LT_POW2_REFL] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a + 1`) THEN
    REWRITE_TAC[ARITH_RULE `(a:num) < a + 1`; EXP_ADD; EXP_1] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    SUBGOAL_THEN `&u * &p pow j / &(p EXP a * u) = &p pow (j - a)`
     (fun th -> SIMP_TAC[th; INTEGER_CLOSED]) THEN
    SUBGOAL_THEN `(&p:real) pow j = &p pow (j - a) * &p pow a` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    SUBGOAL_THEN `~(&p pow a = &0:real) /\ ~(&u = &0:real)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ];
      CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The denominators of the Bernoulli numbers.                                *)
(* ------------------------------------------------------------------------- *)

let INTEGER_FACT_MUL_BERNOULLI = prove
 (`!n. integer(&(FACT(n + 1)) * bernoulli n (&0))`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[bernoulli] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_MUL_LID; INTEGER_CLOSED];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` BERNOULLI_NUMBER_ALT) THEN
  ASM_SIMP_TAC[SUM_CLAUSES_RIGHT; LE_1; LE_0] THEN
  REWRITE_TAC[GSYM ADD1; BINOM_PENULT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(FACT(SUC n)) * bernoulli n (&0) =
    --(sum(0..n-1)
         (\k. &(binom(SUC n,k)) * &(FACT n) * bernoulli k (&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a * f * b = f * a * b:real`; SUM_LMUL] THEN
    REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[INTEGER_CLOSED] `integer x ==> integer(--x)`) THEN
  MATCH_MP_TAC INTEGER_SUM THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`k + 1`; `n:num`] FACT_DIVIDES_FACT_LE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[divides]] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `&(binom(SUC n,k)) * (&(FACT(k + 1)) * &q) * bernoulli k (&0) =
    (&(binom(SUC n,k)) * &q) * (&(FACT(k + 1)) * bernoulli k (&0))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let BERNOULLI_SUB_NUMBER = prove
 (`!n x. bernoulli (n + 1) x - bernoulli (n + 1) (&0) =
         sum(0..n) (\k. &(binom(n + 1,k)) * bernoulli k (&0) *
                        x pow ((n + 1) - k))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [BERNOULLI_EXPANSION] THEN
  REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; LE_0] THEN
  REWRITE_TAC[BINOM_REFL; SUB_REFL; real_pow] THEN REAL_ARITH_TAC);;

let NUMSEG_EQ_INSERT_LT = prove
 (`!n. 0..n = n INSERT {k | k < n}`,
  REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC);;

let PRIME_MUL_BERNOULLI_EQ = prove
 (`!p n. ~(p = 0)
         ==> &p * bernoulli n (&0) =
             sum(0..p-1) (\a. &a pow n) -
             sum {k | k < n}
                 (\k. &(binom(n,k)) * (&p * bernoulli k (&0)) *
                      &p pow (n - k) / &(n - k + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `p - 1`] SUM_OF_POWERS) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ADD; SUB_ADD; LE_1] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[BERNOULLI_SUB_NUMBER] THEN
  REWRITE_TAC[NUMSEG_EQ_INSERT_LT] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REWRITE_TAC[BINOM_PENULT; GSYM ADD1; ARITH_RULE `SUC n - n = 1`;
              REAL_POW_1] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  MATCH_MP_TAC(REAL_FIELD
   `s = (&n + &1) * t
    ==> p * b = ((&n + &1) * b * p + s) / (&n + &1) - t`) THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[ADD1; BINOM_TOP_STEP_REAL] THEN
  ASM_SIMP_TAC[ARITH_RULE `(k:num) < n ==> ~(k = n + 1)`] THEN
  SUBGOAL_THEN `(n + 1) - k = SUC(n - k)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUB; LT_IMP_LE;
               real_pow] THEN
  SUBGOAL_THEN `~(&n + &1 - &k = &0:real)` MP_TAC THENL
   [UNDISCH_TAC `k:num < n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let PINTEGRAL_PRIME_MUL_BERNOULLI = prove
 (`!p n. prime p ==> pintegral p (&p * bernoulli n (&0))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`p:num`; `n:num`] PRIME_MUL_BERNOULLI_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC PINTEGRAL_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC PINTEGRAL_INTEGER THEN MATCH_MP_TAC INTEGER_SUM THEN
    SIMP_TAC[INTEGER_CLOSED];
    MATCH_MP_TAC PINTEGRAL_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PINTEGRAL_MUL THEN
    SIMP_TAC[PINTEGRAL_INTEGER; INTEGER_CLOSED] THEN
    MATCH_MP_TAC PINTEGRAL_MUL THEN
    ASM_SIMP_TAC[PINTEGRAL_POW_DIV]]);;

let INTEGER_PRIMORIAL_MUL_LEMMA = prove
 (`!n d x. ~(d = 0) /\ integer(&d * x) /\
           (!p. prime p /\ p divides d ==> p <= n) /\
           (!p. prime p ==> pintegral p (&p * x))
           ==> integer(&(primorial n) * x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integer]) THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:num`) THEN
  SUBGOAL_THEN `abs x = &z / &d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    UNDISCH_TAC `~(d = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INTEGER_ABS] THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c:real`; REAL_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[INTEGER_DIV] THEN
  GEN_REWRITE_TAC I [PRIMEPOW_DIVISORS_DIVIDES] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `k:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o MATCH_MP
   (MESON[num_CASES] `~(k = 0) ==> ?j. k = SUC j`)) THEN
  SUBGOAL_THEN `q divides d:num` ASSUME_TAC THENL
   [TRANS_TAC DIVIDES_TRANS `q EXP (SUC j)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXP] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_DIVIDES_PRIMORIAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[pintegral] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INTEGER_ABS]) THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_ARITH `a * b * c / e = (a * b * c) / e:real`;
              REAL_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[INTEGER_DIV] THEN DISCH_TAC THEN
  MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `m:num` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `q * q EXP j divides q * m * z` MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
      TRANS_TAC DIVIDES_TRANS `d:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `d divides m * q * z:num` THEN
      REWRITE_TAC[MULT_AC];
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; PRIME_IMP_NZ]];
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[COPRIME_REXP]]);;

let INTEGER_PRIMORIAL_MUL_BERNOULLI = prove
 (`!i k. i <= k ==> integer(&(primorial(k + 1)) * bernoulli i (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_PRIMORIAL_MUL_LEMMA THEN
  EXISTS_TAC `FACT(i + 1)` THEN
  SIMP_TAC[FACT_NZ; INTEGER_FACT_MUL_BERNOULLI;
           PINTEGRAL_PRIME_MUL_BERNOULLI] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` DIVIDES_FACT_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i + 1`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values of Bernoulli polynomials at rational points, scaled to integers.   *)
(* ------------------------------------------------------------------------- *)

let BERNOULLI_SCALED_EXPANSION = prove
 (`!k m x. ~(m = &0)
           ==> m pow k * bernoulli k (x / m) =
               sum(0..k) (\i. &(binom(k,i)) * bernoulli i (&0) *
                              x pow (k - i) * m pow i)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [BERNOULLI_EXPANSION] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(m:real) pow k = m pow (k - i) * m pow i` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `~(m pow (k - i) = &0:real)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_EQ_0]; CONV_TAC REAL_FIELD]);;

let INTEGER_PRIMORIAL_MUL_POW_MUL_BERNOULLI = prove
 (`!k m x. ~(m = 0) /\ integer x
           ==> integer(&(primorial(k + 1)) * &m pow k *
                       bernoulli k (x / &m))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BERNOULLI_SCALED_EXPANSION; REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC INTEGER_SUM THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&(primorial(k + 1)) * &(binom(k,i)) * bernoulli i (&0) *
    x pow (k - i) * &m pow i =
    &(binom(k,i)) * (&(primorial(k + 1)) * bernoulli i (&0)) *
    x pow (k - i) * &m pow i`
  SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[INTEGER_CLOSED]
   `integer a /\ integer b /\ integer c /\ integer d
    ==> integer(a * b * c * d)`) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_PRIMORIAL_MUL_BERNOULLI]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial with integer coefficients at x + h, to first order in h.     *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGER_CLOSED_TAC =
  REPEAT(FIRST
   [MATCH_MP_TAC INTEGER_ADD; MATCH_MP_TAC INTEGER_SUB;
    MATCH_MP_TAC INTEGER_MUL; MATCH_MP_TAC INTEGER_POW;
    GEN_REWRITE_TAC I [INTEGER_NEG]; CONJ_TAC]) THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED];;

let INTEGER_POW_ADD_SECOND_ORDER = prove
 (`!x h j. integer x /\ integer h
           ==> ?z. integer z /\
                   (x + h) pow (j + 1) =
                   x pow (j + 1) + &(j + 1) * x pow j * h + h pow 2 * z`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `&0:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x * z + &(j + 1) * x pow j + h * z:real` THEN
    CONJ_TAC THENL [REAL_INTEGER_CLOSED_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `SUC j + 1 = SUC(j + 1)`] THEN
    GEN_REWRITE_TAC LAND_CONV [real_pow] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; real_pow; REAL_POW_ADD; REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

let INTEGER_POLYNOMIAL_SECOND_ORDER = prove
 (`!c x h n. (!i. i <= n ==> integer(c i)) /\ integer x /\ integer h
             ==> ?z. integer z /\
                     sum(0..n) (\i. c i * (x + h) pow ((n - i) + 1)) -
                     sum(0..n) (\i. c i * x pow ((n - i) + 1)) =
                     h * sum(0..n) (\i. c i * &((n - i) + 1) *
                                        x pow (n - i)) +
                     h pow 2 * z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?z. i <= n
            ==> integer z /\
                c i * (x + h) pow ((n - i) + 1) -
                c i * x pow ((n - i) + 1) =
                h * c i * &((n - i) + 1) * x pow (n - i) +
                h pow 2 * z`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(SPECL [`x:real`; `h:real`; `n - i:num`]
      INTEGER_POW_ADD_SECOND_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(c:num->real) i * z` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `w:num->real` THEN DISCH_TAC THEN
  EXISTS_TAC `sum(0..n) w` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[IN_NUMSEG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_SUB_NUMSEG; GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Power sums along an arithmetic progression.                               *)
(* ------------------------------------------------------------------------- *)

let BERNOULLI_SUB_NUMBER_SCALED = prove
 (`!n m x. ~(m = &0)
           ==> m pow (n + 1) *
               (bernoulli (n + 1) (x / m) - bernoulli (n + 1) (&0)) =
               sum(0..n) (\k. &(binom(n + 1,k)) * bernoulli k (&0) *
                              x pow ((n - k) + 1) * m pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BERNOULLI_SUB_NUMBER] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(n + 1) - k = (n - k) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m:real) pow (n + 1) = m pow ((n - k) + 1) * m pow k`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `~(m pow ((n - k) + 1) = &0:real)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_EQ_0]; CONV_TAC REAL_FIELD]);;

let BERNOULLI_PROGRESSION_STEP = prove
 (`!n m t. ~(m = &0)
           ==> m pow n * (bernoulli n ((t + m) / m) - bernoulli n (t / m)) =
               &n * m * t pow (n - 1)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_FIELD `~(m = &0) ==> (t + m) / m = t / m + &1`] THEN
  REWRITE_TAC[BERNOULLI_SUB_ADD1] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m:real) pow n = m * m pow (n - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `~(m pow (n - 1) = &0:real)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_EQ_0]; CONV_TAC REAL_FIELD]);;

let BERNOULLI_PROGRESSION_SUM = prove
 (`!n m a u.
        ~(m = &0)
        ==> m pow n * (bernoulli n ((a + &u * m) / m) - bernoulli n (a / m)) =
            &n * m * sum {i | i < u} (\i. (a + &i * m) pow (n - 1))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT] THENL
   [REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:real`; `a + &u * m:real`]
    BERNOULLI_PROGRESSION_STEP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  REWRITE_TAC[REAL_ARITH `a + (u + &1) * m = (a + u * m) + m:real`] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  SPEC_TAC(`sum {i | i < u} (\i. (a + &i * m) pow (n - 1))`,`s:real`) THEN
  GEN_TAC THEN REAL_ARITH_TAC);;

let BERNOULLI_PROGRESSION_SECOND_ORDER = prove
 (`!N n a u.
        ~(N = 0)
        ==> ?z. integer z /\
                &(primorial(n + 1)) * &(n + 1) *
                sum {i | i < u} (\i. (&a + &i * &N) pow n) -
                &(n + 1) *
                (&(primorial(n + 1)) * &N pow n * bernoulli n (&a / &N)) *
                &u =
                &u pow 2 * z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `c = \i. &(binom(n + 1,i)) *
            (&(primorial(n + 1)) * bernoulli i (&0)) * &N pow i` THEN
  SUBGOAL_THEN `!i:num. i <= n ==> integer(c i)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[INTEGER_CLOSED]
     `integer x /\ integer y /\ integer z ==> integer(x * y * z)`) THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_PRIMORIAL_MUL_BERNOULLI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. sum(0..n) (\i. c i * t pow ((n - i) + 1)) =
        &(primorial(n + 1)) * &N pow (n + 1) *
        (bernoulli (n + 1) (t / &N) - bernoulli (n + 1) (&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[BERNOULLI_SUB_NUMBER_SCALED; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(0..n) (\i. c i * &((n - i) + 1) * &a pow (n - i)) =
    &(n + 1) * &(primorial(n + 1)) * &N pow n * bernoulli n (&a / &N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BERNOULLI_SCALED_EXPANSION; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[BINOM_TOP_STEP_REAL] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= n ==> ~(i = n + 1)`] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUB] THEN
    SUBGOAL_THEN `~(&n + &1 - &i = &0:real)` MP_TAC THENL
     [UNDISCH_TAC `i:num <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      REAL_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->real`; `&a:real`; `&u * &N:real`; `n:num`]
    INTEGER_POLYNOMIAL_SECOND_ORDER) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&N * z:real` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  MP_TAC(SPECL [`n + 1`; `&N:real`; `&a:real`; `u:num`]
    BERNOULLI_PROGRESSION_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SPEC_TAC(`sum {i | i < u} (\i. (&a + &i * &N) pow n)`,`s:real`) THEN
  GEN_TAC THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Sizes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BERNOULLI_NUMBER_ABS_LE_FACT = prove
 (`!n. abs(bernoulli n (&0)) <= &(FACT n)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[bernoulli; FACT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` BERNOULLI_NUMBER_ALT) THEN
  ASM_SIMP_TAC[SUM_CLAUSES_RIGHT; LE_1; LE_0] THEN
  REWRITE_TAC[GSYM ADD1; BINOM_PENULT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&(SUC n) * abs(bernoulli n (&0)) <= &(SUC n) * &(FACT n)`
  MP_TAC THENL
   [ALL_TAC;
    SIMP_TAC[REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; LT_0]] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(0..n-1) (\k. &(binom(SUC n,k)) * &(FACT k))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `&(SUC n) * abs(bernoulli n (&0)) =
      abs(sum(0..n-1) (\k. &(binom(SUC n,k)) * bernoulli k (&0)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
       `s + c * b = &0 ==> s = --(c * b:real)`)) THEN
      REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> &(binom(SUC n,k)) * &(FACT k) =
            &(FACT(SUC n)) / &(FACT(SUC n - k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`SUC n - k`; `k:num`] BINOM_FACT) THEN
    ASM_SIMP_TAC[ARITH_RULE `k <= n ==> (SUC n - k) + k = SUC n`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    MP_TAC(SPEC `SUC n - k` FACT_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m < n
        ==> sum(0..m) (\k. &(binom(SUC n,k)) * &(FACT k)) <=
            &(FACT(SUC n)) / &(FACT(n - m))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN
      REWRITE_TAC[SUM_SING_NUMSEG; binom; FACT; SUB_0; REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      SIMP_TAC[REAL_FIELD `~(f = &0) ==> (s * f) / f = s`; REAL_OF_NUM_EQ;
               FACT_NZ] THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[ARITH_RULE `SUC m < n ==> SUC m <= n`] THEN
      REWRITE_TAC[ARITH_RULE `SUC n - SUC m = n - m`] THEN
      MATCH_MP_TAC(REAL_ARITH
       `s <= x /\ x + x <= y ==> s + x <= y:real`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `n - m = SUC(n - SUC m)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `&(FACT(SUC(n - SUC m))) = &(SUC(n - SUC m)) * &(FACT(n - SUC m)):real`
      SUBST1_TAC THENL [REWRITE_TAC[FACT; REAL_OF_NUM_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `&0:real < &(FACT(SUC n)) /\ &0:real < &(FACT(n - SUC m)) /\
        &2:real <= &(SUC(n - SUC m))`
      MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; FACT_LT] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SPEC_TAC(`&(FACT(n - SUC m)):real`,`f:real`) THEN
      SPEC_TAC(`&(SUC(n - SUC m)):real`,`r:real`) THEN
      SPEC_TAC(`&(FACT(SUC n)):real`,`g:real`) THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `g / (r * f) + g / (r * f) = (&2 / r) * (g / f)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < f:real` THEN UNDISCH_TAC `&2 <= r:real` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&2 <= r ==> &0 < r:real`] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `n - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> n - (n - 1) = 1`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_DIV_1; FACT; GSYM REAL_OF_NUM_MUL]]);;

let BERNOULLI_ABS_LE_FACT = prove
 (`!n x. &0 <= x /\ x <= &1 ==> abs(bernoulli n x) <= &(FACT(n + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:real`] BERNOULLI_BOUND) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c:real`) THEN
  REWRITE_TAC[GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&(FACT(2 * n DIV 2)):real` THEN
    REWRITE_TAC[BERNOULLI_NUMBER_ABS_LE_FACT; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC FACT_MONO THEN ARITH_TAC]);;
