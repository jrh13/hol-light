(* ========================================================================= *)
(* Dedekind sums.                                                            *)
(*                                                                           *)
(*   dedekind_saw x     the sawtooth function ((x)): frac x - 1 / 2, and 0   *)
(*                      at the integers.                                     *)
(*   dedekind_sum h k   the Dedekind sum s(h,k), the sum over r < k of       *)
(*                      ((r / k)) ((h r / k)), for an integer h and a        *)
(*                      natural number k (it is 0 for k = 0 and k = 1).      *)
(*                                                                           *)
(* Results, in the order of the file:                                        *)
(*   DEDEKIND_SAW_INT, DEDEKIND_SAW_ADD_INT, DEDEKIND_SAW_NEG,               *)
(*   REAL_ABS_DEDEKIND_SAW_LT_HALF, DEDEKIND_SAW_NUM_DIV: the sawtooth is 0  *)
(*     at the integers, has period 1, is odd and less than 1 / 2 in absolute *)
(*     value, and ((r / k)) = r / k - 1 / 2 for 0 < r < k.                   *)
(*   DEDEKIND_SUM_NEG, DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_CONG,              *)
(*   DEDEKIND_SUM_REM: s(-h,k) = -s(h,k), and s(h,k) depends only on h       *)
(*     modulo k.                                                             *)
(*   DEDEKIND_SUM_INVERSE_EQ, DEDEKIND_SUM_INVERSE, DEDEKIND_SUM_EQ_0:       *)
(*     s(h',k) = s(h,k) if h h' == 1 (mod k), hence s(h,k) = 0 if            *)
(*     h^2 == -1 (mod k).                                                    *)
(*   DEDEKIND_SUM_1_LEFT: s(1,k) = (k - 1) (k - 2) / (12 k).                 *)
(*   DEDEKIND_SUM_6K_FLOOR, DEDEKIND_SUM_6K_INTEGER: 6 k s(h,k) in terms of  *)
(*     the sum of the r [h r / k]; it is an integer.                         *)
(*   DEDEKIND_SUM_RECIPROCITY, DEDEKIND_SUM_RECIPROCITY_ALT: Dedekind's      *)
(*     reciprocity law, for coprime h, k > 0,                                *)
(*       s(h,k) + s(k,h) = (h / k + k / h + 1 / (h k)) / 12 - 1 / 4,         *)
(*     that is, 12 h k (s(h,k) + s(k,h)) = h^2 + k^2 - 3 h k + 1.            *)
(*   DEDEKIND_SUM_2_LEFT: s(2,k) = (k - 1) (k - 5) / (24 k) for odd k;       *)
(*     DEDEKIND_SUM_1_2, ..., DEDEKIND_SUM_3_5: some values.                 *)
(*   DEDEKIND_SUM_12K_MOD_3, DEDEKIND_SUM_12K_DIVISIBLE_3,                   *)
(*   DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME, DEDEKIND_SUM_12HK_MOD,            *)
(*   DEDEKIND_SUM_2GK_INTEGER: for every integer h and k > 0,                *)
(*     12 k s(h,k) == h (k^2 - 1) (mod 3), so it is divisible by 3 iff 3     *)
(*     does not divide k or 3 divides h (for h coprime to k: iff 3 does not  *)
(*     divide k); with g = gcd(3,k), 12 h k s(h,k) == h^2 + 1 (mod g k) for  *)
(*     h coprime to k, and 2 g k s(h,k) is an integer (Apostol, Modular      *)
(*     Functions and Dirichlet Series in Number Theory, Theorem 3.8).        *)
(*   DEDEKIND_SUM_JACOBI_MOD_8, DEDEKIND_SUM_INT_JACOBI_MOD_8: for odd k and *)
(*     h coprime to k, 12 k s(h,k) == k + 1 - 2 (h/k) (mod 8) with the       *)
(*     Jacobi symbol (h/k), which is jacobi(h,k) for a natural number h and  *)
(*     int_jacobi(h,k) for an integer h.                                     *)
(*   RADEMACHER_PHI_STEP, RADEMACHER_PHI_BASE, RADEMACHER_PHI_INDUCT:        *)
(*     Rademacher's function is Phi = (a + d) / c - 12 s(d,c) for integers   *)
(*     a, b, c, d with a d - b c = 1 and c > 0. If d = q c - r with          *)
(*     0 < r < c, then the matrix with the rows (q a - b, a) and (r, c) has  *)
(*     determinant 1 and Phi(a,b,c,d) = Phi(q a - b,a,r,c) + q - 3; for      *)
(*     c = 1, Phi = a + d. Every such matrix is reached from c = 1 by these  *)
(*     steps, which gives an induction principle.                            *)
(*   RADEMACHER_PHI_INTEGER, RADEMACHER_PHI_CONG_3, RADEMACHER_PHI_CONG_4,   *)
(*   RADEMACHER_PHI_CONG_8: Phi is an integer; with                          *)
(*     N = (a + d) c - b d (c^2 - 1), Phi == N (mod 3); modulo 4, Phi is     *)
(*     congruent to N + 3 - 3 c for odd c and to N + 3 d - 3 c d for even c; *)
(*     and Phi == N + 3 - 3 c + 2 - 2 (d/c) (mod 8) for odd c, with the      *)
(*     Jacobi symbol (d/c) = int_jacobi(d,c).                                *)
(*   RADEMACHER_PHI_LEVEL_CONGRUENCE: if a d == 1 (mod l c), then 12 times   *)
(*     (a + d) (1 - l) / (12 l c) + s(d,c) - s(d,l c) is an integer multiple *)
(*     of gcd(l - 1,12).                                                     *)
(*                                                                           *)
(* Method. The reciprocity law is proved by counting lattice points: by      *)
(* DEDEKIND_SUM_6K_FLOOR both Dedekind sums are sums of r [h r / k] and of r *)
(* [k r / h], these are related by exchanging the order of summation over    *)
(* the points below the line from (0,0) to (k,h) (DEDEKIND_SUM_SWAP_COUNT),  *)
(* and the first two moments of the [k j / h] are obtained from the fact     *)
(* that multiplication by k permutes the residues modulo h                   *)
(* (DEDEKIND_SUM_FLOOR_MOMENTS). The congruence modulo 8 follows from the    *)
(* reciprocity laws of the Dedekind sums and of the Jacobi symbol by         *)
(* induction on k, the congruences for Rademacher's function modulo 3 and 4  *)
(* by induction on c with the step formula, and the one modulo 8 from the    *)
(* congruence with the Jacobi symbol. In these proofs an identity between    *)
(* polynomials is needed modulo 8, 3 or 4; it is verified by the tactic      *)
(* INT_CONG_RESIDUE_TAC, which runs through the residues of the variables.   *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/jacobi.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The sawtooth function.                                                    *)
(* ------------------------------------------------------------------------- *)

let dedekind_saw = new_definition
 `dedekind_saw x = if frac x = &0 then &0 else frac x - &1 / &2`;;

let DEDEKIND_SAW_OF_FRAC_EQ_0 = prove
 (`!x. frac x = &0 ==> dedekind_saw x = &0`,
  SIMP_TAC[dedekind_saw]);;

let DEDEKIND_SAW_OF_FRAC_NE_0 = prove
 (`!x. ~(frac x = &0) ==> dedekind_saw x = frac x - &1 / &2`,
  SIMP_TAC[dedekind_saw]);;

let DEDEKIND_SAW_INT = prove
 (`!n. dedekind_saw(real_of_int n) = &0`,
  SIMP_TAC[dedekind_saw; REAL_FRAC_ZERO; INTEGER_REAL_OF_INT]);;

let DEDEKIND_SAW_NUM = prove
 (`!n. dedekind_saw(&n) = &0`,
  REWRITE_TAC[dedekind_saw; FRAC_NUM]);;

let DEDEKIND_SAW_0 = prove
 (`dedekind_saw(&0) = &0`,
  REWRITE_TAC[DEDEKIND_SAW_NUM]);;

let DEDEKIND_SAW_1 = prove
 (`dedekind_saw(&1) = &0`,
  REWRITE_TAC[DEDEKIND_SAW_NUM]);;

let DEDEKIND_SAW_ADD_INT = prove
 (`!x n. dedekind_saw(x + real_of_int n) = dedekind_saw x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dedekind_saw] THEN
  SUBGOAL_THEN `frac(x + real_of_int n) = frac x` SUBST1_TAC THEN
  REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM FRAC_UNIQUE] THEN
  REWRITE_TAC[FRAC_FLOOR; REAL_ARITH `(x + n) - (x - f):real = f + n`] THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN
  SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN REAL_ARITH_TAC);;

let DEDEKIND_SAW_INT_ADD = prove
 (`!n x. dedekind_saw(real_of_int n + x) = dedekind_saw x`,
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN REWRITE_TAC[DEDEKIND_SAW_ADD_INT]);;

let DEDEKIND_SAW_ADD_NUM = prove
 (`!x n. dedekind_saw(x + &n) = dedekind_saw x`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:real`; `&n:int`] DEDEKIND_SAW_ADD_INT) THEN
  REWRITE_TAC[int_of_num_th]);;

let DEDEKIND_SAW_NUM_ADD = prove
 (`!n x. dedekind_saw(&n + x) = dedekind_saw x`,
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN REWRITE_TAC[DEDEKIND_SAW_ADD_NUM]);;

let DEDEKIND_SAW_NEG = prove
 (`!x. dedekind_saw(--x) = --dedekind_saw x`,
  GEN_TAC THEN REWRITE_TAC[dedekind_saw; REAL_FRAC_EQ_0; INTEGER_NEG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_NEG_0; FRAC_NEG] THEN
  REAL_ARITH_TAC);;

let REAL_ABS_DEDEKIND_SAW_LT_HALF = prove
 (`!x. abs(dedekind_saw x) < &1 / &2`,
  GEN_TAC THEN REWRITE_TAC[dedekind_saw] THEN COND_CASES_TAC THEN
  POP_ASSUM MP_TAC THEN MP_TAC(SPEC `x:real` FLOOR_FRAC) THEN
  REAL_ARITH_TAC);;

let DEDEKIND_SAW_HALF = prove
 (`dedekind_saw(&1 / &2) = &0`,
  SUBGOAL_THEN `frac(&1 / &2) = &1 / &2`
   (fun th -> REWRITE_TAC[dedekind_saw; th]) THENL
   [REWRITE_TAC[REAL_FRAC_EQ] THEN REAL_ARITH_TAC;
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let DEDEKIND_SAW_NUM_DIV = prove
 (`!r k. 0 < r /\ r < k ==> dedekind_saw(&r / &k) = &r / &k - &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &k:real` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &r / &k:real /\ &r / &k:real < &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `frac(&r / &k) = &r / &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_FRAC_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[dedekind_saw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Dedekind sum: values at 0 and 1, oddness and periodicity in h, and    *)
(* the sum over 1 <= r <= k - 1.                                             *)
(* ------------------------------------------------------------------------- *)

let dedekind_sum = new_definition
 `dedekind_sum (h:int) (k:num) =
    sum {r | r < k}
        (\r. dedekind_saw(&r / &k) * dedekind_saw(real_of_int h * &r / &k))`;;

let DEDEKIND_SUM_0_RIGHT = prove
 (`!h. dedekind_sum h 0 = &0`,
  REWRITE_TAC[dedekind_sum; LT; EMPTY_GSPEC; SUM_CLAUSES]);;

let DEDEKIND_SUM_1_RIGHT = prove
 (`!h. dedekind_sum h 1 = &0`,
  REWRITE_TAC[dedekind_sum; ARITH_RULE `r < 1 <=> r = 0`; SING_GSPEC;
              SUM_SING; REAL_MUL_RZERO; real_div; REAL_MUL_LZERO;
              DEDEKIND_SAW_0]);;

let DEDEKIND_SUM_0_LEFT = prove
 (`!k. dedekind_sum (&0) k = &0`,
  REWRITE_TAC[dedekind_sum; int_of_num_th; REAL_MUL_LZERO; real_div;
              DEDEKIND_SAW_0; REAL_MUL_RZERO; SUM_0]);;

let DEDEKIND_SUM_NEG = prove
 (`!h k. dedekind_sum (--h) k = --dedekind_sum h k`,
  REWRITE_TAC[dedekind_sum; int_neg_th; real_div; REAL_MUL_LNEG;
              DEDEKIND_SAW_NEG; REAL_MUL_RNEG; SUM_NEG]);;

let DEDEKIND_SUM_ADD_MUL = prove
 (`!h m k. dedekind_sum (h + m * &k) k = dedekind_sum h k`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k = 0` THEN
  ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT] THEN
  REWRITE_TAC[dedekind_sum] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `real_of_int(h + m * &k) * &r / &k =
    real_of_int h * &r / &k + real_of_int(m * &r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(k = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[DEDEKIND_SAW_ADD_INT]]);;

let DEDEKIND_SUM_CONG = prove
 (`!h h' k. (h == h') (mod &k) ==> dedekind_sum h k = dedekind_sum h' k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (SUBST1_TAC o MATCH_MP
   (INT_ARITH `h - h':int = k * m ==> h = h' + m * k`))) THEN
  REWRITE_TAC[DEDEKIND_SUM_ADD_MUL]);;

let DEDEKIND_SUM_REM = prove
 (`!h k. dedekind_sum (h rem &k) k = dedekind_sum h k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DEDEKIND_SUM_CONG THEN
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let DEDEKIND_SUM_EQ_SUM_NUMSEG = prove
 (`!h k. dedekind_sum h k =
         sum(1..k-1) (\r. (&r / &k - &1 / &2) *
                          dedekind_saw(real_of_int h * &r / &k))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[dedekind_sum] THEN
  SUBGOAL_THEN `{r | r < k} = 0..k-1` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN BETA_TAC THEN
  REWRITE_TAC[REAL_MUL_RZERO; DEDEKIND_SAW_0; REAL_MUL_LZERO; REAL_ADD_LID;
              REAL_ARITH `&0 / x = &0`] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DEDEKIND_SAW_NUM_DIV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inverse law: s(h',k) = s(h,k) if h h' == 1 (mod k), since             *)
(* multiplication by h permutes the residues modulo k. Hence s(h,k) = 0 if   *)
(* h^2 == -1 (mod k).                                                        *)
(* ------------------------------------------------------------------------- *)

let SUM_MUL_MOD_PERMUTE = prove
 (`!f h k. coprime(h,k)
           ==> sum {r | r < k} (\r. f((h * r) MOD k)) = sum {r | r < k} f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `\r. (h * r) MOD k`; `{r:num | r < k}`]
         SUM_INJECTION) THEN
  REWRITE_TAC[o_DEF; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_MULT_LCANCEL THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[CONG]]);;

let DEDEKIND_SAW_DIV_MOD = prove
 (`!m n. dedekind_saw(&m / &n) = dedekind_saw(&(m MOD n) / &n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[MOD_ZERO] THEN
  SUBGOAL_THEN `&m / &n = &(m MOD n) / &n + &(m DIV n)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[DEDEKIND_SAW_ADD_NUM]]);;

let DEDEKIND_SUM_NUM_MOD = prove
 (`!h k. dedekind_sum (&h) k =
         sum {r | r < k}
             (\r. dedekind_saw(&r / &k) *
                  dedekind_saw(&((h * r) MOD k) / &k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dedekind_sum; int_of_num_th] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM DEDEKIND_SAW_DIV_MOD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_MUL_ASSOC]);;

let DEDEKIND_SUM_INVERSE_EQ = prove
 (`!h h' k. (h * h' == 1) (mod k)
           ==> dedekind_sum (&h') k = dedekind_sum (&h) k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THEN
  ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT] THEN
  SUBGOAL_THEN `coprime(h:num,k)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h * h':num`; `1`; `k:num`] CONG_COPRIME) THEN
    ASM_REWRITE_TAC[COPRIME_1; COPRIME_RMUL] THEN MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_NUM_MOD] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
    [GSYM(MATCH_MP SUM_MUL_MOD_PERMUTE th)]) THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `(h' * (h * t) MOD k) MOD k = t` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MULT_RMOD] THEN ASM_SIMP_TAC[GEN_ALL CONG_MOD_LT] THEN
    SUBGOAL_THEN `((h * h') * t == 1 * t) (mod k)` MP_TAC THENL
     [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[CONG_REFL];
      REWRITE_TAC[MULT_CLAUSES; MULT_AC]];
    REWRITE_TAC[REAL_MUL_SYM]]);;

let DEDEKIND_SUM_INVERSE = prove
 (`!h h' k. (h * h' == &1) (mod &k)
            ==> dedekind_sum h' k = dedekind_sum h k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THEN
  ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT] THEN
  MP_TAC(SPECL [`h:int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  MP_TAC(SPECL [`h':int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `n':num`) THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPECL [`n:num`; `n':num`; `k:num`] DEDEKIND_SUM_INVERSE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h h' a a' n:int.
          (h * h' == &1) (mod n) /\ (a == h) (mod n) /\ (a' == h') (mod n)
          ==> (a * a' == &1) (mod n)`) THEN
    MAP_EVERY EXISTS_TAC [`h:int`; `h':int`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    MATCH_MP_TAC DEDEKIND_SUM_CONG THEN ASM_REWRITE_TAC[]]);;

let DEDEKIND_SUM_EQ_0 = prove
 (`!h k. (h pow 2 == -- &1) (mod &k) ==> dedekind_sum h k = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:int`; `--h:int`; `k:num`] DEDEKIND_SUM_INVERSE) THEN
  ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`&k:int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[DEDEKIND_SUM_NEG] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The values s(k - 1,k) = -s(1,k) and s(1,k) = (k - 1) (k - 2) / (12 k).    *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SUM_NUM_SUB_1 = prove
 (`!k. dedekind_sum (&k - &1) k = --dedekind_sum (&1) k`,
  GEN_TAC THEN SUBST1_TAC(INT_ARITH `&k - &1:int = --(&1) + &1 * &k`) THEN
  REWRITE_TAC[DEDEKIND_SUM_ADD_MUL; DEDEKIND_SUM_NEG]);;

let DEDEKIND_SUM_1_LEFT = prove
 (`!k. dedekind_sum (&1) k = (&k - &1) * (&k - &2) / (&12 * &k)`,
  GEN_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT; REAL_MUL_RZERO; real_div;
                    REAL_INV_0];
    ALL_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_EQ_SUM_NUMSEG; int_of_num_th; REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `sum(1..k-1) (\r. (&r / &k - &1 / &2) * dedekind_saw(&r / &k)) =
    sum(1..k-1) (\r. (&r / &k - &1 / &2) * (&r / &k - &1 / &2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DEDEKIND_SAW_NUM_DIV THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. sum(1..n) (\r. (&r / &k - &1 / &2) * (&r / &k - &1 / &2)) =
        &n * (&n + &1) * (&2 * &n + &1) / (&6 * &k * &k) -
        &n * (&n + &1) / (&2 * &k) + &n / &4`
  (fun th -> REWRITE_TAC[th]) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN UNDISCH_TAC `~(k = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1] THEN UNDISCH_TAC `~(k = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Dedekind sum as a sum of r [h r / k]: 6 k s(h,k) is an integer.       *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SAW_SUM_MUL = prove
 (`!h k. sum(1..k-1) (\r. dedekind_saw(&h * &r / &k)) = &0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x:real = --x ==> x = &0`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM SUM_NEG] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\r:num. k - r`; `\r:num. k - r`] THEN
  REWRITE_TAC[IN_NUMSEG] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  BETA_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&h * &(k - x) / &k = --(&h * &x / &k) + &h` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB;
                 ARITH_RULE `x <= k - 1 ==> x <= k`] THEN
    UNDISCH_TAC `~(k = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[DEDEKIND_SAW_ADD_NUM; DEDEKIND_SAW_NEG; REAL_NEG_NEG]]);;

let DEDEKIND_SAW_MUL_NUM_DIV = prove
 (`!h r k. ~(k = 0)
           ==> dedekind_saw(&h * &r / &k) =
               &h * &r / &k - &((h * r) DIV k) - &1 / &2 +
               (if (h * r) MOD k = 0 then &1 / &2 else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&h * &r = &((h * r) DIV k) * &k + &((h * r) MOD k):real`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[DIVISION];
    ALL_TAC] THEN
  SUBGOAL_THEN `&h * &r / &k = &((h * r) MOD k) / &k + &((h * r) DIV k)`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(k = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[DEDEKIND_SAW_ADD_NUM] THEN
  ASM_CASES_TAC `(h * r) MOD k = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[real_div; REAL_MUL_LZERO; DEDEKIND_SAW_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(h * r) MOD k`; `k:num`] DEDEKIND_SAW_NUM_DIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let DEDEKIND_SUM_6K_FLOOR = prove
 (`!h k. ~(k = 0)
         ==> &6 * &k * dedekind_sum (&h) k =
             &h * (&k - &1) * (&2 * &k - &1) -
             &6 * sum(1..k-1) (\i. &i * &((h * i) DIV k)) -
             &3 * sum(1..k-1) (\i. &i) +
             &3 * sum(1..k-1) (\i. if (h * i) MOD k = 0 then &i else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. sum(1..n) (\r. &6 * &h * &r * &r / &k) =
        &h * &n * (&n + &1) * (&2 * &n + &1) / &k`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC]] THEN
    UNDISCH_TAC `~(k = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&h * (&k - &1) * (&2 * &k - &1) =
    sum(1..k-1) (\r. &6 * &h * &r * &r / &k)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1] THEN
    UNDISCH_TAC `~(k = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_EQ_SUM_NUMSEG; int_of_num_th] THEN
  MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SAW_SUM_MUL) THEN
  MATCH_MP_TAC(REAL_RING
   `x:real = y - &3 * &k * s ==> s = &0 ==> x = y`) THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_SUB_NUMSEG; GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  BETA_TAC THEN ASM_SIMP_TAC[DEDEKIND_SAW_MUL_NUM_DIV] THEN
  COND_CASES_TAC THEN
  UNDISCH_TAC `~(k = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;

let DEDEKIND_SUM_6K_INTEGER = prove
 (`!h k. 0 < k ==> ?z. real_of_int z = &6 * &k * dedekind_sum (&h) k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DEDEKIND_SUM_6K_FLOOR; LE_1] THEN
  EXISTS_TAC
   `&(h * (k - 1) * (2 * k - 1)) -
    &6 * &(nsum(1..k-1) (\i. i * (h * i) DIV k)) -
    &3 * &(nsum(1..k-1) (\i. i)) +
    &3 * &(nsum(1..k-1) (\i. if (h * i) MOD k = 0 then i else 0)):int` THEN
  REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th;
              REAL_OF_NUM_SUM_NUMSEG] THEN
  BETA_TAC THEN REWRITE_TAC[COND_RAND] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUB; LE_1;
               ARITH_RULE `0 < k ==> 1 <= 2 * k`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity law, by the lattice point count for the floor sums.       *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SUM_SWAP_COUNT = prove
 (`!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> &2 * sum(1..k-1) (\i. &i * &((h * i) DIV k)) =
             (&h - &1) * &k * (&k - &1) -
             sum(1..h-1) (\j. &((k * j) DIV h) * &((k * j) DIV h)) -
             sum(1..h-1) (\j. &((k * j) DIV h))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 0) /\ ~(k = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. sum(1..n) (\i. &i) = &n * (&n + &1) / &2` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..k-1) (\i. &i * &((h * i) DIV k)) =
    sum(1..k-1)
        (\i. sum(1..h-1) (\j. if j <= (h * i) DIV k then &i else &0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    BETA_TAC THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SIMP_TAC[SUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG] THEN
    SUBGOAL_THEN
     `{j | j IN 1..h-1 /\ j <= (h * i) DIV k} = 1..((h * i) DIV k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN `(h * i) DIV k < h` MP_TAC THENL
       [ASM_SIMP_TAC[RDIV_LT_EQ] THEN
        GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
        ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
        ARITH_TAC];
      REWRITE_TAC[CARD_NUMSEG_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SUM_SWAP_NUMSEG] THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(&h - &1) * &k * (&k - &1) = sum(1..h-1) (\j. &k * (&k - &1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_CONST_NUMSEG] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(h = 0) ==> (h - 1 + 1) - 1 = h - 1`] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_SUB_NUMSEG] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  BETA_TAC THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{i | i IN 1..k-1 /\ j <= (h * i) DIV k} = ((k * j) DIV h + 1)..(k-1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN
    ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_RULE `a + 1 <= b <=> a < b`;
                 RDIV_LT_EQ] THEN
    SUBGOAL_THEN `~(k * j = h * i:num)` MP_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `(h:num) divides j` MP_TAC THENL
       [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `k:num` THEN
        ASM_REWRITE_TAC[divides] THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  MP_TAC(ISPECL [`(&):num->real`; `1`; `(k * j) DIV h`; `k - 1`]
    SUM_COMBINE_R) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(k = 0) ==> (q <= k - 1 <=> q < k)`;
                 RDIV_LT_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1] THEN
  CONV_TAC REAL_FIELD);;

let DEDEKIND_SUM_FLOOR_MOMENTS = prove
 (`!h k. 0 < h /\ coprime(h,k)
         ==> &h * sum(1..h-1) (\j. &((k * j) DIV h)) =
             (&k - &1) * sum(1..h-1) (\j. &j) /\
             &h * &h *
             sum(1..h-1) (\j. &((k * j) DIV h) * &((k * j) DIV h)) =
             (&1 - &k * &k) * sum(1..h-1) (\j. &j * &j) +
             &2 * &h * &k * sum(1..h-1) (\i. &i * &((k * i) DIV h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f 0 = &0 ==> sum(1..h-1) (\j. f((k * j) MOD h)) = sum(1..h-1) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:num->real`; `k:num`; `h:num`] SUM_MUL_MOD_PERMUTE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `{r | r < h} = 0..h-1` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; MOD_0; REAL_ADD_LID; ADD_CLAUSES] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. &k * &j = &((k * j) DIV h) * &h + &((k * j) MOD h):real`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[DIVISION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SPEC `sum(1..h-1) (\j. &((k * j) MOD h))` (REAL_ARITH
     `!r. a:real = k * s - r /\ r = s ==> a = (k - &1) * s`)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_SUB_NUMSEG] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      BETA_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o BETA_RULE o SPEC `\j:num. &j:real`) THEN
      REWRITE_TAC[]];
    MATCH_MP_TAC(SPEC `sum(1..h-1) (\j. &((k * j) MOD h) * &((k * j) MOD h))`
     (REAL_ARITH
     `!r. a:real = --(k * k) * s + b + r /\ r = s
          ==> a = (&1 - k * k) * s + b`)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      BETA_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `j:num`) THEN
      CONV_TAC REAL_RING;
      FIRST_ASSUM(MP_TAC o BETA_RULE o SPEC `\j:num. &j * &j:real`) THEN
      REWRITE_TAC[REAL_MUL_LZERO]]]);;

let DEDEKIND_SUM_RECIPROCITY = prove
 (`!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> dedekind_sum (&h) k + dedekind_sum (&k) h =
             (&h / &k + &k / &h + &1 / (&h * &k)) / &12 - &1 / &4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 0) /\ ~(k = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(k:num,h)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. coprime(a,b)
          ==> sum(1..b-1) (\i. if (a * i) MOD b = 0 then &i else &0) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(b:num) divides i` MP_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `a:num` THEN
      ASM_SIMP_TAC[DIVIDES_MOD] THEN ASM_MESON_TAC[COPRIME_SYM];
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. sum(1..n) (\i. &i) = &n * (&n + &1) / &2` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. sum(1..n) (\i. &i * &i) = &n * (&n + &1) * (&2 * &n + &1) / &6`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_6K_FLOOR) THEN
  MP_TAC(SPECL [`k:num`; `h:num`] DEDEKIND_SUM_6K_FLOOR) THEN
  MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_SWAP_COUNT) THEN
  MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_FLOOR_MOMENTS) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1] THEN
  UNDISCH_TAC `~(h = 0)` THEN UNDISCH_TAC `~(k = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD);;

let DEDEKIND_SUM_RECIPROCITY_ALT = prove
 (`!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> &12 * &h * &k * (dedekind_sum (&h) k + dedekind_sum (&k) h) =
             &h pow 2 + &k pow 2 - &3 * &h * &k + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(&h:real = &0) /\ ~(&k:real = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The value s(2,k) for odd k, and some small values.                        *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SUM_2_LEFT = prove
 (`!k. ODD k ==> dedekind_sum (&2) k = (&k - &1) * (&k - &5) / (&24 * &k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `k:num`] DEDEKIND_SUM_RECIPROCITY) THEN
  ASM_REWRITE_TAC[COPRIME_2; ARITH] THEN
  SUBGOAL_THEN `0 < k` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_sum (&k) 2 = &0` SUBST1_TAC THENL
   [UNDISCH_TAC `ODD k` THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    SUBST1_TAC(INT_ARITH `&2 * &m + &1:int = &1 + &m * &2`) THEN
    REWRITE_TAC[DEDEKIND_SUM_ADD_MUL; DEDEKIND_SUM_1_LEFT] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(&k:real = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      CONV_TAC REAL_FIELD]]);;

let DEDEKIND_SUM_1_2 = prove
 (`dedekind_sum (&1) 2 = &0`,
  REWRITE_TAC[DEDEKIND_SUM_1_LEFT] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let DEDEKIND_SUM_1_3 = prove
 (`dedekind_sum (&1) 3 = &1 / &18`,
  REWRITE_TAC[DEDEKIND_SUM_1_LEFT] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let DEDEKIND_SUM_2_5 = prove
 (`dedekind_sum (&2) 5 = &0`,
  SIMP_TAC[DEDEKIND_SUM_2_LEFT; ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let DEDEKIND_SUM_2_7 = prove
 (`dedekind_sum (&2) 7 = &1 / &14`,
  SIMP_TAC[DEDEKIND_SUM_2_LEFT; ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let DEDEKIND_SUM_3_5 = prove
 (`dedekind_sum (&3) 5 = &0`,
  MP_TAC(SPECL [`--(&2):int`; `&1:int`; `5`] DEDEKIND_SUM_ADD_MUL) THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DEDEKIND_SUM_NEG; DEDEKIND_SUM_2_5] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A tactic for congruences between polynomials in integer variables:        *)
(* INT_CONG_RESIDUE_TAC n proves                                             *)
(*   !x1 ... xm:int. (H == h0) (mod &n) ==> (E == e0) (mod &n)               *)
(* for numerals h0 and e0 and polynomials H and E, by running through the    *)
(* residues of x1, ..., xm modulo n (each xi is replaced by &0, ...,         *)
(* &(n - 1) in turn). The hypothesis must contain one of the variables; a    *)
(* congruence that needs no hypothesis can be given the hypothesis           *)
(* (x1 - x1 == &0) (mod &n). The residues are variables k_x1, ..., k_xm,     *)
(* with primes added where needed to keep them apart from the variables of   *)
(* the goal and its assumptions.                                             *)
(* ------------------------------------------------------------------------- *)

let (INT_CONG_RESIDUE_TAC:int->tactic) =
  let CONG_NEG_LEMMA = INTEGER_RULE
    `!n x x':int. (x == x') (mod n) ==> (--x == --x') (mod n)` in
  let CONG_REFL_LEMMA = INTEGER_RULE `!n x:int. (x == x) (mod n)` in
  let CONG_IFF_LEMMA = INTEGER_RULE
    `!n x x':int.
        (x == x') (mod n)
        ==> !y. ((x == y) (mod n) <=> (x' == y) (mod n))` in
  let RESIDUE_LEMMA = prove
   (`!n. ~(n = 0) ==> !x:int. ?k. k < n /\ (x == &k) (mod &n)`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(x rem &n)` THEN
    MP_TAC(SPECL [`x:int`; `&n:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT; INT_CONG_RREM;
                 INT_CONG_REFL]) in
  let cong_parts tm =
    let i = term_match [] `((x:int) == y) (mod (n:int))` tm in
    instantiate i `x:int`,instantiate i `y:int`,instantiate i `n:int` in
  let rec cong_poly nn cths tm =
    try assoc tm cths with Failure _ ->
    match tm with
      Comb(Comb(Const(op,_),l),r)
        when op = "int_add" || op = "int_sub" || op = "int_mul" ->
        let lem = if op = "int_add" then INT_CONG_ADD
                  else if op = "int_sub" then INT_CONG_SUB
                  else INT_CONG_MUL in
        MATCH_MP lem (CONJ (cong_poly nn cths l) (cong_poly nn cths r))
    | Comb(Comb(Const("int_pow",_),l),k) ->
        MATCH_MP (ISPECL [nn; k] INT_CONG_POW) (cong_poly nn cths l)
    | Comb(Const("int_neg",_),l) ->
        MATCH_MP CONG_NEG_LEMMA (cong_poly nn cths l)
    | _ -> ISPECL [nn; tm] CONG_REFL_LEMMA in
  fun n ->
    let nt = mk_small_numeral n in
    let nn = mk_comb(`(&):num->int`,nt) in
    let resth = MP (SPEC nt RESIDUE_LEMMA)
                   (EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(nt,`0`))))) in
    REPEAT GEN_TAC THEN
    fun (asl,w as g) ->
      let vs = filter (fun v -> type_of v = `:int`) (frees w) in
      let ks =
        let rec fresh avoid vs =
          match vs with
            [] -> []
          | v::ovs ->
              let k = variant avoid
                        (mk_var("k_"^fst(dest_var v),`:num`)) in
              k::fresh (k::avoid) ovs in
        fresh (itlist (union o thm_frees o snd) asl (frees w)) vs in
      (MAP_EVERY (fun (v,k) -> X_CHOOSE_THEN k (CONJUNCTS_THEN ASSUME_TAC)
                                 (SPEC v resth)) (zip vs ks) THEN
       (fun (asl,w as g) ->
          let isv v th = try let x,_,_ = cong_parts (concl th) in x = v
                         with Failure _ -> false in
          let cths = map (fun v -> v,find (isv v) (map snd asl)) vs in
          let ant,con = dest_imp w in
          let h,_,_ = cong_parts ant and e,_,_ = cong_parts con in
          let thh = cong_poly nn cths h and the = cong_poly nn cths e in
          REWRITE_TAC[MATCH_MP CONG_IFF_LEMMA thh;
                      MATCH_MP CONG_IFF_LEMMA the] g) THEN
       (fun (asl,w as g) ->
          let lts =
            map (fun k -> mk_comb(mk_comb(`(<):num->num->bool`,k),nt)) ks in
          let rt = list_mk_forall(ks,mk_imp(list_mk_conj lts,w)) in
          let rth = prove(rt,
            REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; GSYM INT_REM_EQ] THEN
            CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
            CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]) in
          (MATCH_MP_TAC rth THEN ASM_REWRITE_TAC[]) g)) g;;

(* ------------------------------------------------------------------------- *)
(* Congruences modulo 3 (Apostol, Theorem 3.8). For k > 0,                   *)
(* 12 k s(h,k) == h (k^2 - 1) (mod 3) by DEDEKIND_SUM_6K_FLOOR. So           *)
(* 12 k s(h,k) is divisible by 3 if and only if 3 does not divide k or 3     *)
(* divides h; with g = gcd(3,k), the reciprocity law gives                   *)
(* 12 h k s(h,k) == h^2 + 1 (mod g k) for h coprime to k; and 2 g k s(h,k)   *)
(* is an integer. Here h is any integer.                                     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SUM_12K_MOD_3 = prove
 (`!h k. 0 < k
         ==> ?t. &12 * &k * dedekind_sum h k =
                 real_of_int h * (&k pow 2 - &1) + &3 * real_of_int t`,
  let lemma1 = prove
   (`!h k. 0 < k
           ==> ?t. &12 * &k * dedekind_sum (&h) k =
                   &h * (&k pow 2 - &1) + &3 * real_of_int t`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_6K_FLOOR) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    EXISTS_TAC
     `&h * (&k - &1) pow 2 -
      &4 * &(nsum(1..k-1) (\i. i * (h * i) DIV k)) -
      &2 * &(nsum(1..k-1) (\i. i)) +
      &2 * &(nsum(1..k-1) (\i. if (h * i) MOD k = 0 then i else 0)):int` THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_pow_th;
                int_of_num_th; REAL_OF_NUM_SUM_NUMSEG] THEN
    BETA_TAC THEN REWRITE_TAC[COND_RAND; GSYM REAL_OF_NUM_MUL] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING)
  and lemma2 = prove
   (`!k:int. (k - k == &0) (mod &3)
             ==> (k * (k pow 2 - &1) == &0) (mod &3)`,
    INT_CONG_RESIDUE_TAC 3) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_SUM_CONG) THEN
  MP_TAC(SPECL [`n:num`; `k:num`] lemma1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o GEN_REWRITE_RULE I [int_congruent]) THEN
  MP_TAC(SPEC `&k:int` lemma2) THEN
  REWRITE_TAC[INT_SUB_REFL; INT_CONG_REFL] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN
  EXISTS_TAC `t + d * u:int` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`)) THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_pow_th;
              int_of_num_th] THEN
  CONV_TAC REAL_RING);;

let DEDEKIND_SUM_12K_DIVISIBLE_3 = prove
 (`!h k. 0 < k
         ==> ((?t. &12 * &k * dedekind_sum h k = &3 * real_of_int t) <=>
              ~(3 divides k) \/ &3 divides h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:int`; `k:num`] DEDEKIND_SUM_12K_MOD_3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_sub_th;
              GSYM int_mul_th; GSYM int_add_th; GSYM int_eq] THEN
  ASM_CASES_TAC `3 divides k` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_divides]) THEN
    SPEC_TAC(`&k:int`,`y:int`) THEN SPEC_TAC(`h:int`,`x:int`) THEN
    SPEC_TAC(`&3:int`,`d:int`) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:int` MP_TAC); ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN CONV_TAC INTEGER_RULE;
    MP_TAC(SPECL [`3`; `k:num`] PRIME_COPRIME_EQ) THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[COPRIME_SYM]) THEN
    MP_TAC(SPECL [`k:num`; `3`] FERMAT_LITTLE_PRIME) THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
    SPEC_TAC(`&k:int`,`y:int`) THEN SPEC_TAC(`h:int`,`x:int`) THEN
    SPEC_TAC(`&3:int`,`d:int`) THEN CONV_TAC INTEGER_RULE]);;

let DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME = prove
 (`!h k. 0 < k /\ coprime(h,&k)
         ==> ((?t. &12 * &k * dedekind_sum h k = &3 * real_of_int t) <=>
              ~(3 divides k))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DEDEKIND_SUM_12K_DIVISIBLE_3] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p \/ q <=> p)`) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(&3:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!h k d:int. coprime(h,k) /\ d divides h /\ d divides k
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`h:int`; `&k:int`] THEN
    ASM_REWRITE_TAC[GSYM num_divides];
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let DEDEKIND_SUM_12HK_MOD = prove
 (`!h k. 0 < k /\ coprime(h,&k)
         ==> ?t. &12 * real_of_int h * &k * dedekind_sum h k =
                 real_of_int h pow 2 + &1 +
                 &(gcd(3,k) * k) * real_of_int t`,
  let lemma = prove
   (`!h k. 0 < k /\ coprime(h,k)
           ==> ?t. &12 * &h * &k * dedekind_sum (&h) k =
                   &h pow 2 + &1 + &(gcd(3,k) * k) * real_of_int t`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `h = 0` THENL
     [ASM_REWRITE_TAC[COPRIME_0] THEN STRIP_TAC THEN
      EXISTS_TAC `-- &1:int` THEN
      ASM_REWRITE_TAC[DEDEKIND_SUM_1_RIGHT; GCD_1; int_neg_th;
                      int_of_num_th] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `0 < h /\ coprime(k:num,h)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_NZ] THEN ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_RECIPROCITY_ALT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `3 divides k` THENL
     [MP_TAC(SPECL [`&k:int`; `h:num`] DEDEKIND_SUM_12K_DIVISIBLE_3) THEN
      ASM_REWRITE_TAC[GSYM num_divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN
      FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [DIVIDES_GCD_LEFT]) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      EXISTS_TAC `&m - &h - u:int` THEN
      REWRITE_TAC[int_sub_th; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN
      REPEAT(POP_ASSUM MP_TAC) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_RING;
      MP_TAC(SPECL [`k:num`; `h:num`] DEDEKIND_SUM_6K_INTEGER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
      SUBGOAL_THEN `gcd(3,k) = 1` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COPRIME_GCD] THEN
        MP_TAC(SPECL [`3`; `k:num`] PRIME_COPRIME_EQ) THEN
        CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `&k - &3 * &h - &2 * z:int` THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; MULT_CLAUSES] THEN
      REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `coprime(n:num,k)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h n k:int. (n == h) (mod k) /\ coprime(h,k) ==> coprime(n,k)`) THEN
    EXISTS_TAC `h:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_SUM_CONG) THEN
  MP_TAC(SPECL [`n:num`; `k:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  MP_TAC(SPECL [`&n:int`; `k:num`] DEDEKIND_SUM_12K_MOD_3) THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` (SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `n - h:int = k * d ==> h = n - k * d`)) o
   GEN_REWRITE_RULE I [int_congruent]) THEN
  ASM_CASES_TAC `3 divides k` THENL
   [SUBGOAL_THEN `gcd(3,k) = 3` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[GSYM DIVIDES_GCD_LEFT]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    EXISTS_TAC
     `(t:int) - &3 * d * &n * &m pow 2 + d * &n - d * u - &m * d pow 2`;
    SUBGOAL_THEN `gcd(3,k) = 1` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM COPRIME_GCD] THEN
      MP_TAC(SPECL [`3`; `k:num`] PRIME_COPRIME_EQ) THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `(t:int) - d * &n * &k pow 2 + &3 * d * &n - &3 * d * u -
      &k * d pow 2`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_pow_th; int_of_num_th;
              GSYM REAL_OF_NUM_MUL; MULT_CLAUSES] THEN
  CONV_TAC REAL_RING);;

let DEDEKIND_SUM_2GK_INTEGER = prove
 (`!h k. ?z. real_of_int z = &2 * &(gcd(3,k)) * &k * dedekind_sum h k`,
  let lemma = prove
   (`!h k. 0 < k
           ==> ?z. real_of_int z =
                   &2 * &(gcd(3,k)) * &k * dedekind_sum (&h) k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_6K_INTEGER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    ASM_CASES_TAC `3 divides k` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [DIVIDES_GCD_LEFT]) THEN
      EXISTS_TAC `z:int` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`&h:int`; `k:num`] DEDEKIND_SUM_12K_DIVISIBLE_3) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
      SUBGOAL_THEN `gcd(3,k) = 1` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COPRIME_GCD] THEN
        MP_TAC(SPECL [`3`; `k:num`] PRIME_COPRIME_EQ) THEN
        CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `z - t:int` THEN REWRITE_TAC[int_sub_th] THEN
      REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `&0:int` THEN
    ASM_REWRITE_TAC[DEDEKIND_SUM_0_RIGHT; int_of_num_th] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (SUBST1_TAC o SYM o
    MATCH_MP DEDEKIND_SUM_CONG)) THEN
  MATCH_MP_TAC lemma THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Dedekind sum modulo 8 and the Jacobi symbol: for odd k and h coprime  *)
(* to k, 12 k s(h,k) == k + 1 - 2 jacobi(h,k) (mod 8). By induction on k:    *)
(* for odd h < k the reciprocity laws of the Dedekind sums and of the Jacobi *)
(* symbol reduce the claim for (h,k) to the claim for (k,h), and an even h   *)
(* is replaced by k - h.                                                     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_SUM_JACOBI_MOD_8 =
  let NEG1_POW_MOD8 = prove
   (`!n. (&2 * --(&1:int) pow n == &2 - &4 * &n) (mod &8)`,
    INDUCT_TAC THEN REWRITE_TAC[INT_POW; int_congruent] THEN
    REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THENL
     [EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_congruent]) THEN
      EXISTS_TAC `&n - d:int` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC]) in
  let CLOSURE_ODD = prove
   (`!a b c e:int.
        ((&2 * a + &1) * c +
         (&2 * b + &1) * ((&2 * a + &1) + &1 - &2 * (&2 * e + &1)) -
         ((&2 * a + &1) pow 2 + (&2 * b + &1) pow 2 + &1 -
          &3 * (&2 * a + &1) * (&2 * b + &1)) == &0) (mod &8)
        ==> (c - ((&2 * b + &1) + &1 - (&2 - &4 * a * b) * (&2 * e + &1)) ==
             &0) (mod &8)`,
    INT_CONG_RESIDUE_TAC 8) in
  let CLOSURE_EVEN = prove
   (`!a b e:int.
        (a - ((&2 * b + &1) + &1 - (&2 - &4 * b) * (&2 * e + &1)) == &0)
        (mod &8)
        ==> (--a - ((&2 * b + &1) + &1 - &2 * (&2 * e + &1)) == &0)
            (mod &8)`,
    INT_CONG_RESIDUE_TAC 8) in
  let GLUE1 = INTEGER_RULE
   `!n x y z u c r:int.
        x * z + y * u = r /\ (u == c) (mod n)
        ==> (x * z + y * c - r == &0) (mod n)` in
  let GLUE2 = INTEGER_RULE
   `!n z y w q p j:int.
        (&2 * p == q) (mod n) /\ (z - (y + w - q * j) == &0) (mod n)
        ==> (z == y + w - &2 * (p * j)) (mod n)` in
  let GLUE3 = INTEGER_RULE
   `!n z y w q p j:int.
        (&2 * p == q) (mod n) /\ (z == y + w - &2 * (p * j)) (mod n)
        ==> (z - (y + w - q * j) == &0) (mod n)` in
  let JACOBI_ODD = prove
   (`!h k. ODD k /\ coprime(h,k) ==> ?e. jacobi(h,k) = &2 * e + &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:num`; `k:num`] JACOBI_CASES) THEN
    ASM_REWRITE_TAC[JACOBI_EQ_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `-- &1:int`; EXISTS_TAC `&0:int`] THEN
    INT_ARITH_TAC) in
  let STEP_ODD = prove
   (`!k h B. ODD k /\ ODD h /\ coprime(h,k) /\
             real_of_int B = &12 * &h * dedekind_sum (&k) h /\
             (B == &h + &1 - &2 * jacobi(k,h)) (mod &8)
             ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h) k /\
                     (A == &k + &1 - &2 * jacobi(h,k)) (mod &8)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < h /\ 0 < k` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LT_NZ] THEN ASM_MESON_TAC[ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `coprime(k:num,h:num)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_6K_INTEGER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    EXISTS_TAC `&2 * z:int` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&h * (&2 * z) + &k * B:int = &h pow 2 + &k pow 2 + &1 - &3 * &h * &k`
    ASSUME_TAC THENL
     [REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_sub_th; int_pow_th;
                  int_of_num_th] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`h:num`; `k:num`] DEDEKIND_SUM_RECIPROCITY_ALT) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:num`; `h:num`] JACOBI_RECIPROCITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:num`; `h:num`] JACOBI_ODD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    MP_TAC(MATCH_MP GLUE1 (CONJ
     (ASSUME `&h * (&2 * z) + &k * B:int =
              &h pow 2 + &k pow 2 + &1 - &3 * &h * &k`)
     (ASSUME `(B == &h + &1 - &2 * jacobi(k,h)) (mod &8)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `ODD h`) THEN MP_TAC(ASSUME `ODD k`) THEN
    REWRITE_TAC[ODD_EXISTS; ADD1] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC) THEN
    REWRITE_TAC[ARITH_RULE `((2 * n + 1) - 1) DIV 2 = n`;
                GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CLOSURE_ODD) THEN
    MP_TAC(SPEC `b * a:num` NEG1_POW_MOD8) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL;
                INT_RING `&2 - &4 * &b * &a:int = &2 - &4 * &a * &b`] THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP GLUE2) THEN
    REWRITE_TAC[]) in
  let STEP_EVEN = prove
   (`!k h A. ODD k /\ h < k /\ coprime(h,k) /\
             real_of_int A = &12 * &k * dedekind_sum (&(k - h)) k /\
             (A == &k + &1 - &2 * jacobi(k - h,k)) (mod &8)
             ==> ?A'. real_of_int A' = &12 * &k * dedekind_sum (&h) k /\
                      (A' == &k + &1 - &2 * jacobi(h,k)) (mod &8)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `--A:int` THEN
    SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_sum (&(k - h)) k = --dedekind_sum (&h) k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
      MP_TAC(SPECL [`--(&h):int`; `&1:int`; `k:num`]
        DEDEKIND_SUM_ADD_MUL) THEN
      REWRITE_TAC[DEDEKIND_SUM_NEG;
                  INT_ARITH `--x + &1 * y:int = y - x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[int_neg_th] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ASSUME `(A == &k + &1 - &2 * jacobi(k - h,k)) (mod &8)`) THEN
    SUBGOAL_THEN
     `jacobi(k - h,k) = --(&1) pow ((k - 1) DIV 2) * jacobi(h,k)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM JACOBI_MINUS1; GSYM JACOBI_LMUL] THEN
      MATCH_MP_TAC JACOBI_CONG THEN
      ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_MUL;
                   LT_IMP_LE] THEN
      REWRITE_TAC[INTEGER_RULE
       `!k h:int. (k - h == (k - &1) * h) (mod k)`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:num`; `k:num`] JACOBI_ODD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `ODD k`) THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
    REWRITE_TAC[ARITH_RULE `((2 * n + 1) - 1) DIV 2 = n`;
                GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    MP_TAC(SPEC `b:num` NEG1_POW_MOD8) THEN REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GLUE3) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CLOSURE_EVEN) THEN
    REWRITE_TAC[INTEGER_RULE
     `!n x y:int. (x - y == &0) (mod n) <=> (x == y) (mod n)`]) in
  let JACOBI8_KEY = prove
   (`!k. ODD k
         ==> !h. coprime(h,k)
                 ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h) k /\
                         (A == &k + &1 - &2 * jacobi(h,k)) (mod &8)`,
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    DISCH_TAC THEN X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = 1` THENL
     [ASM_REWRITE_TAC[DEDEKIND_SUM_1_RIGHT; JACOBI_1] THEN
      EXISTS_TAC `&0:int` THEN REWRITE_TAC[int_of_num_th] THEN
      CONJ_TAC THENL
       [REAL_ARITH_TAC;
        CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_CONG_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `dedekind_sum (&h) k = dedekind_sum (&(h MOD k)) k /\
      jacobi(h,k) = jacobi(h MOD k,k)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[JACOBI_MOD] THEN
      MP_TAC(SPECL [`&(h MOD k):int`; `&(h DIV k):int`; `k:num`]
        DEDEKIND_SUM_ADD_MUL) THEN
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
      SUBGOAL_THEN `h MOD k + h DIV k * k = h`
       (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(SPECL [`h:num`; `k:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `h MOD k < k /\ coprime(h MOD k,k)` MP_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMOD; MOD_LT_EQ]; ALL_TAC] THEN
    SPEC_TAC(`h MOD k`,`h0:num`) THEN X_GEN_TAC `h0:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < h0` ASSUME_TAC THENL
     [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[COPRIME_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h1. h1 < k /\ ODD h1 /\ coprime(h1,k)
           ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h1) k /\
                   (A == &k + &1 - &2 * jacobi(h1,k)) (mod &8)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC STEP_ODD THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `h1:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ANTS_TAC THENL
       [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
      STRIP_TAC THEN EXISTS_TAC `A:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `ODD h0` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC STEP_EVEN THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k - h0:num`) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        ASM_SIMP_TAC[ODD_SUB];
        MATCH_MP_TAC(NUMBER_RULE
         `!a b k:num. a + b = k /\ coprime(b,k) ==> coprime(a,k)`) THEN
        EXISTS_TAC `h0:num` THEN ASM_SIMP_TAC[SUB_ADD; LT_IMP_LE]];
      STRIP_TAC THEN EXISTS_TAC `A:int` THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!h k. ODD k /\ coprime(h,k)
           ==> ?t:int. &12 * &k * dedekind_sum (&h) k =
                       &k + &1 - &2 * real_of_int(jacobi(h,k)) +
                       &8 * real_of_int t`,
    REPEAT STRIP_TAC THEN MP_TAC(SPEC `k:num` JACOBI8_KEY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:num`) THEN
    ASM_REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:int`
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (X_CHOOSE_TAC `t:int`))) THEN
    EXISTS_TAC `t:int` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th] THEN
    REAL_ARITH_TAC);;

let DEDEKIND_SUM_INT_JACOBI_MOD_8 = prove
 (`!h k. ODD k /\ coprime(h,&k)
         ==> ?t. &12 * &k * dedekind_sum h k =
                 &k + &1 - &2 * real_of_int(int_jacobi(h,&k)) +
                 &8 * real_of_int t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN
    REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:int`; `&k:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `coprime(n:num,k)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h n k:int. (n == h) (mod k) /\ coprime(h,k) ==> coprime(n,k)`) THEN
    EXISTS_TAC `h:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `int_jacobi(h,&k) = jacobi(n,k) /\
    dedekind_sum h k = dedekind_sum (&n) k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `int_jacobi(&n,&k)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC INT_JACOBI_CONG THEN
        ONCE_REWRITE_TAC[INTEGER_RULE
         `(x:int == y) (mod n) <=> (y == x) (mod n)`] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[INT_JACOBI_NUMS]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC DEDEKIND_SUM_CONG THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC DEDEKIND_SUM_JACOBI_MOD_8 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Rademacher's function Phi = (a + d) / c - 12 s(d,c) of the integers a, b, *)
(* c, d with a d - b c = 1 and c > 0: the step formula (from the reciprocity *)
(* law), the value for c = 1, and the induction principle that they give.    *)
(* ------------------------------------------------------------------------- *)

let RADEMACHER_PHI_STEP = prove
 (`!c r a b d q.
        0 < c /\ 0 < r /\ &r = q * &c - d /\ a * d - b * &c = &1
        ==> real_of_int(a + d) / &c - &12 * dedekind_sum d c =
            real_of_int(q * a - b + &c) / &r - &12 * dedekind_sum (&c) r +
            real_of_int q - &3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_sum d c = --dedekind_sum (&r) c` SUBST1_TAC THENL
   [SUBGOAL_THEN `d = --(&r) + q * &c:int` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[DEDEKIND_SUM_ADD_MUL; DEDEKIND_SUM_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(r:num,c)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime; int_coprime] THEN
    MAP_EVERY EXISTS_TAC [`--a:int`; `a * q - b:int`] THEN
    UNDISCH_TAC `&r = q * &c - d:int` THEN
    UNDISCH_TAC `a * d - b * &c = &1:int` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `c:num`] DEDEKIND_SUM_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(&c = &0:real) /\ ~(&r = &0:real)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&r = q * &c - d:int` THEN
  UNDISCH_TAC `a * d - b * &c = &1:int` THEN
  REWRITE_TAC[int_eq; int_sub_th; int_add_th; int_mul_th; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let RADEMACHER_PHI_BASE = prove
 (`!a d. real_of_int(a + d) / &1 - &12 * dedekind_sum d 1 =
         real_of_int a + real_of_int d`,
  REWRITE_TAC[DEDEKIND_SUM_1_RIGHT; int_add_th; REAL_DIV_1] THEN
  REAL_ARITH_TAC);;

let RADEMACHER_PHI_INDUCT = prove
 (`!P:num->int->int->int->bool.
        (!a b d. a * d - b * &1 = &1 ==> P 1 a b d) /\
        (!c r a b d q.
              0 < r /\ r < c /\ &r = q * &c - d /\ a * d - b * &c = &1 /\
              P r (q * a - b) a (&c)
              ==> P c a b d)
        ==> !c a b d. 0 < c /\ a * d - b * &c = &1 ==> P c a b d`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base") (LABEL_TAC "step")) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `c:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "base" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q r. 0 < r /\ r < c /\ &r:int = q * &c - d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`--d:int`; `&c:int`] INT_DIVISION) THEN ANTS_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ABS_NUM] THEN
    ABBREV_TAC `t = --d div &c` THEN ABBREV_TAC `s = --d rem &c` THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`--t:int`; `num_of_int s`] THEN
    SUBGOAL_THEN `&(num_of_int s):int = s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONJ_TAC THENL
     [ALL_TAC; UNDISCH_TAC `--d = t * &c + s:int` THEN INT_ARITH_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= s /\ ~(s = &0) ==> &0 < s:int`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(--(a * t) - b) * &c:int = &1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`--d = t * &c + &0:int`; `a * d - b * &c:int = &1`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_MUL_EQ_1; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "step" (MATCH_MP_TAC o
    SPECL [`c:num`; `r:num`; `a:int`; `b:int`; `d:int`; `q:int`]) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  USE_THEN "ih" (MP_TAC o SPEC `r:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`&r:int = q * &c - d`; `a * d - b * &c:int = &1`] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Rademacher's function is an integer, with congruences modulo 3 and 4,     *)
(* and modulo 8 for odd c, where the Jacobi symbol of d modulo c comes in.   *)
(* ------------------------------------------------------------------------- *)

let RADEMACHER_PHI_INTEGER = prove
 (`!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int m`,
  MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `a + d:int` THEN
    REWRITE_TAC[RADEMACHER_PHI_BASE; int_add_th];
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`c:num`; `r:num`; `a:int`; `b:int`; `d:int`; `q:int`]
      RADEMACHER_PHI_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
    EXISTS_TAC `m + q - &3:int` THEN
    REWRITE_TAC[int_add_th; int_sub_th; int_of_num_th] THEN
    REAL_ARITH_TAC]);;

let RADEMACHER_PHI_CONG_3 = prove
 (`!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            &3 * m)`,
  let lemma = prove
   (`!a b c q r:int.
        ((q * a - b) * c - a * r == &1) (mod &3)
        ==> (((a + (q * c - r)) * c - b * (q * c - r) * (c pow 2 - &1)) -
             (((q * a - b) + c) * r - a * c * (r pow 2 - &1)) - q + &3 ==
             &0) (mod &3)`,
    INT_CONG_RESIDUE_TAC 3) in
  MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[RADEMACHER_PHI_BASE; GSYM int_add_th] THEN AP_TERM_TAC THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:num`; `r:num`; `a:int`; `b:int`; `d:int`; `q:int`]
    RADEMACHER_PHI_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m0:int` SUBST1_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `r:int = q * c - d ==> d = q * c - r`)) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&c:int`; `q:int`; `&r:int`] lemma) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x n:int. x = &1 ==> (x == &1) (mod n)`) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
  EXISTS_TAC `m0 - j:int` THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_add_th; GSYM int_sub_th] THEN
  AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let RADEMACHER_PHI_CONG_4 = prove
 (`!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            (if ODD c then &3 - &3 * &c
                             else &3 * d - &3 * &c * d) +
                            &4 * m)`,
  let lemma = prove
   (`(!a b q t u:int.
        ((q * a - b) * (&2 * t + &1) - a * (&2 * u + &1) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t + &1) - (&2 * u + &1))) * (&2 * t + &1) -
               b * (q * (&2 * t + &1) - (&2 * u + &1)) *
               ((&2 * t + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * t + &1))) -
             ((((q * a - b) + (&2 * t + &1)) * (&2 * u + &1) -
               a * (&2 * t + &1) * ((&2 * u + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * u + &1))) - q + &3 == &0) (mod &4)) /\
     (!a b q t u:int.
        ((q * a - b) * (&2 * t + &1) - a * (&2 * u) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t + &1) - (&2 * u))) * (&2 * t + &1) -
               b * (q * (&2 * t + &1) - (&2 * u)) *
               ((&2 * t + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * t + &1))) -
             ((((q * a - b) + (&2 * t + &1)) * (&2 * u) -
               a * (&2 * t + &1) * ((&2 * u) pow 2 - &1)) +
              (&3 * (&2 * t + &1) - &3 * (&2 * u) * (&2 * t + &1))) -
             q + &3 == &0) (mod &4)) /\
     (!a b q t u:int.
        ((q * a - b) * (&2 * t) - a * (&2 * u + &1) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t) - (&2 * u + &1))) * (&2 * t) -
               b * (q * (&2 * t) - (&2 * u + &1)) *
               ((&2 * t) pow 2 - &1)) +
              (&3 * (q * (&2 * t) - (&2 * u + &1)) -
               &3 * (&2 * t) * (q * (&2 * t) - (&2 * u + &1)))) -
             ((((q * a - b) + (&2 * t)) * (&2 * u + &1) -
               a * (&2 * t) * ((&2 * u + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * u + &1))) - q + &3 == &0) (mod &4))`,
    REPEAT CONJ_TAC THEN INT_CONG_RESIDUE_TAC 4)
  and ODD_INT_LEMMA = prove
   (`!n. ODD n ==> ?t. &n:int = &2 * &t + &1`,
    GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
    EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL])
  and EVEN_INT_LEMMA = prove
   (`!n. ~ODD n ==> ?t. &n:int = &2 * &t`,
    GEN_TAC THEN REWRITE_TAC[NOT_ODD; EVEN_EXISTS] THEN STRIP_TAC THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL])
  and DET_EVEN_EVEN = prove
   (`!x y t u:int. ~(x * (&2 * t) - y * (&2 * u) = &1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!n x y t u:int. x * (n * t) - y * (n * u) = &1 ==> n divides &1`)) THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ARITH_TAC) in
  let case4 cl lc lr ca ra =
    X_CHOOSE_THEN `t:num` (fun tc -> X_CHOOSE_THEN `u:num` (fun tu ->
       MP_TAC(REWRITE_RULE[GSYM tc; GSYM tu]
         (SPECL [`a:int`; `b:int`; `q:int`; `&t:int`; `&u:int`] cl)))
       (MATCH_MP lr ra)) (MATCH_MP lc ca) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
    EXISTS_TAC `m0 - j:int` THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_add_th; GSYM int_sub_th] THEN
    AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING in
  MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[RADEMACHER_PHI_BASE; GSYM int_add_th] THEN AP_TERM_TAC THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:num`; `r:num`; `a:int`; `b:int`; `d:int`; `q:int`]
    RADEMACHER_PHI_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m0:int` SUBST1_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `r:int = q * c - d ==> d = q * c - r`)) THEN
  SUBGOAL_THEN `(q * a - b) * &c - a * &r:int = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `a * (q * &c - &r) - b * &c:int = &1` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `ODD c` THEN ASM_CASES_TAC `ODD r` THEN
  ASM_REWRITE_TAC[] THENL
   [case4 (CONJUNCT1 lemma) ODD_INT_LEMMA ODD_INT_LEMMA
      (ASSUME `ODD c`) (ASSUME `ODD r`);
    case4 (CONJUNCT1(CONJUNCT2 lemma)) ODD_INT_LEMMA EVEN_INT_LEMMA
      (ASSUME `ODD c`) (ASSUME `~ODD r`);
    case4 (CONJUNCT2(CONJUNCT2 lemma)) EVEN_INT_LEMMA ODD_INT_LEMMA
      (ASSUME `~ODD c`) (ASSUME `ODD r`);
    X_CHOOSE_THEN `t:num` (fun tc -> X_CHOOSE_THEN `u:num` (fun tu ->
       UNDISCH_TAC `(q * a - b) * &c - a * &r:int = &1` THEN
       REWRITE_TAC[tc; tu; DET_EVEN_EVEN])
       (MATCH_MP EVEN_INT_LEMMA (ASSUME `~ODD r`)))
       (MATCH_MP EVEN_INT_LEMMA (ASSUME `~ODD c`))]);;

let RADEMACHER_PHI_CONG_8 = prove
 (`!c a b d.
        ODD c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            &3 - &3 * &c + &2 - &2 * int_jacobi(d,&c) +
                            &8 * m)`,
  let lemma1 = prove
   (`!k x p e:int.
        ((&2 * k + &1) * p -
         (x - (&2 * k + &1) - &1 + &2 * (&2 * e + &1)) == &0) (mod &8)
        ==> (p - (x * (&2 * k + &1) + &3 - &3 * (&2 * k + &1) + &2 -
                  &2 * (&2 * e + &1)) == &0) (mod &8)`,
    INT_CONG_RESIDUE_TAC 8)
  and lemma2 = prove
   (`!k y:int.
        (k - k == &0) (mod &8)
        ==> (y * ((&2 * k + &1) pow 2 - &1) == &0) (mod &8)`,
    INT_CONG_RESIDUE_TAC 8) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < c` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `a:int`; `b:int`; `d:int`]
    RADEMACHER_PHI_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `p:int`) THEN
  SUBGOAL_THEN `coprime(d:int,&c)` ASSUME_TAC THENL
   [UNDISCH_TAC `a * d - b * &c:int = &1` THEN
    SPEC_TAC(`&c:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `c:num`] DEDEKIND_SUM_INT_JACOBI_MOD_8) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  SUBGOAL_THEN `?e. int_jacobi(d,&c) = &2 * e + &1`
   (X_CHOOSE_TAC `e:int`)
  THENL
   [MP_TAC(SPECL [`d:int`; `&c:int`] INT_JACOBI_CASES) THEN
    MATCH_MP_TAC(TAUT
     `~q /\ (p \/ r ==> s) ==> p \/ q \/ r ==> s`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_JACOBI_EQ_0; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `-- &1:int`; EXISTS_TAC `&0:int`] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `ODD c` THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(&2 * &k + &1) * p:int =
    (a + d) - (&2 * &k + &1) - &1 + &2 * (&2 * e + &1) - &8 * t`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_mul_th;
                int_of_num_th] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:real`))) THEN
    ASM_REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th;
                    GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `&0 < &2 * &k + &1:real` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &2 * x + &1`) THEN
      REWRITE_TAC[REAL_POS];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&k:int`; `a + d:int`; `p:int`; `e:int`] lemma1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`&k:int`; `b * d:int`] lemma2) THEN
  REWRITE_TAC[INT_SUB_REFL; INT_CONG_REFL] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
  EXISTS_TAC `j + u:int` THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`p - ((a + d) * (&2 * &k + &1) + &3 - &3 * (&2 * &k + &1) + &2 -
          &2 * (&2 * e + &1)):int = &8 * j`;
    `(b * d) * ((&2 * &k + &1) pow 2 - &1):int = &8 * u`] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The level congruence for Rademacher's function: if a d == 1 (mod l c)     *)
(* then Phi for the lower row (l c,d) and Phi for the lower row (c,d)        *)
(* differ by an integer multiple of gcd(l - 1,12).                           *)
(* ------------------------------------------------------------------------- *)

let RADEMACHER_PHI_LEVEL_CONGRUENCE =
  let DIV_34_LEMMA = prove
   (`!k l1 x y y' m m':int.
        k divides l1 /\ k divides &12 /\
        x = l1 * y + &3 * m /\ x = l1 * y' + &4 * m'
        ==> k divides x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:int`)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `s:int`) STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `p * (&4 * y - &3 * y') + s * (m - m'):int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING)
  and DIV_3_LEMMA = prove
   (`!k t x y m:int.
        k divides (&2 * t + &1) /\ k divides &12 /\
        x = (&2 * t + &1) * y + &3 * m
        ==> k divides x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:int`)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `s:int`) ASSUME_TAC)) THEN
    EXISTS_TAC `p * y + (&3 * k * p pow 2 - s * (t pow 2 + t)) * m:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING)
  and EVEN_INT_LEMMA = prove
   (`!n. ~ODD n ==> ?t. &n:int = &2 * &t`,
    GEN_TAC THEN REWRITE_TAC[NOT_ODD; EVEN_EXISTS] THEN STRIP_TAC THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL]) in
  prove
   (`!l c a d:int.
        1 <= l /\ (a * d == &1) (mod &(l * c))
        ==> ?z. &12 * (real_of_int(a + d) * (&1 - &l) / (&12 * &(l * c)) +
                       dedekind_sum d c - dedekind_sum d (l * c)) =
                &(gcd(l - 1,12)) * real_of_int z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `c = 0` THENL
     [EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; REAL_MUL_RZERO; real_div; REAL_INV_0;
                      DEDEKIND_SUM_0_RIGHT; int_of_num_th] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `0 < c /\ 0 < l * c /\ ~(&l:real = &0) /\ ~(&c:real = &0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; LT_MULT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `!n x y:int. (x == y) (mod n) ==> n divides (x - y)`)) THEN
    REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    SUBGOAL_THEN
     `a * d - (e * &l) * &c:int = &1 /\ a * d - e * &(l * c):int = &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`l * c:num`; `a:int`; `e:int`; `d:int`]
      RADEMACHER_PHI_CONG_3) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m3:int` (LABEL_TAC "m3")) THEN
    MP_TAC(SPECL [`c:num`; `a:int`; `e * &l:int`; `d:int`]
      RADEMACHER_PHI_CONG_3) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m3':int` (LABEL_TAC "m3'")) THEN
    SUBGOAL_THEN
     `&12 * (real_of_int(a + d) * (&1 - &l) / (&12 * &(l * c)) +
             dedekind_sum d c - dedekind_sum d (l * c)) =
      (real_of_int(a + d) / &(l * c) - &12 * dedekind_sum d (l * c)) -
      (real_of_int(a + d) / &c - &12 * dedekind_sum d c)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      MAP_EVERY UNDISCH_TAC [`~(&l:real = &0)`; `~(&c:real = &0)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    USE_THEN "m3" SUBST1_TAC THEN USE_THEN "m3'" SUBST1_TAC THEN
    REWRITE_TAC[GSYM int_sub_th; GSYM int_of_num_th; GSYM int_mul_th;
                GSYM int_eq] THEN
    REWRITE_TAC[GSYM int_divides] THEN
    SUBGOAL_THEN
     `&(gcd(l - 1,12)) divides (&l - &1:int) /\
      &(gcd(l - 1,12)) divides (&12:int)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM num_divides; GCD]; ALL_TAC] THEN
    ASM_CASES_TAC `ODD l` THENL
     [MP_TAC(SPECL [`l * c:num`; `a:int`; `e:int`; `d:int`]
        RADEMACHER_PHI_CONG_4) THEN
      MP_TAC(SPECL [`c:num`; `a:int`; `e * &l:int`; `d:int`]
        RADEMACHER_PHI_CONG_4) THEN
      ASM_REWRITE_TAC[ODD_MULT; GSYM int_eq] THEN
      DISCH_THEN(X_CHOOSE_TAC `m4':int`) THEN
      DISCH_THEN(X_CHOOSE_TAC `m4:int`) THEN
      MATCH_MP_TAC DIV_34_LEMMA THEN EXISTS_TAC `&l - &1:int` THEN
      ASM_CASES_TAC `ODD c` THENL
       [MAP_EVERY EXISTS_TAC
         [`(a + d) * &c - e * d * (&l * &c pow 2 + &1):int`;
          `(a + d) * &c - e * d * (&l * &c pow 2 + &1) - &3 * &c:int`;
          `m3 - m3':int`; `m4 - m4':int`];
        MAP_EVERY EXISTS_TAC
         [`(a + d) * &c - e * d * (&l * &c pow 2 + &1):int`;
          `(a + d) * &c - e * d * (&l * &c pow 2 + &1) - &3 * d * &c:int`;
          `m3 - m3':int`; `m4 - m4':int`]] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      MATCH_MP_TAC DIV_3_LEMMA THEN
      X_CHOOSE_THEN `s:num` (fun th ->
        EXISTS_TAC `&s - &1:int` THEN
        SUBGOAL_THEN `&2 * (&s - &1) + &1 = &l - &1:int` SUBST1_TAC THENL
         [REWRITE_TAC[th] THEN INT_ARITH_TAC; ALL_TAC])
       (MATCH_MP EVEN_INT_LEMMA (ASSUME `~ODD l`)) THEN
      MAP_EVERY EXISTS_TAC
       [`(a + d) * &c - e * d * (&l * &c pow 2 + &1):int`;
        `m3 - m3':int`] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING]);;
