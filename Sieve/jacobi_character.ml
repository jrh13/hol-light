(* ========================================================================= *)
(* The Jacobi symbol as a Dirichlet character.                               *)
(*                                                                           *)
(* jacobi_character k n = (n/k), the Jacobi symbol of Library/jacobi.ml as a *)
(* complex function of its upper argument. It is a Dirichlet character       *)
(* modulo k for every k (DIRICHLET_CHARACTER_JACOBI), even k included: there *)
(* (n/2) is 1 for odd n and 0 for even n. It is not principal unless k is a  *)
(* square or twice a square (JACOBI_CHARACTER_NONPRINCIPAL; for an odd prime *)
(* JACOBI_CHARACTER_NONPRINCIPAL_PRIME).                                     *)
(*                                                                           *)
(* DIRICHLET_CHARACTER_MUL_MODULI: the product of a character modulo q and a *)
(* character modulo d is a character modulo q d.                             *)
(*                                                                           *)
(* Method. Non-principality: if an odd prime p has odd exponent in k, take a *)
(* non-residue t modulo p (JACOBI_NONRESIDUE_EXISTS) and v == t (mod p),     *)
(* v == 1 modulo the rest of k; then (v/k) = -1. If no odd prime has odd     *)
(* exponent then k is a power of 2 times a square                            *)
(* (SQUARE_TIMES_POWER_OF_2).                                                *)
(* ========================================================================= *)

needs "Library/jacobi.ml";;
needs "Sieve/characters.ml";;

prioritize_num(); prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The character.                                                            *)
(* ------------------------------------------------------------------------- *)

let jacobi_character = new_definition
 `jacobi_character k n = Cx(real_of_int(jacobi(n,k)))`;;

let JACOBI_CHARACTER_CASES = prove
 (`!k n. jacobi_character k n = --Cx(&1) \/
         jacobi_character k n = Cx(&0) \/
         jacobi_character k n = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobi_character] THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `k:num`] JACOBI_CASES) THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG]);;

let JACOBI_CHARACTER_EQ_0 = prove
 (`!k n. jacobi_character k n = Cx(&0) <=> ~coprime(n,k)`,
  REWRITE_TAC[jacobi_character; CX_INJ; GSYM JACOBI_EQ_0] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]);;

let NORM_JACOBI_CHARACTER = prove
 (`!k n. norm(jacobi_character k n) = if coprime(n,k) then &1 else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`k:num`; `n:num`] JACOBI_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_ASSUME_TAC(SPECL [`k:num`; `n:num`] JACOBI_CHARACTER_CASES) THEN
    ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ASM_MESON_TAC[JACOBI_CHARACTER_EQ_0; COMPLEX_NORM_0]]);;

let NORM_JACOBI_CHARACTER_LE = prove
 (`!k n. norm(jacobi_character k n) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NORM_JACOBI_CHARACTER] THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;

let REAL_JACOBI_CHARACTER = prove
 (`!k n. real(jacobi_character k n)`,
  REWRITE_TAC[jacobi_character; REAL_CX]);;

let CNJ_JACOBI_CHARACTER = prove
 (`!k n. cnj(jacobi_character k n) = jacobi_character k n`,
  REWRITE_TAC[jacobi_character; CNJ_CX]);;

let JACOBI_CHARACTER_MUL = prove
 (`!k m n. jacobi_character k (m * n) =
           jacobi_character k m * jacobi_character k n`,
  REWRITE_TAC[jacobi_character; JACOBI_LMUL; int_mul_th; CX_MUL]);;

let JACOBI_CHARACTER_RMUL = prove
 (`!k l n. jacobi_character (k * l) n =
           jacobi_character k n * jacobi_character l n`,
  REWRITE_TAC[jacobi_character; JACOBI_RMUL; int_mul_th; CX_MUL]);;

let JACOBI_CHARACTER_CONG = prove
 (`!k m n. (m == n) (mod k) ==> jacobi_character k m = jacobi_character k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jacobi_character] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC JACOBI_CONG THEN
  ASM_REWRITE_TAC[]);;

let JACOBI_CHARACTER_1 = prove
 (`(!k. jacobi_character k 1 = Cx(&1)) /\
   (!n. jacobi_character 1 n = Cx(&1))`,
  REWRITE_TAC[jacobi_character; JACOBI_1; int_of_num_th]);;

let JACOBI_CHARACTER_0 = prove
 (`(!k. jacobi_character k 0 = if k = 1 then Cx(&1) else Cx(&0)) /\
   (!n. jacobi_character 0 n = if n = 1 then Cx(&1) else Cx(&0))`,
  REWRITE_TAC[jacobi_character; JACOBI_0] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th]);;

let DIRICHLET_CHARACTER_JACOBI = prove
 (`!k. dirichlet_character k (jacobi_character k)`,
  GEN_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REWRITE_TAC[JACOBI_CHARACTER_EQ_0; JACOBI_CHARACTER_MUL] THEN
  GEN_TAC THEN MATCH_MP_TAC JACOBI_CHARACTER_CONG THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* It is not principal unless k is a square or twice a square.               *)
(* ------------------------------------------------------------------------- *)

let JACOBI_NONRESIDUE_EXISTS = prove
 (`!p. prime p /\ ~(p = 2) ==> ?t. jacobi(t,p) = -- &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  MP_TAC(ISPECL [`\t:num. jacobi(t,p)`; `{t:num | t < p}`]
    ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[JACOBI_SUM_RESIDUES; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:num`; `p:num`] JACOBI_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[JACOBI_1] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]);;

let JACOBI_CHARACTER_NONPRINCIPAL_INDEX = prove
 (`!k p. ~(k = 0) /\ prime p /\ ~(p = 2) /\ ODD(index p k)
         ==> ~(jacobi_character k = chi_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `p:num` JACOBI_NONRESIDUE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  MP_TAC(SPECL [`t:num`; `1`; `p:num`; `m:num`] CONG_CRT_STRONG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `p EXP index p k * 0 = k` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      SUBGOAL_THEN `gcd(p:num,m) = 1` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM COPRIME_GCD]; CONV_TAC NUMBER_RULE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `v:num`) THEN
  REWRITE_TAC[jacobi_character; chi_0] THEN
  SUBGOAL_THEN `jacobi(v,k) = -- &1` SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[JACOBI_RMUL; JACOBI_REXP] THEN
    SUBGOAL_THEN `jacobi(v,p) = -- &1 /\ jacobi(v,m) = &1`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC JACOBI_CONG THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`v:num`; `1`; `m:num`] JACOBI_CONG) THEN
        ASM_REWRITE_TAC[JACOBI_1]];
      REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; INT_MUL_RID] THEN
      ASM_REWRITE_TAC[GSYM NOT_ODD]];
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_CHARACTER_NONPRINCIPAL_PRIME = prove
 (`!p. prime p /\ ~(p = 2) ==> ~(jacobi_character p = chi_0 p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `p:num`] JACOBI_CHARACTER_NONPRINCIPAL_INDEX) THEN
  ASM_REWRITE_TAC[INDEX_REFL] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p <= 1) /\ ~(p = 0)`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SQUARE_TIMES_POWER_OF_2 = prove
 (`!k. ~(k = 0) /\ (!p. prime p /\ ~(p = 2) ==> EVEN(index p k))
       ==> ?m. k = 2 EXP (index 2 k) * m EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\p. if p = 2 then 0 else index p k DIV 2`
    PRIME_FACTORIZATION_INDEX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p divides k}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN
    ASM_CASES_TAC `(p:num) divides k` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INDEX_ZERO] THEN REWRITE_TAC[DIV_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[EQ_INDEX] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INDEX_MUL; EXP_EQ_0; ARITH_EQ; INDEX_EXP] THEN
  SIMP_TAC[INDEX_PRIME; PRIME_2] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `EVEN(index p k)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `r:num`
    SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC);;

let JACOBI_CHARACTER_NONPRINCIPAL = prove
 (`!k. ~(?e m. k = 2 EXP e * m EXP 2)
       ==> ~(jacobi_character k = chi_0 k)`,
  GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `index 2 k` THEN MATCH_MP_TAC SQUARE_TIMES_POWER_OF_2 THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_ODD] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`; `p:num`] JACOBI_CHARACTER_NONPRINCIPAL_INDEX) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product of a character modulo q and a character modulo d.             *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_MUL_MODULI = prove
 (`!q d c1 c2.
        dirichlet_character q c1 /\ dirichlet_character d c2
        ==> dirichlet_character (q * d) (\n. c1 n * c2 n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; COPRIME_RMUL; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN BINOP_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num`;
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `d:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `(c1:num->complex)(m * n) = c1 m * c1 n /\
      (c2:num->complex)(m * n) = c2 m * c2 n`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL [ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING]);;
