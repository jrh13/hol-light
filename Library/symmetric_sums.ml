(* ========================================================================= *)
(* Elementary symmetric functions and power sums of finite families of       *)
(* elements of a commutative ring: Vieta's formulas, Newton's identities,    *)
(* and the expansion in power sums.                                          *)
(*                                                                           *)
(*   ring_esymm r s x k   the k-th elementary symmetric function of the      *)
(*                        family x:K->A of elements of the ring r indexed    *)
(*                        by the set s: the sum, over the subsets t of s     *)
(*                        with k elements, of the products of the x i with   *)
(*                        i IN t.                                            *)
(*                                                                           *)
(* The index set is an arbitrary finite set, as for ring_sum and             *)
(* ring_product (a family x 1, ..., x n is the case s = 1..n), and the power *)
(* sums are written out, ring_sum r s (\i. ring_pow r (x i) n). All          *)
(* statements are about elements of a ring; an identity between symmetric    *)
(* polynomials is the case of the variables in a polynomial ring.            *)
(*                                                                           *)
(* Results, in the order of the file (e_k for ring_esymm r s x k, p_i for    *)
(* the i-th power sum, |s| for CARD s):                                      *)
(*   RING_PRODUCT_ADD_POWERSET: the product over s of the a i + b i is the   *)
(*     sum, over the subsets t of s, of the products of the a i with i IN t  *)
(*     and the b i with i IN s DIFF t. RING_SUM_POWERSET_HAS_SIZE: a sum     *)
(*     over all subsets of s, grouped by the size of the subset.             *)
(*   RING_ESYMM, RING_ESYMM_EQ, RING_ESYMM_0, RING_ESYMM_TRIVIAL,            *)
(*   RING_ESYMM_EMPTY, RING_ESYMM_INSERT, RING_ESYMM_DELETE, RING_ESYMM_1,   *)
(*   RING_ESYMM_CARD, RING_ESYMM_IMAGE, RING_ESYMM_LMUL, RING_ESYMM_NEG,     *)
(*   RING_ESYMM_IN_SUBRING, RING_HOMOMORPHISM_ESYMM: basic properties:       *)
(*     e_0 = 1, e_k = 0 for k > |s|, e_1 is the sum and e_|s| the product    *)
(*     of the family, e_(k+1) of a INSERT s is e_(k+1) + x a * e_k of s,     *)
(*     and e_k of the family c * x i is c^k e_k.                             *)
(*   RING_PRODUCT_ONE_ADD_ESYMM, RING_PRODUCT_SUB_ESYMM,                     *)
(*   RING_PRODUCT_ONE_SUB_ESYMM: Vieta's formulas,                           *)
(*       prod (y - x i) = sum_{k <= |s|} (-1)^k e_k y^(|s| - k),             *)
(*     and the cases prod (1 + x i) = sum e_k, prod (1 - x i) =              *)
(*     sum (-1)^k e_k.                                                       *)
(*   RING_ESYMM_UNION: for disjoint s and t, e_k of s UNION t is the sum     *)
(*     over j <= k of e_j of s times e_(k-j) of t.                           *)
(*   RING_ESYMM_NEWTON, RING_ESYMM_NEWTON_SUC, RING_ESYMM_NEWTON_INV:        *)
(*     Newton's identities, in every commutative ring and for all k,         *)
(*       k e_k = sum_{i = 1..k} (-1)^(i-1) e_(k-i) p_i                       *)
(*     (also with k + 1 for k and the sum over 0..k, and solved for e_k      *)
(*     when k is a unit of the ring).                                        *)
(*   RING_NEWTON_RECURSION_UNIQUE, RING_ESYMM_NEWTON_UNIQUE,                 *)
(*   RING_ESYMM_EQ_POWER_SUMS: if the integers 1, ..., m are not zero        *)
(*     divisors, this recursion has at most one solution up to m; so every   *)
(*     solution is the family of the e_n, and two families of elements with  *)
(*     the same power sums p_1, ..., p_m have the same e_1, ..., e_m.        *)
(*   RING_EXPONENTIAL_FORMULA: if the integers 1, ..., N are units, the      *)
(*     solution of n e_n = sum_{i = 1..n} q_i e_(n-i), e_0 = 1 is, for       *)
(*     n <= N, the sum over the w:num->num with support in 1..N and          *)
(*     sum_j j w_j = n of the products over j of (q_j / j)^(w_j) / (w_j)!    *)
(*     (auxiliary: NSUM_WEIGHTED_TERM_LE, FINITE_WEIGHTED_MULTIPLICITIES,    *)
(*     RING_EXPONENTIAL_SHIFT, RING_EXPONENTIAL_RECURSION,                   *)
(*     RING_SUM_WEIGHTED_MULTIPLICITIES).                                    *)
(*   RING_ESYMM_POWER_SUM_EXPANSION,                                         *)
(*   RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION: hence, over a ring in which   *)
(*     the integers concerned are units, the explicit sums of monomials in   *)
(*     the power sums                                                        *)
(*       e_n = sum_w prod_j ((-1)^(j-1) p_j / j)^(w_j) / (w_j)!              *)
(*         (over the w with sum_j j w_j = n),                                *)
(*       prod (1 - x i) = sum_w prod_j (-p_j / j)^(w_j) / (w_j)!             *)
(*         (over the w with sum_j j w_j <= |s|).                             *)
(*                                                                           *)
(* Method. Newton's identities come from the fact that e_k of s is           *)
(* e_k + x a * e_(k-1) of s DELETE a: induction on k gives                   *)
(*   sum_{i <= k} (-1)^i e_(k-i) (x a)^(i+1) = x a * e_k of s DELETE a       *)
(* (RING_ESYMM_SUM_DELETE), and the sum over a of the right sides is         *)
(* (k + 1) e_(k+1) (RING_SUM_MUL_ESYMM_DELETE, by induction on s). For the   *)
(* exponential formula the sum over the w is shown to solve the recursion:   *)
(* in the term with the factor j w_j the vector w is replaced by w with w_j  *)
(* lowered by one (RING_EXPONENTIAL_SHIFT).                                  *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The product of two-term sums as a sum over the subsets of the index set,  *)
(* and a sum over all subsets grouped by the size of the subset.             *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_ADD_POWERSET = prove
 (`!(r:A ring) (a:K->A) (b:K->A) (s:K->bool).
        FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier r /\ b i IN ring_carrier r)
        ==> ring_product r s (\i. ring_add r (a i) (b i)) =
            ring_sum r {t | t SUBSET s}
              (\t. ring_mul r (ring_product r t a)
                              (ring_product r (s DIFF t) b))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[RING_PRODUCT_CLAUSES; SUBSET_EMPTY; SING_GSPEC;
                RING_SUM_SING; EMPTY_DIFF] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_product r (c INSERT s) (\i:K. ring_add r (a i) (b i)):A =
    ring_mul r (ring_add r (a c) (b c))
               (ring_product r s (\i. ring_add r (a i) (b i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_ADD]; ALL_TAC] THEN
  REWRITE_TAC[POWERSET_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `t:K->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `u:K->bool` (MP_TAC o CONJUNCT1))) THEN
    UNDISCH_TAC `~((c:K) IN s)` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN UNDISCH_TAC `~((c:K) IN s)` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_add r
     (ring_mul r (b c)
       (ring_sum r {t:K->bool | t SUBSET s}
         (\t. ring_mul r (ring_product r t a)
                         (ring_product r (s DIFF t) b))))
     (ring_mul r (a c)
       (ring_sum r {t:K->bool | t SUBSET s}
         (\t. ring_mul r (ring_product r t a)
                         (ring_product r (s DIFF t) b)))):A` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) (ring_add r x y) z =
      ring_add r (ring_mul r y z) (ring_mul r x z)`) THEN
    ASM_REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_POWERSET; RING_MUL; RING_PRODUCT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c INSERT s) DIFF t = (c:K) INSERT (s DIFF t)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(t:K->bool) SUBSET s`; `~((c:K) IN s)`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DIFF; IN_DIFF] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) y (ring_mul r x z) =
      ring_mul r x (ring_mul r y z)`) THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_POWERSET; RING_MUL; RING_PRODUCT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c INSERT s) DIFF (c INSERT t) = s DIFF (t:K->bool)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~((c:K) IN s)` THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(t:K->bool) /\ ~((c:K) IN t)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[RING_PRODUCT]]);;

let RING_SUM_POWERSET_HAS_SIZE = prove
 (`!(r:A ring) (s:K->bool) (f:(K->bool)->A).
        FINITE s
        ==> ring_sum r {t | t SUBSET s} f =
            ring_sum r (0..CARD s)
                     (\k. ring_sum r {t | t SUBSET s /\ t HAS_SIZE k} f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `CARD:(K->bool)->num`; `f:(K->bool)->A`;
                 `{t:K->bool | t SUBSET s}`] RING_SUM_IMAGE_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_POWERSET]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!k. {t:K->bool | t IN {t | t SUBSET s} /\ CARD t = k} =
        {t | t SUBSET s /\ t HAS_SIZE k}`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; HAS_SIZE] THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[CARD_SUBSET];
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SMT[RING_SUM_CLAUSES]
     `!(r:A ring) (f:(K->bool)->A) u.
          u = {} ==> ring_sum r u f = ring_0 r`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; HAS_SIZE] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The elementary symmetric functions of a family of ring elements.          *)
(* ------------------------------------------------------------------------- *)

let ring_esymm = new_definition
 `ring_esymm (r:A ring) (s:K->bool) (x:K->A) k =
        ring_sum r {t | t SUBSET s /\ t HAS_SIZE k}
                   (\t. ring_product r t x)`;;

let RING_ESYMM = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        ring_esymm r s x k IN ring_carrier r`,
  REWRITE_TAC[ring_esymm; RING_SUM]);;

let RING_ESYMM_EQ = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) y k.
        (!i. i IN s ==> x i = y i)
        ==> ring_esymm r s x k = ring_esymm r s y k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_MESON_TAC[SUBSET]);;

let RING_ESYMM_0 = prove
 (`!(r:A ring) (s:K->bool) (x:K->A). ring_esymm r s x 0 = ring_1 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_esymm; HAS_SIZE_0;
              SET_RULE `(t:K->bool) SUBSET s /\ t = {} <=> t = {}`] THEN
  REWRITE_TAC[SING_GSPEC; RING_SUM_SING; RING_PRODUCT_CLAUSES; RING_1]);;

let RING_ESYMM_TRIVIAL = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ CARD s < k ==> ring_esymm r s x k = ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  SUBGOAL_THEN `{t:K->bool | t SUBSET s /\ t HAS_SIZE k} = {}`
   (fun th -> REWRITE_TAC[th; RING_SUM_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; HAS_SIZE] THEN
  X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:K->bool`; `s:K->bool`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let RING_ESYMM_EMPTY = prove
 (`!(r:A ring) (x:K->A) k.
        ring_esymm r {} x k = if k = 0 then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_ESYMM_0] THEN
  MATCH_MP_TAC RING_ESYMM_TRIVIAL THEN
  REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES] THEN ASM_ARITH_TAC);;

let RING_ESYMM_INSERT = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ ~(a IN s) /\ x a IN ring_carrier r
        ==> ring_esymm r (a INSERT s) x (SUC k) =
            ring_add r (ring_esymm r s x (SUC k))
                       (ring_mul r (x a) (ring_esymm r s x k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  SUBGOAL_THEN
   `{t:K->bool | t SUBSET a INSERT s /\ t HAS_SIZE SUC k} =
    {t | t SUBSET s /\ t HAS_SIZE SUC k} UNION
    IMAGE (\u. a INSERT u) {u | u SUBSET s /\ u HAS_SIZE k}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; HAS_SIZE] THEN
    X_GEN_TAC `t:K->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `(a:K) IN t` THENL
       [DISJ2_TAC THEN EXISTS_TAC `t DELETE (a:K)` THEN
        ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE; SUC_SUB1] THEN
        MAP_EVERY UNDISCH_TAC
         [`(a:K) IN t`; `(t:K->bool) SUBSET a INSERT s`] THEN
        SET_TAC[];
        DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`~((a:K) IN t)`; `(t:K->bool) SUBSET a INSERT s`] THEN
        SET_TAC[]];
      DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC))
      THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(t:K->bool) SUBSET s` THEN SET_TAC[];
        SUBGOAL_THEN `~((a:K) IN u)` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT] THEN
        UNDISCH_TAC `(u:K->bool) SUBSET s` THEN SET_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_POWERSET; FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `t:K->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
     (X_CHOOSE_THEN `u:K->bool` (MP_TAC o CONJUNCT1))) THEN
    UNDISCH_TAC `~((a:K) IN s)` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:K->bool`; `v:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
     (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) MP_TAC)) THEN
    UNDISCH_TAC `~((a:K) IN s)` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_POWERSET; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:K->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM; HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((a:K) IN u)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES]);;

let RING_ESYMM_DELETE = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ a IN s /\ x a IN ring_carrier r
        ==> ring_esymm r s x (SUC k) =
            ring_add r (ring_esymm r (s DELETE a) x (SUC k))
                       (ring_mul r (x a) (ring_esymm r (s DELETE a) x k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(s:K->bool) DELETE a`; `x:K->A`; `a:K`; `k:num`]
        RING_ESYMM_INSERT) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INSERT_DELETE]);;

let RING_ESYMM_1 = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s x 1 = ring_sum r s x`,
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_ESYMM_EMPTY; RING_SUM_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `a:K`; `0`]
        RING_ESYMM_INSERT) THEN
  ASM_REWRITE_TAC[GSYM ONE; RING_ESYMM_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL_RID] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[RING_SUM]);;

let RING_ESYMM_CARD = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s ==> ring_esymm r s x (CARD s) = ring_product r s x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  SUBGOAL_THEN `{t:K->bool | t SUBSET s /\ t HAS_SIZE CARD s} = {s}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; HAS_SIZE] THEN
    X_GEN_TAC `t:K->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    REWRITE_TAC[RING_SUM_SING; RING_PRODUCT]]);;

let RING_ESYMM_IMAGE = prove
 (`!(r:A ring) (f:L->K) (x:K->A) (s:L->bool) k.
        (!i j. i IN s /\ j IN s /\ f i = f j ==> i = j)
        ==> ring_esymm r (IMAGE f s) x k = ring_esymm r s (x o f) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  SUBGOAL_THEN
   `!u. u SUBSET s ==> (IMAGE (f:L->K) u HAS_SIZE k <=> u HAS_SIZE k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ_EQ THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t SUBSET IMAGE (f:L->K) s /\ t HAS_SIZE k} =
    IMAGE (IMAGE f) {u | u SUBSET s /\ u HAS_SIZE k}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `t:K->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; SUBSET_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:L->bool`; `v:L->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
     (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) MP_TAC)) THEN
    UNDISCH_TAC `!i j. i IN s /\ j IN s /\ (f:L->K) i = f j ==> i = j` THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:L->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_IMAGE THEN ASM_MESON_TAC[SUBSET]);;

let RING_ESYMM_LMUL = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) c k.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s (\i. ring_mul r c (x i)) k =
            ring_mul r (ring_pow r c k) (ring_esymm r s x k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_POWERSET; RING_POW; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(\i. c):K->A`; `x:K->A`; `t:K->bool`]
        RING_PRODUCT_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CONST]);;

let RING_ESYMM_NEG = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s (\i. ring_neg r (x i)) k =
            ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                       (ring_esymm r s x k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`;
                 `ring_neg r (ring_1 r):A`; `k:num`] RING_ESYMM_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_1]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_ESYMM_EQ THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1]);;

let RING_ESYMM_IN_SUBRING = prove
 (`!(r:A ring) h (s:K->bool) (x:K->A) k.
        h subring_of r /\ (!i. i IN s ==> x i IN h)
        ==> ring_esymm r s x k IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:K->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_MESON_TAC[SUBSET]);;

let RING_HOMOMORPHISM_ESYMM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (s:K->bool) (x:K->A) k.
        ring_homomorphism(r,r') f /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> f(ring_esymm r s x k) = ring_esymm r' s (f o x) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_esymm] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\t:K->bool. ring_product r t (x:K->A):A`;
    `{t:K->bool | t SUBSET s /\ t HAS_SIZE k}`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_POWERSET; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM; HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Vieta's formulas: the elementary symmetric functions as the coefficients  *)
(* of the product of the linear factors.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_ONE_ADD_ESYMM = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_add r (ring_1 r) (x i)) =
            ring_sum r (0..CARD s) (\k. ring_esymm r s x k)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product r s (\i:K. ring_add r (x i) (ring_1 r)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:K->A`; `(\i. ring_1 r):K->A`; `s:K->bool`]
        RING_PRODUCT_ADD_POWERSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_PRODUCT_1] THEN
  SIMP_TAC[RING_MUL_RID; RING_PRODUCT] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                 `\t:K->bool. ring_product r t (x:K->A):A`]
        RING_SUM_POWERSET_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_esymm]);;

let RING_PRODUCT_SUB_ESYMM = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) y.
        FINITE s /\ y IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_sub r y (x i)) =
            ring_sum r (0..CARD s)
              (\k. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                     (ring_mul r (ring_esymm r s x k)
                                 (ring_pow r y (CARD s - k))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product r s (\i:K. ring_add r (ring_neg r (x i)) y):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(\i. ring_neg r (x i)):K->A`; `(\i. y):K->A`;
                 `s:K->bool`] RING_PRODUCT_ADD_POWERSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                 `\t:K->bool. ring_mul r
                    (ring_product r t (\i. ring_neg r ((x:K->A) i)))
                    (ring_product r (s DIFF t) (\i. y)):A`]
        RING_SUM_POWERSET_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {t:K->bool | t SUBSET s /\ t HAS_SIZE k}
      (\t. ring_mul r (ring_product r t (\i. ring_neg r (x i)))
                      (ring_pow r y (CARD s - k))):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; HAS_SIZE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_DIFF; CARD_DIFF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\t:K->bool. ring_product r t (\i. ring_neg r ((x:K->A) i)):A`;
    `ring_pow r (y:A) (CARD(s:K->bool) - k)`;
    `{t:K->bool | t SUBSET s /\ t HAS_SIZE k}`] RING_SUM_RMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_POWERSET; RING_POW; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ring_esymm] THEN ASM_SIMP_TAC[RING_ESYMM_NEG] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_ESYMM]);;

let RING_PRODUCT_ONE_SUB_ESYMM = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_sub r (ring_1 r) (x i)) =
            ring_sum r (0..CARD s)
              (\k. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                              (ring_esymm r s x k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `ring_1 r:A`]
        RING_PRODUCT_SUB_ESYMM) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[RING_POW_ONE] THEN SIMP_TAC[RING_MUL_RID; RING_ESYMM]);;

(* ------------------------------------------------------------------------- *)
(* The elementary symmetric functions of a disjoint union.                   *)
(* ------------------------------------------------------------------------- *)

let RING_ESYMM_UNION = prove
 (`!(r:A ring) (s:K->bool) (t:K->bool) (x:K->A).
        FINITE s /\ FINITE t /\ DISJOINT s t /\
        (!i. i IN s UNION t ==> x i IN ring_carrier r)
        ==> !k. ring_esymm r (s UNION t) x k =
                ring_sum r (0..k)
                  (\j. ring_mul r (ring_esymm r s x j)
                                  (ring_esymm r t x (k - j)))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[UNION_EMPTY; RING_ESYMM_EMPTY] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `\j. ring_mul r (if j = 0 then ring_1 r else ring_0 r)
                      (ring_esymm r (t:K->bool) (x:K->A) (k - j)):A`;
      `0`; `k:num`] RING_SUM_CLAUSES_LEFT) THEN
    REWRITE_TAC[LE_0; SUB_0] THEN
    SIMP_TAC[RING_MUL_LID; RING_ESYMM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[RING_ADD_RZERO]
     `!(r:A ring) a b. a IN ring_carrier r /\ b = ring_0 r
                       ==> a = ring_add r a b`) THEN
    REWRITE_TAC[RING_ESYMM] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(j = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `0 + 1 <= j` THEN ARITH_TAC;
      SIMP_TAC[RING_MUL_LZERO; RING_ESYMM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~((a:K) IN s UNION t) /\ DISJOINT s (t:K->bool) /\
    (x:K->A) a IN ring_carrier r /\
    (!i. i IN s UNION t ==> x i IN ring_carrier r) /\
    (a INSERT s) UNION t = a INSERT (s UNION t)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`DISJOINT ((a:K) INSERT s) t`; `~((a:K) IN s)`] THEN SET_TAC[];
      UNDISCH_TAC `DISJOINT ((a:K) INSERT s) t` THEN SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(i:K) IN s UNION t` THEN SET_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_ESYMM_0; RING_SUM_CLAUSES_NUMSEG; SUB_REFL] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_ESYMM_INSERT; FINITE_UNION] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_mul r (ring_esymm r ((a:K) INSERT s) (x:K->A) j)
                    (ring_esymm r (t:K->bool) x (SUC k - j)):A`;
    `k:num`] RING_SUM_NUMSEG_SHIFT_SUC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[RING_MUL; RING_ESYMM]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_ESYMM_INSERT; RING_ESYMM_0; SUB_SUC; SUB_0] THEN
  USE_THEN "ih" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) j)
                    (ring_esymm r (t:K->bool) x (SUC k - j)):A`;
    `k:num`] RING_SUM_NUMSEG_SHIFT_SUC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[RING_MUL; RING_ESYMM]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_ESYMM_0; SUB_SUC; SUB_0] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) j)
                    (ring_esymm r (t:K->bool) x (k - j)):A`;
    `(x:K->A) a`; `0..k`] RING_SUM_LMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_ESYMM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(MESON[RING_ADD_ASSOC]
   `!(r:A ring) a b b' c.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ b' = ring_add r b c
        ==> ring_add r (ring_add r a b) c = ring_add r a b'`) THEN
  REWRITE_TAC[RING_SUM] THEN
  CONJ_TAC THENL [SIMP_TAC[RING_MUL; RING_1; RING_ESYMM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC j))
                    (ring_esymm r (t:K->bool) x (k - j)):A`;
    `\j. ring_mul r ((x:K->A) a)
           (ring_mul r (ring_esymm r (s:K->bool) x j)
                       (ring_esymm r (t:K->bool) x (k - j))):A`;
    `0..k`] RING_SUM_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_ESYMM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) (ring_add r u (ring_mul r z v)) w =
    ring_add r (ring_mul r u w) (ring_mul r z (ring_mul r v w))`) THEN
  ASM_REWRITE_TAC[RING_ESYMM]);;

(* ------------------------------------------------------------------------- *)
(* Newton's identities.                                                      *)
(* ------------------------------------------------------------------------- *)

let RING_ESYMM_SUM_DELETE = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ a IN s /\ x a IN ring_carrier r
        ==> ring_sum r (0..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                     (ring_mul r (ring_esymm r s x (k - i))
                                 (ring_pow r (x a) (SUC i)))) =
            ring_mul r (x a) (ring_esymm r (s DELETE a) x k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; SUB_REFL; ring_pow; RING_ESYMM_0] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
           (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC k - i))
                       (ring_pow r (x a) (SUC i))):A`;
    `k:num`] RING_SUM_NUMSEG_SHIFT_SUC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_1; RING_ESYMM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (0..k)
     (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (SUC i))
            (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC k - SUC i))
                        (ring_pow r (x a) (SUC(SUC i))))):A =
    ring_mul r (ring_neg r (x a))
     (ring_sum r (0..k)
       (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
              (ring_mul r (ring_esymm r s x (k - i))
                          (ring_pow r (x a) (SUC i)))))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; RING_NEG; RING_1;
                   RING_ESYMM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[SUB_SUC; ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) (ring_mul r (ring_neg r (ring_1 r)) u)
               (ring_mul r v (ring_mul r z (ring_mul r z w))) =
      ring_mul r (ring_neg r z)
               (ring_mul r u (ring_mul r v (ring_mul r z w)))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_ESYMM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[SUB_0; ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `a:K`; `k:num`]
        RING_ESYMM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring)
      (ring_mul r (ring_1 r)
        (ring_mul r (ring_add r u (ring_mul r z v))
                    (ring_mul r z (ring_1 r))))
      (ring_mul r (ring_neg r z) (ring_mul r z v)) =
    ring_mul r z u`) THEN
  ASM_REWRITE_TAC[RING_ESYMM]);;

let RING_SUM_MUL_ESYMM_DELETE = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> !k. ring_sum r s
                 (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x k)) =
                ring_mul r (ring_of_num r (SUC k))
                           (ring_esymm r s x (SUC k))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[RING_SUM_CLAUSES; RING_ESYMM_EMPTY; NOT_SUC] THEN
    SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `k:num` THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_ESYMM] THEN
  SUBGOAL_THEN `(c INSERT s) DELETE (c:K) = s` SUBST1_TAC THENL
   [UNDISCH_TAC `~((c:K) IN s)` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r s (\a:K. ring_mul r (x a)
                    (ring_esymm r ((c INSERT s) DELETE a) x k)):A =
    ring_sum r s (\a. ring_mul r (x a)
                    (ring_esymm r (c INSERT (s DELETE a)) x k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c INSERT s) DELETE a = (c:K) INSERT (s DELETE a)`
     (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`(a:K) IN s`; `~((c:K) IN s)`] THEN SET_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `k:num` num_CASES)
  THENL
   [REWRITE_TAC[RING_ESYMM_0] THEN
    USE_THEN "ih" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[RING_ESYMM_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ESYMM_INSERT; RING_ESYMM_0] THEN
    REWRITE_TAC[ring_of_num] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:A ring) (ring_mul r z (ring_1 r))
                (ring_mul r (ring_add r (ring_0 r) (ring_1 r)) u) =
      ring_mul r (ring_add r (ring_0 r) (ring_1 r))
                 (ring_add r u (ring_mul r z (ring_1 r)))`) THEN
    ASM_REWRITE_TAC[RING_ESYMM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r s (\a:K. ring_mul r (x a)
                    (ring_esymm r (c INSERT (s DELETE a)) x (SUC m))):A =
    ring_add r
     (ring_sum r s
       (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x (SUC m))))
     (ring_mul r (x c)
       (ring_sum r s
         (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x m))))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o
        rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ESYMM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ESYMM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(s:K->bool) DELETE a`; `x:K->A`; `c:K`;
                   `m:num`] RING_ESYMM_INSERT) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) u (ring_add r v (ring_mul r z w)) =
      ring_add r (ring_mul r u v) (ring_mul r z (ring_mul r u w))`) THEN
    ASM_SIMP_TAC[RING_ESYMM];
    ALL_TAC] THEN
  USE_THEN "ih" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_ESYMM_INSERT] THEN REWRITE_TAC[ring_of_num] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring) (ring_mul r z u)
     (ring_add r
       (ring_mul r (ring_add r (ring_add r n (ring_1 r)) (ring_1 r)) v)
       (ring_mul r z (ring_mul r (ring_add r n (ring_1 r)) u))) =
    ring_mul r (ring_add r (ring_add r n (ring_1 r)) (ring_1 r))
               (ring_add r v (ring_mul r z u))`) THEN
  ASM_REWRITE_TAC[RING_ESYMM; RING_OF_NUM]);;

let RING_ESYMM_NEWTON_SUC = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_mul r (ring_of_num r (SUC k)) (ring_esymm r s x (SUC k)) =
            ring_sum r (0..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                     (ring_mul r (ring_esymm r s x (k - i))
                        (ring_sum r s (\a. ring_pow r (x a) (SUC i)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`]
        RING_SUM_MUL_ESYMM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\a:K. ring_sum r (0..k)
      (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
             (ring_mul r (ring_esymm r s x (k - i))
                         (ring_pow r (x a) (SUC i))))):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_ESYMM_SUM_DELETE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(a:K) (i:num). ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
        (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (k - i))
                    (ring_pow r (x a) (SUC i))):A`;
    `s:K->bool`; `0..k`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_ESYMM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_ESYMM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_1; RING_ESYMM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[]);;

let RING_ESYMM_NEWTON = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_mul r (ring_of_num r k) (ring_esymm r s x k) =
            ring_sum r (1..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                     (ring_mul r (ring_esymm r s x (k - i))
                        (ring_sum r s (\a. ring_pow r (x a) i))))`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `k:num` num_CASES)
  THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; ARITH_EQ; RING_OF_NUM_0] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_ESYMM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ESYMM_NEWTON_SUC] THEN
  SUBGOAL_THEN `1..SUC m = (0+1)..(m+1)` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `0 + 1 = 1`; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_OFFSET] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ADD_SUB; SUC_SUB1; GSYM ADD1; SUB_SUC]);;

let RING_ESYMM_NEWTON_INV = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r) /\
        ring_unit r (ring_of_num r k)
        ==> ring_esymm r s x k =
            ring_mul r (ring_inv r (ring_of_num r k))
             (ring_sum r (1..k)
               (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                      (ring_mul r (ring_esymm r s x (k - i))
                         (ring_sum r s (\a. ring_pow r (x a) i)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `k:num`]
        RING_ESYMM_NEWTON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_OF_NUM; RING_ESYMM;
               RING_MUL_LINV; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Newton's recursion has at most one solution when the integers are         *)
(* regular; so the elementary symmetric functions are then determined by     *)
(* the power sums.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_NEWTON_RECURSION_UNIQUE = prove
 (`!(r:A ring) (p:num->A) (e:num->A) (e':num->A) m.
        e 0 = e' 0 /\
        (!n. 1 <= n /\ n <= m
             ==> e n IN ring_carrier r /\ e' n IN ring_carrier r /\
                 ring_regular r (ring_of_num r n) /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e(n - i)) (p i))) /\
                 ring_mul r (ring_of_num r n) (e' n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e'(n - i)) (p i))))
        ==> !n. n <= m ==> e n = e' n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "rec" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_of_num r n:A`; `(e:num->A) n`;
                 `(e':num->A) n`] RING_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  MAP_EVERY UNDISCH_TAC [`1 <= i`; `(i:num) <= n`; `(n:num) <= m`] THEN
  ARITH_TAC);;

let RING_ESYMM_NEWTON_UNIQUE = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (e:num->A) m.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r) /\
        e 0 = ring_1 r /\
        (!n. 1 <= n /\ n <= m
             ==> e n IN ring_carrier r /\
                 ring_regular r (ring_of_num r n) /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e(n - i))
                            (ring_sum r s (\a. ring_pow r (x a) i)))))
        ==> !n. n <= m ==> e n = ring_esymm r s x n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\i. ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) i):A`;
    `e:num->A`; `ring_esymm r (s:K->bool) (x:K->A)`; `m:num`]
   RING_NEWTON_RECURSION_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_ESYMM_0] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_ESYMM] THEN
  MATCH_MP_TAC RING_ESYMM_NEWTON THEN ASM_REWRITE_TAC[]);;

let RING_ESYMM_EQ_POWER_SUMS = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (t:L->bool) (y:L->A) m.
        FINITE s /\ FINITE t /\
        (!i. i IN s ==> x i IN ring_carrier r) /\
        (!j. j IN t ==> y j IN ring_carrier r) /\
        (!n. 1 <= n /\ n <= m
             ==> ring_regular r (ring_of_num r n) /\
                 ring_sum r s (\i. ring_pow r (x i) n) =
                 ring_sum r t (\j. ring_pow r (y j) n))
        ==> !n. n <= m ==> ring_esymm r s x n = ring_esymm r t y n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_ESYMM_NEWTON_UNIQUE THEN
  ASM_REWRITE_TAC[RING_ESYMM_0; RING_ESYMM] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ESYMM_NEWTON] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`(i:num) <= n`; `(n:num) <= m`] THEN ARITH_TAC;
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The exponential formula: the solution of the recursion                    *)
(*   n e_n = sum_{i=1..n} q_i e_(n-i),   e_0 = 1                             *)
(* as a sum over exponent vectors w with sum_i i w_i = n.                    *)
(* ------------------------------------------------------------------------- *)

let NSUM_WEIGHTED_TERM_LE = prove
 (`!(w:num->num) N n i.
        nsum (1..N) (\i. i * w i) <= n /\ i IN 1..N ==> w i <= n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. i * (w:num->num) i`; `n:num`; `1..N`]
        NSUM_POS_BOUND) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `i IN 1..N` THEN REWRITE_TAC[IN_NUMSEG] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  ARITH_TAC);;

let FINITE_WEIGHTED_MULTIPLICITIES = prove
 (`!N n. FINITE {w:num->num | (!i. ~(i IN 1..N) ==> w i = 0) /\
                              nsum (1..N) (\i. i * w i) <= n}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w:num->num | (!i. i IN 1..N ==> w i IN 0..n) /\
                  (!i. ~(i IN 1..N) ==> w i = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:num->num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC NSUM_WEIGHTED_TERM_LE THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[]);;

let RING_EXPONENTIAL_SHIFT = prove
 (`!(r:A ring) (f:num->num->A) (q:A) N n i.
        i IN 1..N /\ i <= n /\ n <= N /\ q IN ring_carrier r /\
        (!m. m <= N ==> f i m IN ring_carrier r) /\
        (!m. SUC m <= N
             ==> ring_mul r (ring_of_num r (i * SUC m)) (f i (SUC m)) =
                 ring_mul r q (f i m))
        ==> ring_sum r
             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                  nsum (1..N) (\j. j * w j) = n}
             (\w. ring_mul r (ring_of_num r (i * w i))
                             (ring_product r (1..N) (\j. f j (w j)))) =
            ring_mul r q
             (ring_sum r
               {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) = n - i}
               (\w. ring_product r (1..N) (\j. f j (w j))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "f2")))))) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) <= n - i}` THEN
    REWRITE_TAC[FINITE_WEIGHTED_MULTIPLICITIES] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r
     {w:num->num | ((!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) = n) /\ ~(w i = 0)}
     (\w. ring_mul r (ring_of_num r (i * w i))
            (ring_product r (1..N) (\j. (f:num->num->A) j (w j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
    X_GEN_TAC `w:num->num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_CLAUSES; RING_OF_NUM_0] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\(w:num->num) j. if j = i then w j - 1 else w j` THEN
  EXISTS_TAC `\(w:num->num) j. if j = i then w j + 1 else w j` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:num->num` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `(\j. j * (if j = i then (v:num->num) j + 1 else v j)) =
        (\j. j * v j + (if j = i then i else 0))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[NSUM_ADD; FINITE_NUMSEG; NSUM_DELTA] THEN
      UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
      ARITH_TAC;
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_SUB]];
    ALL_TAC] THEN
  X_GEN_TAC `w:num->num` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    MATCH_MP_TAC(ARITH_RULE `(a:num) + i = n ==> a = n - i`) THEN
    SUBGOAL_THEN
     `nsum (1..N) (\j. j * (if j = i then (w:num->num) j - 1 else w j)) + i =
      nsum (1..N) (\j. j * (if j = i then w j - 1 else w j) +
                       (if j = i then i else 0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[NSUM_ADD; FINITE_NUMSEG; NSUM_DELTA]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `~((w:num->num) i = 0)` THEN
      SPEC_TAC(`(w:num->num) i`,`a:num`) THEN INDUCT_TAC THEN
      REWRITE_TAC[SUC_SUB1; NOT_SUC] THEN ARITH_TAC;
      ARITH_TAC];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((w:num->num) i = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. (w:num->num) i = SUC m` (X_CHOOSE_TAC `m:num`) THENL
   [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `SUC m <= N /\ m <= N` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `SUC m <= N ==> SUC m <= N /\ m <= N`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    TRANS_TAC LE_TRANS `n:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NSUM_WEIGHTED_TERM_LE THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `pr = ring_product r ((1..N) DELETE i)
           (\j. (f:num->num->A) j ((w:num->num) j))` THEN
  SUBGOAL_THEN `(pr:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product r (1..N) (\j. (f:num->num->A) j ((w:num->num) j)) =
    ring_mul r (f i (SUC m)) pr /\
    ring_product r (1..N) (\j. f j (if j = i then w j - 1 else w j)) =
    ring_mul r (f i m) pr`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `i:num`;
                     `\j. (f:num->num->A) j ((w:num->num) j)`;
                     `(1..N) DELETE i`] (CONJUNCT2 RING_PRODUCT_CLAUSES)) THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; IN_DELETE; INSERT_DELETE];
      MP_TAC(ISPECL [`r:A ring`; `i:num`;
                     `\j. (f:num->num->A) j
                            (if j = i then (w:num->num) j - 1 else w j)`;
                     `(1..N) DELETE i`] (CONJUNCT2 RING_PRODUCT_CLAUSES)) THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; IN_DELETE; INSERT_DELETE;
                   SUC_SUB1] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "pr" THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_DELETE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "f2" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_mul r q ((f:num->num->A) i m)) pr` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_OF_NUM]]);;

let RING_EXPONENTIAL_RECURSION = prove
 (`!(r:A ring) (q:num->A) (f:num->num->A) N.
        (!i m. 1 <= i /\ i <= N /\ m <= N ==> f i m IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= N
             ==> q i IN ring_carrier r /\ f i 0 = ring_1 r) /\
        (!i m. 1 <= i /\ i <= N /\ SUC m <= N
               ==> ring_mul r (ring_of_num r (i * SUC m)) (f i (SUC m)) =
                   ring_mul r (q i) (f i m))
        ==> ring_sum r
             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                  nsum (1..N) (\j. j * w j) = 0}
             (\w. ring_product r (1..N) (\j. f j (w j))) = ring_1 r /\
            !n. 1 <= n /\ n <= N
                ==> ring_mul r (ring_of_num r n)
                     (ring_sum r
                       {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                            nsum (1..N) (\j. j * w j) = n}
                       (\w. ring_product r (1..N) (\j. f j (w j)))) =
                    ring_sum r (1..n)
                     (\i. ring_mul r (q i)
                           (ring_sum r
                             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                                  nsum (1..N) (\j. j * w j) = n - i}
                             (\w. ring_product r (1..N) (\j. f j (w j)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "q0") (LABEL_TAC "f2"))) THEN
  SUBGOAL_THEN
   `!n. FINITE {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                             nsum (1..N) (\j. j * w j) = n}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) <= n}` THEN
    REWRITE_TAC[FINITE_WEIGHTED_MULTIPLICITIES] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) = 0} = {(\j. 0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:num->num` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING; NSUM_EQ_0_IFF_NUMSEG; MULT_EQ_0] THEN
      REWRITE_TAC[FUN_EQ_THM; IN_NUMSEG] THEN EQ_TAC THENL
       [STRIP_TAC THEN X_GEN_TAC `j:num` THEN
        ASM_CASES_TAC `1 <= j /\ j <= N` THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `1 <= j /\ j <= N` THEN ARITH_TAC;
          ASM_SIMP_TAC[]];
        SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_SING; RING_PRODUCT] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r
     {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                   nsum (1..N) (\j. j * w j) = n}
     (\w. ring_sum r (1..N)
           (\i. ring_mul r (ring_of_num r (i * w i))
                  (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:num->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `\i. ring_of_num r (i * (w:num->num) i):A`;
      `ring_product r (1..N) (\j. (f:num->num->A) j ((w:num->num) j))`;
      `1..N`] RING_SUM_RMUL) THEN
    REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM; RING_PRODUCT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\i. i * (w:num->num) i`; `1..N`]
          RING_OF_NUM_NSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(w:num->num) (i:num). ring_mul r (ring_of_num r (i * w i))
        (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))`;
    `{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                   nsum (1..N) (\j. j * w j) = n}`;
    `1..N`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_NUM; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..n)
     (\i. ring_sum r
       {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                     nsum (1..N) (\j. j * w j) = n}
       (\w. ring_mul r (ring_of_num r (i * w i))
              (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SUBSET_NUMSEG; LE_REFL] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `w:num->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:num->num) i = 0` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\j. j * (w:num->num) j`; `n:num`; `1..N`]
            NSUM_POS_BOUND) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; LE_REFL] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN
      UNDISCH_TAC `~(1 <= i /\ i <= n)` THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(w:num->num) i`,`a:num`) THEN INDUCT_TAC THEN
      REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[MULT_CLAUSES; RING_OF_NUM_0] THEN
      SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i:num) <= N` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(i:num) <= n`; `(n:num) <= N`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_EXPONENTIAL_SHIFT THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let RING_EXPONENTIAL_FORMULA = prove
 (`!(r:A ring) (q:num->A) (e:num->A) N.
        (!i. 1 <= i /\ i <= N
             ==> q i IN ring_carrier r /\ ring_unit r (ring_of_num r i)) /\
        e 0 = ring_1 r /\
        (!n. 1 <= n /\ n <= N
             ==> e n IN ring_carrier r /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n) (\i. ring_mul r (q i) (e (n - i))))
        ==> !n. n <= N
                ==> e n =
                    ring_sum r
                     {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                          nsum (1..N) (\j. j * w j) = n}
                     (\w. ring_product r (1..N)
                           (\j. ring_mul r
                                 (ring_pow r
                                   (ring_mul r (ring_inv r (ring_of_num r j))
                                               (q j))
                                   (w j))
                                 (ring_inv r (ring_of_num r (FACT (w j))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qu")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:num->A`;
    `\j m. ring_mul r
            (ring_pow r (ring_mul r (ring_inv r (ring_of_num r j))
                                    ((q:num->A) j)) m)
            (ring_inv r (ring_of_num r (FACT m))):A`;
    `N:num`] RING_EXPONENTIAL_RECURSION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; RING_INV; RING_OF_NUM];
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        REWRITE_TAC[ring_pow; FACT; RING_OF_NUM_1; RING_INV_1] THEN
        SIMP_TAC[RING_MUL_LID; RING_1]];
      MAP_EVERY X_GEN_TAC [`i:num`; `m:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[FACT; ring_pow; RING_OF_NUM_MUL] THEN
      SIMP_TAC[RING_INV_MUL; RING_OF_NUM] THEN
      SUBGOAL_THEN
       `ring_mul r (ring_of_num r i) (ring_inv r (ring_of_num r i)):A =
        ring_1 r /\
        ring_mul r (ring_of_num r (SUC m))
                   (ring_inv r (ring_of_num r (SUC m))):A = ring_1 r`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_RINV THENL
         [USE_THEN "qu" (MP_TAC o SPEC `i:num`);
          USE_THEN "qu" (MP_TAC o SPEC `SUC m`)] THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; SIMP_TAC[]]);
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) a a' = ring_1 r /\ ring_mul r b b' = ring_1 r
        ==> ring_mul r (ring_mul r a b)
                (ring_mul r (ring_mul r (ring_mul r a' q) u)
                            (ring_mul r b' v)) =
            ring_mul r q (ring_mul r u v)`) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_INV; RING_POW; RING_MUL]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "grec")) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "rec" (MP_TAC o SPEC `n:num`) THEN
  REMOVE_THEN "grec" (MP_TAC o SPEC `n:num`) THEN
  REMOVE_THEN "qu" (MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IMP_REGULAR o CONJUNCT2) THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_of_num r n:A`] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  MAP_EVERY UNDISCH_TAC [`1 <= i`; `(i:num) <= n`; `(n:num) <= N`] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The elementary symmetric functions, and the product of the 1 - x i, as    *)
(* sums of monomials in the power sums.                                      *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_WEIGHTED_MULTIPLICITIES = prove
 (`!(r:A ring) (f:(num->num)->A) N M.
        ring_sum r {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) <= M} f =
        ring_sum r (0..M)
         (\n. ring_sum r {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                              nsum (1..N) (\j. j * w j) = n} f)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\w:num->num. nsum (1..N) (\j. j * w j)`;
    `f:(num->num)->A`;
    `{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                   nsum (1..N) (\j. j * w j) <= M}`] RING_SUM_IMAGE_GEN) THEN
  REWRITE_TAC[FINITE_WEIGHTED_MULTIPLICITIES] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..M)
     (\n. ring_sum r
           {w:num->num | w IN {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                                   nsum (1..N) (\j. j * w j) <= M} /\
                         nsum (1..N) (\j. j * w j) = n}
           (f:(num->num)->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_NUMSEG]) THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:num->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `nsum (1..N) (\j. j * (w:num->num) j) = n` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [SUBSET] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE[IN_NUMSEG])
       (ASSUME_TAC o REWRITE_RULE[IN_IMAGE; IN_ELIM_THM;
                                  NOT_EXISTS_THM])) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(SMT[RING_SUM_CLAUSES]
       `!(r:A ring) (f:(num->num)->A) u.
            u = {} ==> ring_sum r u f = ring_0 r`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `w:num->num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:num->num` o
                    check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[]]]);;

let RING_ESYMM_POWER_SUM_EXPANSION = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) N.
        FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= N ==> ring_unit r (ring_of_num r i))
        ==> !n. n <= N
                ==> ring_esymm r s x n =
                    ring_sum r
                     {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                          nsum (1..N) (\j. j * w j) = n}
                     (\w. ring_product r (1..N)
                           (\j. ring_mul r
                                 (ring_pow r
                                   (ring_mul r (ring_inv r (ring_of_num r j))
                                     (ring_mul r
                                       (ring_pow r (ring_neg r (ring_1 r))
                                                   (j - 1))
                                       (ring_sum r s
                                         (\a. ring_pow r (x a) j))))
                                   (w j))
                                 (ring_inv r (ring_of_num r (FACT (w j))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (j - 1))
           (ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) j)):A`;
    `ring_esymm r (s:K->bool) (x:K->A)`; `N:num`]
   RING_EXPONENTIAL_FORMULA) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ESYMM_0; RING_ESYMM; RING_MUL; RING_POW; RING_NEG;
               RING_1; RING_SUM] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ESYMM_NEWTON] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) u (ring_mul r v w) =
    ring_mul r (ring_mul r u w) v`) THEN
  SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_ESYMM; RING_SUM]);;

let RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION = prove
 (`!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= CARD s ==> ring_unit r (ring_of_num r i))
        ==> ring_product r s (\a. ring_sub r (ring_1 r) (x a)) =
            ring_sum r
             {w | (!j. ~(j IN 1..CARD s) ==> w j = 0) /\
                  nsum (1..CARD s) (\j. j * w j) <= CARD s}
             (\w. ring_product r (1..CARD s)
                   (\j. ring_mul r
                         (ring_pow r
                           (ring_mul r (ring_inv r (ring_of_num r j))
                             (ring_neg r
                               (ring_sum r s (\a. ring_pow r (x a) j))))
                           (w j))
                         (ring_inv r (ring_of_num r (FACT (w j))))))`,
  let lemma = prove
   (`!(r:A ring) (s:K->bool) (x:K->A) k.
          FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r)
          ==> ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                (ring_sum r s (\a. ring_pow r (ring_neg r (x a)) (SUC k))) =
              ring_neg r (ring_sum r s (\a. ring_pow r (x a) (SUC k)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum r s (\a:K. ring_pow r (ring_neg r (x a)) (SUC k)):A =
      ring_sum r s (\a. if EVEN(SUC k) then ring_pow r (x a) (SUC k)
                        else ring_neg r (ring_pow r (x a) (SUC k)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_POW_NEG]; ALL_TAC] THEN
    SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE] THEN
    REWRITE_TAC[EVEN] THEN ASM_CASES_TAC `EVEN k` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_SUM_NEG; RING_POW; RING_MUL_LID; RING_NEG; RING_SUM];
      ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1; RING_SUM]]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `\a. ring_neg r ((x:K->A) a):A`]
        RING_PRODUCT_ONE_ADD_ESYMM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_WEIGHTED_MULTIPLICITIES] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[] THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j. ring_neg r
          (ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) j)):A`;
    `ring_esymm r (s:K->bool) (\a. ring_neg r ((x:K->A) a))`;
    `CARD(s:K->bool)`] RING_EXPONENTIAL_FORMULA) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ESYMM_0; RING_ESYMM; RING_NEG; RING_SUM] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `\a. ring_neg r ((x:K->A) a):A`;
                 `n:num`] RING_ESYMM_NEWTON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `i:num` num_CASES)
  THENL [UNDISCH_TAC `1 <= 0` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `x:K->A`; `k:num`] lemma) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) u (ring_mul r v w) =
    ring_mul r (ring_mul r u w) v`) THEN
  ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_ESYMM; RING_SUM]);;
