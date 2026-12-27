(* ========================================================================= *)
(* p-th powers of elements close to 1 in a ring in which p = u t^ee.         *)
(*                                                                           *)
(* Let r be a ring with a regular element t such that the prime number p is  *)
(* u t^ee for a unit u, and let n satisfy (p - 1) n > ee. If the ideals      *)
(* (t^m) meet in 0, the p-th power map is injective on 1 + (t^n)             *)
(* (RING_PTH_POWER_INJECTIVE_NEAR_ONE), so the only x with x^p = 1 and       *)
(* x - 1 IN (t^n) is 1 (RING_PTH_ROOT_OF_UNITY_NEAR_ONE): the classical fact *)
(* that a p-th root of unity x <> 1 of a p-adic field has                    *)
(* v(x - 1) = v(p)/(p - 1). If r is complete for the ideal (t), every        *)
(* element of 1 + p (t^n) is (1 + y)^p for exactly one y in (t^n)            *)
(* (RING_PTH_ROOT_NEAR_ONE): the p-th power map on the principal units of    *)
(* level n > ee/(p - 1) (Serre, Local Fields).                               *)
(*                                                                           *)
(* The theorems are first proved for a decreasing chain of ideals fl 0 = r,  *)
(* fl 1, .. with fl m * fl n inside fl (m + n) on which p shifts the levels  *)
(* by ee, in place of the chain of the (t^m)                                 *)
(* (RING_FILTRATION_PTH_POWER_INJECTIVE,                                     *)
(* RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL,                                *)
(* RING_FILTRATION_PTH_ROOT_EXISTS). The chain is a variable                 *)
(* fl:num->C->bool, and its properties are hypotheses of each theorem.       *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/ring_completion.ml";;

(* ------------------------------------------------------------------------- *)
(* Filtrations. A filtration of a ring c is here a chain fl:num->C->bool of  *)
(* ideals with fl 0 = c, fl (SUC m) inside fl m and fl m * fl n inside       *)
(* fl (m + n); it is separated if the fl m meet in 0, and c is complete for  *)
(* it if every sequence s with s (SUC j) - s j IN fl j has a limit. The      *)
(* prime p shifts the levels by ee if p fl m lies in fl (m + ee), every      *)
(* element of fl (m + ee) is p times an element of fl m, and p x in          *)
(* fl (m + ee) implies x in fl m. These properties are hypotheses of the     *)
(* theorems that follow, each as far as it is needed. First: a chain of sets *)
(* that decreases from each level to the next is antitone                    *)
(* (SUBSET_CHAIN_ANTIMONO), and z^k lies in fl (k m) for z in fl m.          *)
(* ------------------------------------------------------------------------- *)

let SUBSET_CHAIN_ANTIMONO = prove
 (`!(fl:num->C->bool).
        (!m. fl (SUC m) SUBSET fl m)
        ==> !m n. m <= n ==> fl n SUBSET fl m`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[SUBSET_TRANS]);;

let RING_FILTRATION_POW_IN = prove
 (`!(c:C ring) (fl:num->C->bool) m z k.
        fl 0 = ring_carrier c /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        z IN fl m
        ==> ring_pow c z k IN fl (k * m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ring_pow; MULT_CLAUSES; RING_1];
    REWRITE_TAC[ring_pow; MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two p-th powers near 1. For x in 1 + fl n and y with    *)
(* y - x in fl m, where n <= m and (p - 1) n > ee, the binomial theorem in   *)
(* the form (a + b)^p = a^p + p b (a^(p-1) + b g) + b^p                      *)
(* (RING_PRIME_POW_ADD_SPLIT of Library/ringtheory.ml) gives                 *)
(* y^p - x^p = p ((y - x) + s) + q with s in fl (m + 1) and q in             *)
(* fl (m + 1 + ee) (RING_FILTRATION_PTH_POWER_SUB). Hence the p-th power map *)
(* is injective on 1 + fl n, if p x in fl (m + ee) implies x in fl m and the *)
(* chain is separated (RING_FILTRATION_PTH_POWER_INJECTIVE): when x^p = y^p, *)
(* y - x in fl m implies y - x in fl (m + 1), so y - x lies in every fl m.   *)
(* In particular a p-th root of unity in 1 + fl n is 1.                      *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_POWER_SUB = prove
 (`!(c:C ring) p ee (fl:num->C->bool) m n x y.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        ee < (p - 1) * n /\ n <= m /\
        x IN ring_carrier c /\ y IN ring_carrier c /\
        ring_sub c x (ring_1 c) IN fl n /\ ring_sub c y x IN fl m
        ==> ?s q. s IN fl (SUC m) /\ q IN fl (SUC m + ee) /\
                  ring_sub c (ring_pow c y p) (ring_pow c x p) =
                  ring_add c (ring_mul c (ring_of_num c p)
                               (ring_add c (ring_sub c y x) s)) q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "prime fl0 ideal chain mul lt nm x y x1 yx" THEN
  SUBGOAL_THEN `!m n x. m <= n /\ x IN (fl:num->C->bool) n ==> x IN fl m`
  (LABEL_TAC "anti") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; GSYM SUBSET] THEN
    MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC m <= m + n /\ SUC m + ee <= p * m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(n = 0) /\ (p - 1) * n <= (p - 1) * m /\ p * m = m + (p - 1) * m`
    MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ee < (p - 1) * 0` THEN REWRITE_TAC[MULT_CLAUSES; LT];
        SUBGOAL_THEN `p = SUC(p - 1)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
          REWRITE_TAC[MULT_CLAUSES; ADD_SYM]]];
      UNDISCH_TAC `ee < (p - 1) * n` THEN UNDISCH_TAC `n:num <= m` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c y x:C IN ring_carrier c /\ y = ring_add c x (ring_sub c y x)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN RING_TAC;
    ABBREV_TAC `d:C = ring_sub c y x` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `x:C`; `d:C`]
    RING_PRIME_POW_ADD_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul c d (ring_add c (ring_sub c (ring_pow c x (p - 1)) (ring_1 c))
                              (ring_mul c d g)):C`;
    `ring_pow c d p:C`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "anti" MATCH_MP_TAC THEN EXISTS_TAC `m + n:num` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "mul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `(fl:num->C->bool) n`; `x:C`; `ring_1 c:C`;
                     `p - 1`] RING_POW_SUB_IN_IDEAL) THEN
      ASM_REWRITE_TAC[RING_1; RING_POW_ONE];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "anti" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[]];
    USE_THEN "anti" MATCH_MP_TAC THEN EXISTS_TAC `p * m:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_FILTRATION_POW_IN THEN ASM_REWRITE_TAC[];
    W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM]]);;

let RING_FILTRATION_PTH_POWER_INJECTIVE = prove
 (`!(c:C ring) p ee (fl:num->C->bool) n x y.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        ee < (p - 1) * n /\
        x IN ring_carrier c /\ ring_sub c x (ring_1 c) IN fl n /\
        y IN ring_carrier c /\ ring_sub c y (ring_1 c) IN fl n /\
        ring_pow c x p = ring_pow c y p
        ==> x = y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "prime fl0 ideal chain mul pdiv sep lt x x1 y y1 eq" THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[GSYM SUBSET; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. ring_sub c y x IN (fl:num->C->bool) (n + d)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN
      EXISTS_TAC `ring_1 c:C` THEN ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                   `n + d:num`; `n:num`; `x:C`; `y:C`]
      RING_FILTRATION_PTH_POWER_SUB) THEN
    REMOVE_THEN "sep" (K ALL_TAC) THEN
    ASM_SIMP_TAC[LE_ADD; RING_SUB_REFL; RING_POW; ADD_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C` (X_CHOOSE_THEN `q:C`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "split"))))) THEN
    SUBGOAL_THEN `(s:C) IN ring_carrier c /\ q IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THENL
       [EXISTS_TAC `SUC(n + d)`; EXISTS_TAC `SUC((n + d) + ee)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add c (ring_sub c y x) s:C IN fl (SUC(n + d))` MP_TAC THENL
     [REMOVE_THEN "pdiv" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB; ADD_CLAUSES] THEN
      SUBGOAL_THEN
       `ring_mul c (ring_of_num c p) (ring_add c (ring_sub c y x) s):C =
        ring_neg c q`
      SUBST1_TAC THENL
       [USE_THEN "split" (MP_TAC o SYM) THEN
        W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
        ASM_SIMP_TAC[RING_OF_NUM; RING_POW];
        ASM_SIMP_TAC[IN_RING_IDEAL_NEG]];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub c y x:C = ring_sub c (ring_add c (ring_sub c y x) s) s`
      SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_SUB]]];
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `ring_sub c y x:C = ring_0 c` MP_TAC THENL
     [REMOVE_THEN "sep" MATCH_MP_TAC THEN X_GEN_TAC `m:num` THEN
      USE_THEN "chain" (MP_TAC o SPECL [`m:num`; `n + m:num`] o
        MATCH_MP SUBSET_CHAIN_ANTIMONO) THEN
      REWRITE_TAC[LE_ADDR; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "sep" (K ALL_TAC) THEN ASM_SIMP_TAC[RING_SUB_EQ_0]]]);;

let RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL = prove
 (`!(c:C ring) p ee (fl:num->C->bool) n u.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        ee < (p - 1) * n /\
        u IN ring_carrier c /\ ring_sub c u (ring_1 c) IN fl n /\
        ring_pow c u p = ring_1 c
        ==> u = ring_1 c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_FILTRATION_PTH_POWER_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`; `n:num`] THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE] THEN
  SIMP_TAC[RING_SUB_REFL; RING_1] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a ring that is complete for the filtration, 1 + y is a unit for y in   *)
(* fl 1, and its inverse is as close to 1 as 1 + y is: the inverse is the    *)
(* fixed point of w |-> 1 - y w (RING_IDEAL_CHAIN_CONTRACTION of             *)
(* Algebra/ring_completion.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_UNIT_ONE_ADD = prove
 (`!(c:C ring) (fl:num->C->bool) y.
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        (!s. (!j. s j IN ring_carrier c) /\
             (!j. ring_sub c (s(SUC j)) (s j) IN fl j)
             ==> ?a. a IN ring_carrier c /\ !j. ring_sub c a (s j) IN fl j) /\
        y IN fl 1
        ==> ?w. w IN ring_carrier c /\
                ring_mul c (ring_add c (ring_1 c) y) w = ring_1 c /\
                !n. y IN fl n ==> ring_sub c w (ring_1 c) IN fl n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `fl:num->C->bool`;
    `\w:C. ring_sub c (ring_1 c) (ring_mul c y w)`; `ring_1 c:C`; `1`]
   RING_IDEAL_CHAIN_CONTRACTION) THEN
  SUBGOAL_THEN
   `!w x:C. w IN ring_carrier c /\ x IN ring_carrier c
        ==> ring_sub c (ring_sub c (ring_1 c) (ring_mul c y w)) (ring_1 c) =
            ring_neg c (ring_mul c y w) /\
            ring_sub c (ring_sub c (ring_1 c) (ring_mul c y w))
                       (ring_sub c (ring_1 c) (ring_mul c y x)) =
            ring_neg c (ring_mul c y (ring_sub c w x)) /\
            (ring_sub c (ring_1 c) (ring_mul c y w) = w <=>
             ring_mul c (ring_add c (ring_1 c) y) w = ring_1 c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRY EQ_TAC THEN RING_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1; IN_RING_IDEAL_NEG;
                   IN_RING_IDEAL_RMUL];
      REWRITE_TAC[ARITH_RULE `SUC m = 1 + m`] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_NEG]];
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul c (ring_add c (ring_1 c) y) w = ring_1 c /\
      ring_sub c w (ring_1 c):C = ring_neg c (ring_mul c y w)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_sub c (ring_1 c) (ring_mul c y w):C = w` THEN
      REPEAT STRIP_TAC THEN RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_RMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* Lifting an approximate root of (1 + y)^p = 1 + p z by one level, a Newton *)
(* step: a y with error in fl (n + j + 1 + ee) is improved by an element of  *)
(* fl (n + j + 1) to one with error in fl (n + j + 2 + ee); the better one   *)
(* is y - ((1 + y)^p - 1 - p z)/p.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOT_LIFT = prove
 (`!(c:C ring) p ee (fl:num->C->bool) n z j y.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN fl m ==> ring_mul c (ring_of_num c p) x IN fl (m + ee)) /\
        (!m x. x IN fl (m + ee)
               ==> ?q. q IN fl m /\ ring_mul c (ring_of_num c p) q = x) /\
        ee < (p - 1) * n /\ z IN fl n /\ y IN fl n /\
        ring_sub c (ring_pow c (ring_add c (ring_1 c) y) p)
                   (ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z))
        IN fl ((n + j + 1) + ee)
        ==> ?y'. y' IN fl n /\ ring_sub c y' y IN fl (n + j + 1) /\
                 ring_sub c (ring_pow c (ring_add c (ring_1 c) y') p)
                            (ring_add c (ring_1 c)
                                        (ring_mul c (ring_of_num c p) z))
                 IN fl ((n + j + 2) + ee)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "prime fl0 ideal chain mul pmul pquot lt zn yn approx" THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[GSYM SUBSET; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "pquot" (fun th ->
    USE_THEN "approx" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q"))) THEN
  SUBGOAL_THEN `(q:C) IN (fl:num->C->bool) n` ASSUME_TAC THENL
   [USE_THEN "chain" (MP_TAC o SPECL [`n:num`; `n + j + 1`] o
      MATCH_MP SUBSET_CHAIN_ANTIMONO) THEN
    REWRITE_TAC[LE_ADD; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:C) IN ring_carrier c /\ z IN ring_carrier c /\ q IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sub c y q:C` THEN ASM_SIMP_TAC[IN_RING_IDEAL_SUB] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                 `n + j + 1`; `n:num`; `ring_add c (ring_1 c) y:C`;
                 `ring_add c (ring_1 c) (ring_sub c y q):C`]
    RING_FILTRATION_PTH_POWER_SUB) THEN
  SUBGOAL_THEN
   `ring_sub c (ring_sub c y q) y:C = ring_neg c q /\
    ring_sub c (ring_add c (ring_1 c) y) (ring_1 c) = y /\
    ring_sub c (ring_add c (ring_1 c) (ring_sub c y q))
               (ring_add c (ring_1 c) y) = ring_neg c q`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_1; IN_RING_IDEAL_NEG; LE_ADD]] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C` (X_CHOOSE_THEN `q':C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "split"))))) THEN
  SUBGOAL_THEN `(s:C) IN ring_carrier c /\ q' IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THENL
     [EXISTS_TAC `SUC(n + j + 1)`; EXISTS_TAC `SUC(n + j + 1) + ee`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c (ring_pow c (ring_add c (ring_1 c) (ring_sub c y q)) p)
               (ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z)):C =
    ring_add c (ring_mul c (ring_of_num c p) s) q'`
  SUBST1_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["q"; "split"] THEN
    REWRITE_TAC[IMP_IMP] THEN W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
    ASM_SIMP_TAC[RING_POW; RING_ADD; RING_SUB; RING_1; RING_MUL;
                 RING_OF_NUM];
    REWRITE_TAC[ARITH_RULE `(n + j + 2) + ee = SUC(n + j + 1) + ee`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every 1 + p z with z in fl n is (1 + y)^p for exactly one y in fl n, when *)
(* (p - 1) n > ee and the ring is separated and complete for the filtration. *)
(* The root is the limit of the sequence that RING_FILTRATION_PTH_ROOT_LIFT  *)
(* gives, started at y = z. It is the only one, since the p-th power map is  *)
(* injective on 1 + fl n (RING_FILTRATION_PTH_POWER_INJECTIVE).              *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOT_EXISTS =
  let lemma1 = RING_RULE
   `ring_sub c (ring_add c (ring_1 c) a) (ring_1 c) = a:C`
  and lemma2 = RING_RULE
   `ring_sub c (ring_add c (ring_1 c) a) (ring_add c (ring_1 c) b) =
    ring_sub c a b:C`
  and lemma3 = RING_RULE `(a:C) = ring_add c (ring_sub c a b) b`
  and lemma4 = RING_RULE
   `ring_sub c aa tt =
    ring_add c (ring_sub c aa bb) (ring_sub c bb tt):C` in
  prove
 (`!(c:C ring) p ee (fl:num->C->bool) n z.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN fl m ==> ring_mul c (ring_of_num c p) x IN fl (m + ee)) /\
        (!m x. x IN fl (m + ee)
               ==> ?q. q IN fl m /\ ring_mul c (ring_of_num c p) q = x) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        (!s. (!j. s j IN ring_carrier c) /\
             (!j. ring_sub c (s(SUC j)) (s j) IN fl j)
             ==> ?a. a IN ring_carrier c /\ !j. ring_sub c a (s j) IN fl j) /\
        ee < (p - 1) * n /\ z IN fl n
        ==> ?!y. y IN fl n /\
                 ring_pow c (ring_add c (ring_1 c) y) p =
                 ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "prime fl0 ideal chain mul pmul pquot pdiv sep lim lt zn" THEN
  REMOVE_THEN "sep" (fun sep ->
  SUBGOAL_THEN `!m n. m <= n ==> (fl:num->C->bool) n SUBSET fl m`
  (LABEL_TAC "anti") THENL
   [MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[GSYM SUBSET; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`y:C`; `y':C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier c /\ (y':C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`; `n:num`;
                   `ring_add c (ring_1 c) y:C`; `ring_add c (ring_1 c) y':C`]
      RING_FILTRATION_PTH_POWER_INJECTIVE) THEN
    ASM_REWRITE_TAC[sep] THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; RING_ADD_LCANCEL; lemma1]] THEN
  MP_TAC(ISPECL
   [`\j y. y IN (fl:num->C->bool) n /\
           ring_sub c (ring_pow c (ring_add c (ring_1 c) y) p)
                      (ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z))
           IN fl ((n + j + 1) + ee)`;
    `\j (y:C) y'. ring_sub c y' y IN (fl:num->C->bool) (n + j + 1)`]
   DEPENDENT_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                     `n:num`; `n:num`; `ring_1 c:C`;
                     `ring_add c (ring_1 c) z:C`]
        RING_FILTRATION_PTH_POWER_SUB) THEN
      ASM_SIMP_TAC[LE_REFL; RING_1; RING_ADD; RING_SUB_REFL; IN_RING_IDEAL_0;
                   RING_POW_ONE; lemma1] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:C` (X_CHOOSE_THEN `q:C`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "split"))))) THEN
      SUBGOAL_THEN `(s:C) IN ring_carrier c /\ q IN ring_carrier c`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THENL
         [EXISTS_TAC `SUC n`; EXISTS_TAC `SUC n + ee`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub c (ring_pow c (ring_add c (ring_1 c) z) p)
                   (ring_add c (ring_1 c)
                               (ring_mul c (ring_of_num c p) z)):C =
        ring_add c (ring_mul c (ring_of_num c p) s) q`
      SUBST1_TAC THENL
       [REMOVE_THEN "split" MP_TAC THEN
        W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
        ASM_SIMP_TAC[RING_POW; RING_ADD; RING_1; RING_OF_NUM];
        REWRITE_TAC[ARITH_RULE `(n + 0 + 1) + ee = SUC n + ee`] THEN
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "pmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`j:num`; `y:C`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                     `n:num`; `z:C`; `j:num`; `y:C`]
        RING_FILTRATION_PTH_ROOT_LIFT) THEN
      ASM_REWRITE_TAC[ARITH_RULE `n + SUC j + 1 = n + j + 2`] THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:num->C`
     (CONJUNCTS_THEN2 (LABEL_TAC "approx") (LABEL_TAC "step")))] THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `s:num->C`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN GEN_TAC THEN
    REMOVE_THEN "step" (MP_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "anti" (MP_TAC o SPECL [`j:num`; `n + j + 1`]) THEN
    REWRITE_TAC[ARITH_RULE `j <= n + j + 1`] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:C` THEN CONJ_TAC THENL
   [MP_TAC(INST [`(s:num->C) n`,`b:C`] lemma3) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`;
    `ring_pow c (ring_add c (ring_1 c) a) p:C`;
    `ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z):C`]
    RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; RING_1; RING_OF_NUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC sep THEN X_GEN_TAC `m:num` THEN
  MP_TAC(INST
   [`ring_pow c (ring_add c (ring_1 c) a) p:C`,`aa:C`;
    `ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z):C`,`tt:C`;
    `ring_pow c (ring_add c (ring_1 c) ((s:num->C) m)) p:C`,`bb:C`]
   lemma4) THEN
  SUBGOAL_THEN `(s:num->C) m IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; RING_1; RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_POW_SUB_IN_IDEAL THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; lemma2];
    REMOVE_THEN "approx" (MP_TAC o SPEC `m:num`) THEN
    REMOVE_THEN "anti"
     (MP_TAC o SPECL [`m:num`; `(n + m + 1) + ee`]) THEN
    REWRITE_TAC[ARITH_RULE `m <= (n + m + 1) + ee`] THEN SET_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The principal case: a ring r with a regular element t such that           *)
(* p = u t^ee for a unit u, filtered by the ideals (t^m). They form a        *)
(* filtration on which p shifts the levels by ee                             *)
(* (RING_PRINCIPAL_FILTRATION), and if r is complete for the ideal (t) the   *)
(* chain is separated and r is complete for it                               *)
(* (RING_PRINCIPAL_FILTRATION_COMPLETE).                                     *)
(* ------------------------------------------------------------------------- *)

let RING_PRINCIPAL_FILTRATION =
  let mem = prove
   (`!(r:A ring) t m x.
          t IN ring_carrier r
          ==> (x IN ideal_generated r {ring_pow r t m} <=>
               ?a. a IN ring_carrier r /\ x = ring_mul r (ring_pow r t m) a)`,
    SIMP_TAC[IDEAL_GENERATED_SING_ALT; RING_POW; IN_ELIM_THM])
  and lemma3 = RING_RULE
   `ring_mul r (ring_mul r t tm) a = ring_mul r tm (ring_mul r t a):A`
  and lemma4 = RING_RULE
   `ring_mul r (ring_mul r tm a) (ring_mul r tn b) =
    ring_mul r (ring_mul r tm tn) (ring_mul r a b):A`
  and lemma5 = RING_RULE
   `ring_mul r (ring_mul r u te) (ring_mul r tm a) =
    ring_mul r (ring_mul r tm te) (ring_mul r u a):A`
  and lemma6 = RING_RULE
   `ring_mul r u v = ring_1 r
    ==> ring_mul r (ring_mul r u te) (ring_mul r tm (ring_mul r v a)) =
        ring_mul r (ring_mul r tm te) a:A`
  and lemma7 = RING_RULE
   `ring_mul r (ring_mul r u te) x = ring_mul r (ring_mul r tm te) a
    ==> ring_mul r te (ring_mul r u x) = ring_mul r te (ring_mul r tm a):A`
  and lemma8 = RING_RULE
   `ring_mul r u v = ring_1 r /\ ring_mul r u x = ring_mul r tm a
    ==> x = ring_mul r tm (ring_mul r v a):A` in
  prove
 (`!(r:A ring) t p u ee.
        ring_regular r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee)
        ==> ideal_generated r {ring_pow r t 0} = ring_carrier r /\
            (!m. ring_ideal r (ideal_generated r {ring_pow r t m})) /\
            (!m. ideal_generated r {ring_pow r t (SUC m)} SUBSET
                 ideal_generated r {ring_pow r t m}) /\
            (!m n x y. x IN ideal_generated r {ring_pow r t m} /\
                       y IN ideal_generated r {ring_pow r t n}
                       ==> ring_mul r x y IN
                           ideal_generated r {ring_pow r t (m + n)}) /\
            (!m x. x IN ideal_generated r {ring_pow r t m}
                   ==> ring_mul r (ring_of_num r p) x IN
                       ideal_generated r {ring_pow r t (m + ee)}) /\
            (!m x. x IN ideal_generated r {ring_pow r t (m + ee)}
                   ==> ?q. q IN ideal_generated r {ring_pow r t m} /\
                           ring_mul r (ring_of_num r p) q = x) /\
            (!m x. x IN ring_carrier r /\
                   ring_mul r (ring_of_num r p) x IN
                   ideal_generated r {ring_pow r t (m + ee)}
                   ==> x IN ideal_generated r {ring_pow r t m})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  SUBGOAL_THEN `!m. ring_pow r (t:A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[mem; SUBSET; RING_POW_ADD] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER; RING_1; RING_UNIT_1];
    REWRITE_TAC[ring_pow] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r t a:A` THEN ASM_SIMP_TAC[RING_MUL; lemma3];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `ring_mul r a b:A` THEN ASM_SIMP_TAC[RING_MUL; lemma4];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r u a:A` THEN ASM_SIMP_TAC[RING_MUL; lemma5];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r (ring_pow r t m) (ring_mul r x a):A` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_mul r x a:A` THEN ASM_SIMP_TAC[RING_MUL];
      MP_TAC(INST [`x:A`,`v:A`; `ring_pow r (t:A) ee`,`te:A`;
                   `ring_pow r (t:A) m`,`tm:A`] lemma6) THEN
      ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r x a:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(INST [`x:A`,`v:A`; `x':A`,`x:A`;
                 `ring_pow r (t:A) m`,`tm:A`] lemma8) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r (t:A) ee`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_REGULAR_POW] THEN
    MP_TAC(INST [`x':A`,`x:A`; `ring_pow r (t:A) ee`,`te:A`;
                 `ring_pow r (t:A) m`,`tm:A`] lemma7) THEN
    ASM_SIMP_TAC[]]);;

let RING_PRINCIPAL_FILTRATION_COMPLETE = prove
 (`!(r:A ring) t.
        t IN ring_carrier r /\ adically_complete r (ideal_generated r {t})
        ==> (!x. (!m. x IN ideal_generated r {ring_pow r t m})
                 ==> x = ring_0 r) /\
            (!s. (!j. s j IN ring_carrier r) /\
                 (!j. ring_sub r (s(SUC j)) (s j) IN
                      ideal_generated r {ring_pow r t j})
                 ==> ?a. a IN ring_carrier r /\
                         !j. ring_sub r a (s j) IN
                             ideal_generated r {ring_pow r t j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_SEPARATED THEN
    EXISTS_TAC `ideal_generated r {t:A}` THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL];
    X_GEN_TAC `s:num->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`; `s:num->A`]
      ADICALLY_COMPLETE_LIMIT) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL]]);;

(* The p-th power map is injective on 1 + (t^n), if (p - 1) n > ee and the   *)
(* ideals (t^m) meet in 0.                                                   *)
let RING_PTH_POWER_INJECTIVE_NEAR_ONE = prove
 (`!(r:A ring) t p u ee n x y.
        prime p /\ ring_regular r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        (!x. (!m. x IN ideal_generated r {ring_pow r t m})
             ==> x = ring_0 r) /\
        ee < (p - 1) * n /\
        x IN ring_carrier r /\
        ring_sub r x (ring_1 r) IN ideal_generated r {ring_pow r t n} /\
        y IN ring_carrier r /\
        ring_sub r y (ring_1 r) IN ideal_generated r {ring_pow r t n} /\
        ring_pow r x p = ring_pow r y p
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ee:num`;
                 `\m. ideal_generated r {ring_pow r (t:A) m}`;
                 `n:num`; `x:A`; `y:A`]
    RING_FILTRATION_PTH_POWER_INJECTIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The only p-th root of unity x with x - 1 in (t^n) is 1, if (p - 1) n > ee *)
(* and the ideals (t^m) meet in 0.                                           *)
let RING_PTH_ROOT_OF_UNITY_NEAR_ONE = prove
 (`!(r:A ring) t p u ee n x.
        prime p /\ ring_regular r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        (!x. (!m. x IN ideal_generated r {ring_pow r t m})
             ==> x = ring_0 r) /\
        ee < (p - 1) * n /\ x IN ring_carrier r /\
        ring_sub r x (ring_1 r) IN ideal_generated r {ring_pow r t n} /\
        ring_pow r x p = ring_1 r
        ==> x = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ee:num`;
                 `\m. ideal_generated r {ring_pow r (t:A) m}`;
                 `n:num`; `x:A`]
    RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Every element of 1 + p (t^n) is the p-th power of exactly one element of  *)
(* 1 + (t^n), if (p - 1) n > ee and r is complete for the ideal (t).         *)
let RING_PTH_ROOT_NEAR_ONE = prove
 (`!(r:A ring) t p u ee n z.
        prime p /\ ring_regular r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        adically_complete r (ideal_generated r {t}) /\
        ee < (p - 1) * n /\ z IN ideal_generated r {ring_pow r t n}
        ==> ?!y. y IN ideal_generated r {ring_pow r t n} /\
                 ring_pow r (ring_add r (ring_1 r) y) p =
                 ring_add r (ring_1 r) (ring_mul r (ring_of_num r p) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ee:num`;
                 `\m. ideal_generated r {ring_pow r (t:A) m}`;
                 `n:num`; `z:A`]
    RING_FILTRATION_PTH_ROOT_EXISTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] RING_PRINCIPAL_FILTRATION_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
