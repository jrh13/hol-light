(* ========================================================================= *)
(* Valuation subrings of rank one, real valuations and absolute values. Let  *)
(* v be a valuation subring of a field k (ANT/valuation_ring.ml) and m the   *)
(* maximal ideal of subring_generated k v. Then v has rank one when every    *)
(* nonzero x of k divides some power of every y in m, that is y^n / x IN v   *)
(* for some n; this is stated directly, without a new constant, as for the   *)
(* equivalence of absolute values in ANT/absolute_values.ml.                 *)
(*                                                                           *)
(* Main results:                                                             *)
(*                                                                           *)
(*   rank one and t <> 0 in m ==> some real valuation w has                  *)
(*      w(x y) = w x + w y, min (w x) (w y) <= w(x + y),                     *)
(*      x IN v <=> &0 <= w x and w t = 1 (VALUATION_SUBRING_REAL_VALUATION)  *)
(*   rank one and t <> 0 in m ==> v is the unit ball of a nonarchimedean     *)
(*      absolute value f with m = {x | f x < 1} and f t = 1 / 2              *)
(*      (VALUATION_SUBRING_ABSOLUTE_VALUE)                                   *)
(*   for m <> {0}, rank one <=> v is the unit ball of a nonarchimedean       *)
(*      absolute value (VALUATION_SUBRING_RANK_ONE_ABSOLUTE_VALUE), which is *)
(*      unique up to equivalence (VALUATION_SUBRING_ABSOLUTE_VALUE_UNIQUE),  *)
(*      so the nontrivial nonarchimedean absolute values of k up to          *)
(*      equivalence correspond to the valuation subrings of rank one other   *)
(*      than k                                                               *)
(*   rank one <=> m is the only nonzero prime ideal of                       *)
(*      subring_generated k v, that is Krull dimension one                   *)
(*      (VALUATION_SUBRING_RANK_ONE_PRIME)                                   *)
(*                                                                           *)
(* These generalize the case of Q-bar, where v has rank one by the theory of *)
(* number fields (ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE of              *)
(* ANT/valuation_rank_one.ml).                                               *)
(*                                                                           *)
(* Routes. The construction is that of Hoelder, with the integer powers of t *)
(* in the unit group (group_zpow (unit_group k) t): for nonzero x, w x is    *)
(* the supremum of the e / q (q >= 1) with x^q t^(-e) IN v                   *)
(* (VALUATION_SUBRING_ZPOW_CUT). The set is nonempty and bounded above by    *)
(* rank one at t (VALUATION_SUBRING_ZPOW_NONEMPTY,                           *)
(* VALUATION_SUBRING_ZPOW_BOUNDED); membership depends only on the fraction  *)
(* e / q and is downward closed (VALUATION_SUBRING_ZPOW_SCALE,               *)
(* VALUATION_SUBRING_ZPOW_MONO, VALUATION_SUBRING_ZPOW_COMPARE, as z^q IN v  *)
(* implies z IN v, VALUATION_SUBRING_POW_IN); it is closed under products,   *)
(* and so is its complement since two elements outside v have their product  *)
(* outside v (VALUATION_SUBRING_ZPOW_MUL, VALUATION_SUBRING_ZPOW_MUL_NOTIN). *)
(* Approximation by fractions from both sides (REAL_INT_FRACTION_BETWEEN)    *)
(* gives w(x y) = w x + w y (VALUATION_SUBRING_CUT_MUL); for x outside v,    *)
(* rank one at the inverse of x gives w x < 0 (VALUATION_SUBRING_CUT_POS);   *)
(* the ultrametric inequality comes from x + y = x (1 + y / x)               *)
(* (VALUATION_SUBRING_CUT_ADD); and f = 2 rpow (--w). For the Krull          *)
(* dimension, the elements of v with a power divisible by a nonzero nonunit  *)
(* x of v form a prime ideal (VALUATION_SUBRING_POWER_DIVIDES_PRIME, by the  *)
(* comparability of elements of a valuation ring,                            *)
(* VALUATION_SUBRING_QUOTIENT_CASES).                                        *)
(*                                                                           *)
(* Uses: Library/ringtheory.ml, Library/grouptheory.ml (group_zpow),         *)
(* Library/ring_groups.ml (unit_group), Library/floor.ml (rational),         *)
(* Multivariate/transcendentals.ml (rpow), ANT/valuation_ring.ml,            *)
(* ANT/dedekind_absolute.ml and ANT/absolute_values.ml.                      *)
(* ========================================================================= *)

needs "Library/ring_groups.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/absolute_values.ml";;

(* ------------------------------------------------------------------------- *)
(* Real fractions; products in valuation subrings; integer powers in the     *)
(* unit group of a field, and their absolute values.                         *)
(* ------------------------------------------------------------------------- *)

let REAL_INT_FRACTION_ADD = prove
 (`!e1 e2 q1 q2.
        ~(q1 = 0) /\ ~(q2 = 0)
        ==> real_of_int(e1 * &q2 + e2 * &q1) / &(q1 * q2) =
            real_of_int e1 / &q1 + real_of_int e2 / &q2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_EQ]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_FIELD);;

let VALUATION_SUBRING_MUL_NOTIN = prove
 (`!k v (a:A) b.
        valuation_subring k v /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a IN v) /\ ~(b IN v)
        ==> ~(ring_mul k a b IN v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (b:A) IN v` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~((a:A) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `a = ring_mul k (ring_mul k a b) (ring_inv k b):A`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_RID];
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[]]);;

let FIELD_ZPOW_UNIT_GROUP = prove
 (`!k (t:A).
        field k /\ t IN ring_carrier k /\ ~(t = ring_0 k)
        ==> t IN group_carrier(unit_group k) /\
            !e. group_zpow (unit_group k) t e IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_ZPOW_CLAUSES; UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]);;

let ABSOLUTE_VALUE_ZPOW = prove
 (`!k (f:A->real) x n.
        field k /\ absolute_value k f /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> f(group_zpow (unit_group k) x n) = f x zpow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_ZPOW_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; ABSOLUTE_VALUE_INV;
               ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; RING_POW]);;

let VALUATION_SUBRING_ZPOW_IN = prove
 (`!k v (t:A) e.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v)
        ==> (group_zpow (unit_group k) t e IN v <=> &0 <= e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `e:int` INT_IMAGE) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  ASM_REWRITE_TAC[INT_POS; INT_NEG_GE0; INT_OF_NUM_LE] THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_POW; LE] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[ring_pow] THENL
   [ASM_MESON_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_inv k (t:A) IN v)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VALUATION_SUBRING_POW_IN THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `n:num`] THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The cut of x at t: the fractions e / q with x^q t^(-e) in v.              *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_ZPOW_SCALE = prove
 (`!k v (t:A) x e q n.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        x IN ring_carrier k /\ ~(n = 0)
        ==> (ring_mul k (ring_pow k x (q * n))
               (group_zpow (unit_group k) t (--(e * &n))) IN v <=>
             ring_mul k (ring_pow k x q)
               (group_zpow (unit_group k) t (--e)) IN v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k x (q * n))
      (group_zpow (unit_group k) t (--(e * &n))) =
    ring_pow k (ring_mul k (ring_pow k x q)
                  (group_zpow (unit_group k) (t:A) (--e))) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_ARITH `--(e * n):int = --e * n`] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_IN THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `n:num`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_ZPOW_SCALE_LEFT = prove
 (`!k v (t:A) x e q n.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        x IN ring_carrier k /\ ~(n = 0)
        ==> (ring_mul k (ring_pow k x (n * q))
               (group_zpow (unit_group k) t (--(e * &n))) IN v <=>
             ring_mul k (ring_pow k x q)
               (group_zpow (unit_group k) t (--e)) IN v)`,
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[VALUATION_SUBRING_ZPOW_SCALE]);;

let VALUATION_SUBRING_ZPOW_MONO = prove
 (`!k v (t:A) x e e' q.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        x IN ring_carrier k /\ e' <= e /\
        ring_mul k (ring_pow k x q) (group_zpow (unit_group k) t (--e)) IN v
        ==> ring_mul k (ring_pow k x q)
              (group_zpow (unit_group k) t (--e')) IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow (unit_group k) t (--e') =
    ring_mul k (group_zpow (unit_group k) t (--e))
               (group_zpow (unit_group k) (t:A) (e - e'))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`unit_group k:A group`; `t:A`; `--e:int`; `e - e':int`]
      GROUP_ZPOW_ADD) THEN
    ASM_REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_IN] THEN ASM_INT_ARITH_TAC);;

let VALUATION_SUBRING_ZPOW_COMPARE = prove
 (`!k v (t:A) x e e' q q'.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        x IN ring_carrier k /\ ~(q = 0) /\ ~(q' = 0) /\
        real_of_int e' / &q' <= real_of_int e / &q /\
        ring_mul k (ring_pow k x q) (group_zpow (unit_group k) t (--e)) IN v
        ==> ring_mul k (ring_pow k x q')
              (group_zpow (unit_group k) t (--e')) IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`; `x:A`; `e':int`; `q':num`;
                 `q:num`] VALUATION_SUBRING_ZPOW_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VALUATION_SUBRING_ZPOW_MONO THEN
  EXISTS_TAC `e * &q':int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[int_le; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `real_of_int e' / &q' <= real_of_int e / &q` THEN
    ASM_SIMP_TAC[RAT_LEMMA4; REAL_OF_NUM_LT; LE_1];
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`; `x:A`; `e:int`; `q:num`;
                   `q':num`] VALUATION_SUBRING_ZPOW_SCALE) THEN
    ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_ZPOW_MUL_EQ = prove
 (`!k (t:A) x y e1 e2 q.
        field k /\ t IN ring_carrier k /\ ~(t = ring_0 k) /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_mul k (ring_pow k (ring_mul k x y) q)
              (group_zpow (unit_group k) t (--(e1 + e2))) =
            ring_mul k
             (ring_mul k (ring_pow k x q) (group_zpow (unit_group k) t (--e1)))
             (ring_mul k (ring_pow k y q)
               (group_zpow (unit_group k) t (--e2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[INT_NEG_ADD] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD; RING_MUL_POW] THEN REWRITE_TAC[UNIT_GROUP] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) (ring_mul r a b) (ring_mul r c d) =
    ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let VALUATION_SUBRING_ZPOW_MUL = prove
 (`!k v (t:A) x y e1 e2 q.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_mul k (ring_pow k x q)
          (group_zpow (unit_group k) t (--e1)) IN v /\
        ring_mul k (ring_pow k y q)
          (group_zpow (unit_group k) t (--e2)) IN v
        ==> ring_mul k (ring_pow k (ring_mul k x y) q)
              (group_zpow (unit_group k) t (--(e1 + e2))) IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_MUL_EQ] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]);;

let VALUATION_SUBRING_ZPOW_MUL_NOTIN = prove
 (`!k v (t:A) x y e1 e2 q.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(ring_mul k (ring_pow k x q)
            (group_zpow (unit_group k) t (--e1)) IN v) /\
        ~(ring_mul k (ring_pow k y q)
            (group_zpow (unit_group k) t (--e2)) IN v)
        ==> ~(ring_mul k (ring_pow k (ring_mul k x y) q)
                (group_zpow (unit_group k) t (--(e1 + e2))) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_MUL_EQ] THEN
  MATCH_MP_TAC VALUATION_SUBRING_MUL_NOTIN THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW]);;

let VALUATION_SUBRING_ZPOW_NONEMPTY = prove
 (`!k v (t:A) x.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?n. ring_div k (ring_pow k t n) x IN v) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ?e. ring_mul k (ring_pow k x 1)
                  (group_zpow (unit_group k) t (--e)) IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "arch")
     STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "arch" (MP_TAC o SPEC `ring_inv k x:A`) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `-- &n:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[INT_NEG_NEG; CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  UNDISCH_TAC `ring_div k (ring_pow k t n) (ring_inv k x) IN (v:A->bool)` THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; RING_POW_1] THEN
  ASM_MESON_TAC[RING_MUL_SYM; RING_POW]);;

let VALUATION_SUBRING_ZPOW_BOUNDED = prove
 (`!k v (t:A) x.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?n. ring_div k (ring_pow k t n) x IN v) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ?B. !e q. ~(q = 0) /\
                      ring_mul k (ring_pow k x q)
                        (group_zpow (unit_group k) t (--e)) IN v
                      ==> real_of_int e / &q <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "arch") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "arch" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `&n:real` THEN
  MAP_EVERY X_GEN_TAC [`e:int`; `q:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_mul k (ring_pow k x q) (group_zpow (unit_group k) t (--e)))
     (ring_pow k (ring_div k (ring_pow k t n) x) q) =
    group_zpow (unit_group k) (t:A) (&(n * q) + --e)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
    REWRITE_TAC[UNIT_GROUP; ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_INV; RING_POW_POW] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) a b = ring_1 r
      ==> ring_mul r (ring_mul r a z) (ring_mul r w b) = ring_mul r w z`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; GSYM RING_MUL_POW; FIELD_MUL_RINV;
                 GEN_ALL RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (unit_group k) (t:A) (&(n * q) + --e) IN v`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_IN]] THEN
  REWRITE_TAC[INT_ARITH `&0:int <= x + --e <=> e <= x`] THEN
  REWRITE_TAC[int_le; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1]);;

let VALUATION_SUBRING_ZPOW_CUT = prove
 (`!k v (t:A) x.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?n. ring_div k (ring_pow k t n) x IN v) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> !e q.
              ~(q = 0)
              ==> (ring_mul k (ring_pow k x q)
                     (group_zpow (unit_group k) t (--e)) IN v
                   ==> real_of_int e / &q <=
                       sup {real_of_int e / &q | e,q |
                            ~(q = 0) /\
                            ring_mul k (ring_pow k x q)
                              (group_zpow (unit_group k) t (--e)) IN v}) /\
                  (~(ring_mul k (ring_pow k x q)
                       (group_zpow (unit_group k) t (--e)) IN v)
                   ==> sup {real_of_int e / &q | e,q |
                            ~(q = 0) /\
                            ring_mul k (ring_pow k x q)
                              (group_zpow (unit_group k) t (--e)) IN v} <=
                       real_of_int e / &q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC
   `{real_of_int e / &q | e,q |
     ~(q = 0) /\
     ring_mul k (ring_pow k x q) (group_zpow (unit_group k) (t:A) (--e)) IN
     v}` SUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`; `x:A`]
        VALUATION_SUBRING_ZPOW_NONEMPTY) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[ARITH_RULE `~(1 = 0)`];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MATCH_MP_TAC VALUATION_SUBRING_ZPOW_BOUNDED THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "le")) THEN
  MAP_EVERY X_GEN_TAC [`e:int`; `q:num`] THEN DISCH_TAC THEN
  CONJ_TAC THEN DISCH_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "le" MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`e':int`; `q':num`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(ring_mul k (ring_pow k x q)
        (group_zpow (unit_group k) (t:A) (--e)) IN v)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VALUATION_SUBRING_ZPOW_COMPARE THEN
  MAP_EVERY EXISTS_TAC [`e':int`; `q':num`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The real valuation given by the cuts.                                     *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_CUT_MUL = prove
 (`!k v (t:A) w.
        valuation_subring k v /\ t IN v /\ ~(t = ring_0 k) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> !e q. ~(q = 0)
                       ==> (ring_mul k (ring_pow k x q)
                              (group_zpow (unit_group k) t (--e)) IN v
                            ==> real_of_int e / &q <= w x) /\
                           (~(ring_mul k (ring_pow k x q)
                                (group_zpow (unit_group k) t (--e)) IN v)
                            ==> w x <= real_of_int e / &q))
        ==> !x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                  y IN ring_carrier k /\ ~(y = ring_0 k)
                  ==> w(ring_mul k x y) = w x + w y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cut")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul k x y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REMOVE_THEN "cut" (fun th -> MAP_EVERY (fun z -> MP_TAC(SPEC z th))
   [`x:A`; `y:A`; `ring_mul k x y:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
  GEN_REWRITE_TAC I [GSYM REAL_NOT_LT] THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`(w:A->real) x`;
                   `(w:A->real) x + ((w:A->real)(ring_mul k x y) -
                                     w x - w y) / &2`]
      REAL_INT_FRACTION_BETWEEN) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:int` (X_CHOOSE_THEN `q1:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`(w:A->real) y`;
                   `(w:A->real) y + ((w:A->real)(ring_mul k x y) -
                                     w x - w y) / &2`]
      REAL_INT_FRACTION_BETWEEN) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:int` (X_CHOOSE_THEN `q2:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `~(ring_mul k (ring_pow k x (q1 * q2))
         (group_zpow (unit_group k) t (--(e1 * &q2))) IN v) /\
      ~(ring_mul k (ring_pow k y (q1 * q2))
         (group_zpow (unit_group k) (t:A) (--(e2 * &q1))) IN v)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_SCALE;
                   VALUATION_SUBRING_ZPOW_SCALE_LEFT] THEN
      ASM_SMT_TAC[REAL_NOT_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`; `x:A`; `y:A`;
                   `e1 * &q2:int`; `e2 * &q1:int`; `q1 * q2:num`]
      VALUATION_SUBRING_ZPOW_MUL_NOTIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e1 * &q2 + e2 * &q1:int`; `q1 * q2:num`] o
      check (fun th -> can (find_term ((=) `ring_mul k x y:A`)) (concl th) &&
                       is_forall (concl th))) THEN
    ASM_SIMP_TAC[MULT_EQ_0; REAL_INT_FRACTION_ADD] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`(w:A->real) x - (w x + w y - (w:A->real)(ring_mul k x y))
                    / &2`; `(w:A->real) x`]
      REAL_INT_FRACTION_BETWEEN) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:int` (X_CHOOSE_THEN `q1:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`(w:A->real) y - (w x + w y - (w:A->real)(ring_mul k x y))
                    / &2`; `(w:A->real) y`]
      REAL_INT_FRACTION_BETWEEN) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:int` (X_CHOOSE_THEN `q2:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k x (q1 * q2))
        (group_zpow (unit_group k) t (--(e1 * &q2))) IN v /\
      ring_mul k (ring_pow k y (q1 * q2))
        (group_zpow (unit_group k) (t:A) (--(e2 * &q1))) IN v`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_SCALE;
                   VALUATION_SUBRING_ZPOW_SCALE_LEFT] THEN
      ASM_SMT_TAC[REAL_NOT_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`; `x:A`; `y:A`;
                   `e1 * &q2:int`; `e2 * &q1:int`; `q1 * q2:num`]
      VALUATION_SUBRING_ZPOW_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e1 * &q2 + e2 * &q1:int`; `q1 * q2:num`] o
      check (fun th -> can (find_term ((=) `ring_mul k x y:A`)) (concl th) &&
                       is_forall (concl th))) THEN
    ASM_SIMP_TAC[MULT_EQ_0; REAL_INT_FRACTION_ADD] THEN ASM_REAL_ARITH_TAC]);;

let VALUATION_SUBRING_CUT_POS = prove
 (`!k v (t:A) w.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
               y IN v /\ ~(ring_inv k y IN v)
               ==> ?n. ring_div k (ring_pow k y n) x IN v) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> !e q. ~(q = 0)
                       ==> (ring_mul k (ring_pow k x q)
                              (group_zpow (unit_group k) t (--e)) IN v
                            ==> real_of_int e / &q <= w x) /\
                           (~(ring_mul k (ring_pow k x q)
                                (group_zpow (unit_group k) t (--e)) IN v)
                            ==> w x <= real_of_int e / &q))
        ==> !x. x IN ring_carrier k /\ ~(x = ring_0 k)
                ==> (x IN v <=> &0 <= w x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "arch") (LABEL_TAC "cut")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o el 2 o CONJUNCTS) THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  REMOVE_THEN "cut" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cx") THEN EQ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "cx" (MP_TAC o SPECL [`&0:int`; `1`]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(1 = 0)`; INT_NEG_0; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW_1; int_of_num_th; REAL_DIV_1] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (x:A) IN v /\ ring_inv k x IN ring_carrier k /\
    ~(ring_inv k x = ring_0 k) /\ ring_inv k (ring_inv k x) = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_UNIT] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "arch" (MP_TAC o SPECL [`t:A`; `ring_inv k x:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_div k (ring_pow k (ring_inv k x) 0) t IN (v:A->bool)` THEN
    ASM_SIMP_TAC[ring_pow; ring_div; RING_MUL_LID; RING_INV];
    ALL_TAC] THEN
  REMOVE_THEN "cx" (MP_TAC o SPECL [`--(&1):int`; `2 * n`]) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ; INT_NEG_NEG] THEN
  MATCH_MP_TAC(TAUT `~p /\ (r ==> s) ==> (q /\ (~p ==> r)) ==> s`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[int_neg_th; int_of_num_th] THEN
    MATCH_MP_TAC(REAL_ARITH `b < &0 ==> w <= b ==> w < &0:real`) THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_MUL_LID; REAL_NEG_LT0] THEN
    MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_inv k (t:A) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv k t =
    ring_mul k (ring_mul k (ring_pow k x (2 * n)) t)
     (ring_mul k (ring_div k (ring_pow k (ring_inv k x) n) t)
                 (ring_div k (ring_pow k (ring_inv k x) n) (t:A)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div; MULT_2] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) a b = ring_1 r /\ ring_mul r c d = ring_1 r
      ==> d = ring_mul r (ring_mul r (ring_mul r a a) c)
                         (ring_mul r (ring_mul r b d) (ring_mul r b d))`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_RINV; GSYM RING_MUL_POW;
                 GEN_ALL RING_POW_ONE];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_CUT_ADD = prove
 (`!k v (w:A->real).
        valuation_subring k v /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
               y IN ring_carrier k /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x))
        ==> !x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                  ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                  ~(ring_add k x y = ring_0 k)
                  ==> min (w x) (w y) <= w(ring_add k x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "mul") (LABEL_TAC "pos"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\
            ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
            ~(ring_add k x y = ring_0 k) /\ (w:A->real) x <= w y
            ==> w x <= w(ring_add k x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv k x IN ring_carrier k /\ ~(ring_inv k x = ring_0 k) /\
      ring_mul k x (ring_inv k x) = ring_1 k /\
      ring_mul k (ring_inv k x) x = ring_1 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV; FIELD_MUL_LINV];
      ALL_TAC] THEN
    ABBREV_TAC `z = ring_mul k y (ring_inv k (x:A))` THEN
    SUBGOAL_THEN
     `z IN ring_carrier k /\ ~(z = ring_0 k) /\ ring_mul k z x = (y:A) /\
      ring_mul k x (ring_add k (ring_1 k) z) = ring_add k x y`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
         `ring_mul (r:A ring) i x = ring_1 r
          ==> ring_mul r (ring_mul r y i) x = y`)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
         `ring_mul (r:A ring) x i = ring_1 r
          ==> ring_mul r x (ring_add r (ring_1 r) (ring_mul r y i)) =
              ring_add r x y`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
     [USE_THEN "pos" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "mul" (MP_TAC o SPECL [`z:A`; `x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_1 k) z IN v /\
      ring_add k (ring_1 k) z IN ring_carrier k /\
      ~(ring_add k (ring_1 k) (z:A) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_1; RING_ADD; RING_1] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `ring_mul k x (ring_add k (ring_1 k) z) =
                   ring_add k x (y:A)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    SUBST1_TAC(SYM(ASSUME
     `ring_mul k x (ring_add k (ring_1 k) z) = ring_add k x (y:A)`)) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_add k (ring_1 k) z:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pos" (MP_TAC o SPEC `ring_add k (ring_1 k) z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_min] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ring_add k x y = ring_add k y (x:A)` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_ADD_SYM]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_ADD_SYM]; ASM_REAL_ARITH_TAC]]);;

let VALUATION_SUBRING_CUT_UNIFORMIZER = prove
 (`!k v (t:A) w.
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> !e q. ~(q = 0)
                       ==> (ring_mul k (ring_pow k x q)
                              (group_zpow (unit_group k) t (--e)) IN v
                            ==> real_of_int e / &q <= w x) /\
                           (~(ring_mul k (ring_pow k x q)
                                (group_zpow (unit_group k) t (--e)) IN v)
                            ==> w x <= real_of_int e / &q))
        ==> w t = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cut"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] FIELD_ZPOW_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e q. ring_mul k (ring_pow k t q) (group_zpow (unit_group k) t (--e)) =
          group_zpow (unit_group k) (t:A) (&q + --e)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "cut" (MP_TAC o SPEC `t:A`) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_ZPOW_IN] THEN
  DISCH_THEN(LABEL_TAC "ct") THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `(w:A->real) t`] REAL_INT_FRACTION_BETWEEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `q:num`
      STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "ct" (MP_TAC o SPECL [`e:int`; `q:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p /\ ~q ==> ~((p ==> r) /\ (~p ==> q))`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INT_NOT_LE; INT_ARITH `&q + --e < &0:int <=> &q < e`] THEN
      REWRITE_TAC[int_lt; int_of_num_th] THEN
      UNDISCH_TAC `&1 < real_of_int e / &q` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; LE_1] THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REMOVE_THEN "ct" (MP_TAC o SPECL [`&1:int`; `1`]) THEN
    REWRITE_TAC[ARITH_RULE `~(1 = 0)`; int_of_num_th; REAL_DIV_1] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q) /\ r ==> q`) THEN INT_ARITH_TAC]);;

let VALUATION_SUBRING_CUT_VALUATION = prove
 (`!k v (t:A).
        valuation_subring k v /\
        t IN v /\ ~(t = ring_0 k) /\ ~(ring_inv k t IN v) /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
               y IN v /\ ~(ring_inv k y IN v)
               ==> ?n. ring_div k (ring_pow k y n) x IN v)
        ==> ?w:A->real.
                (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                       y IN ring_carrier k /\ ~(y = ring_0 k)
                       ==> w(ring_mul k x y) = w x + w y) /\
                (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                       ~(ring_add k x y = ring_0 k)
                       ==> min (w x) (w y) <= w(ring_add k x y)) /\
                (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                     ==> (x IN v <=> &0 <= w x)) /\
                w t = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `w = \x:A. sup {real_of_int e / &q | e,q |
                   ~(q = 0) /\
                   ring_mul k (ring_pow k x q)
                     (group_zpow (unit_group k) t (--e)) IN v}` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> !e q. ~(q = 0)
                  ==> (ring_mul k (ring_pow k x q)
                         (group_zpow (unit_group k) t (--e)) IN v
                       ==> real_of_int e / &q <= (w:A->real) x) /\
                      (~(ring_mul k (ring_pow k x q)
                           (group_zpow (unit_group k) t (--e)) IN v)
                       ==> w x <= real_of_int e / &q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN EXPAND_TAC "w" THEN
    MATCH_MP_TAC VALUATION_SUBRING_ZPOW_CUT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:A->real` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> r ==> q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_CUT_MUL THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `t:A`] THEN ASM_REWRITE_TAC[];
    REPEAT DISCH_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_CUT_ADD THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALUATION_SUBRING_CUT_POS THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALUATION_SUBRING_CUT_UNIFORMIZER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_REAL_VALUATION = prove
 (`!k v m (t:A).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        t IN m /\ ~(t = ring_0 k) /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
               ==> ?n. ring_div k (ring_pow k y n) x IN v)
        ==> ?w:A->real.
                (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                       y IN ring_carrier k /\ ~(y = ring_0 k)
                       ==> w(ring_mul k x y) = w x + w y) /\
                (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                       ~(ring_add k x y = ring_0 k)
                       ==> min (w x) (w y) <= w(ring_add k x y)) /\
                (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                     ==> (x IN v <=> &0 <= w x)) /\
                w t = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_CUT_VALUATION THEN
  SUBGOAL_THEN
   `m = {x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}`
  SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rank one valuation subrings and nonarchimedean absolute values.           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_ABSOLUTE_VALUE = prove
 (`!k v m (t:A).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        t IN m /\ ~(t = ring_0 k) /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
               ==> ?n. ring_div k (ring_pow k y n) x IN v)
        ==> ?f. nonarchimedean_absolute_value k f /\
                (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1)) /\
                (!x. x IN ring_carrier k ==> (x IN m <=> f x < &1)) /\
                f t = inv(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `m = {x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}`
  SUBST_ALL_TAC THENL [ASM_SMT_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
                       ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN `(t:A) IN v /\ ~(ring_inv k t IN v)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `t:A`]
    VALUATION_SUBRING_CUT_VALUATION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "pos")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> ring_inv k x IN ring_carrier k /\
              ~(ring_inv k x = ring_0 k) /\
              (w:A->real)(ring_inv k x) = --(w x)`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
      SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\x:A. if x = ring_0 k then &0 else &2 rpow (--(w x))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!a b. &2 rpow a <= &2 rpow b <=> a <= b` ASSUME_TAC THENL
   [SIMP_TAC[RPOW_MONO_LE_EQ; REAL_ARITH `&1 < &2:real`]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. &2 rpow a <= &1 <=> a <= &0` ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(SPEC `&2:real` RPOW_0)] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. &2 rpow a < &1 <=> a < &0` ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(SPEC `&2:real` RPOW_0)] THEN
    SIMP_TAC[RPOW_MONO_LT_EQ; REAL_ARITH `&1 < &2:real`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. &0 < &2 rpow a` ASSUME_TAC THENL
   [SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < &2:real`]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      ASM_SMT_TAC[REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `x:A = ring_0 k` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; REAL_MUL_LZERO] THEN
      ASM_CASES_TAC `y:A = ring_0 k` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; REAL_MUL_RZERO] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_NEG_ADD] THEN
      SIMP_TAC[RPOW_ADD; REAL_ARITH `&0 < &2:real`];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `x:A = ring_0 k` THENL
       [ASM_SIMP_TAC[RING_ADD_LZERO] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `y:A = ring_0 k` THENL
       [ASM_SIMP_TAC[RING_ADD_RZERO] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_SMT_TAC[REAL_LT_IMP_LE; REAL_LE_MAX]; ALL_TAC] THEN
      USE_THEN "add" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `c <= a \/ c <= b ==> c <= max a (b:real)`) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0; REAL_POS]; ALL_TAC] THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0; REAL_LT_01]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "inv" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pos" (MP_TAC o SPEC `ring_inv k x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1]]);;

let ABSOLUTE_VALUE_SMALL_POW_DIV = prove
 (`!k (f:A->real) x y.
        field k /\ absolute_value k f /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ f y < &1
        ==> ?n. f(ring_div k (ring_pow k y n) x) < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (f:A->real) x /\ &0 <= f y` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; absolute_value; REAL_LT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(f:A->real) y`; `(f:A->real) x`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW; RING_POW;
               FIELD_NONTRIVIAL; REAL_LT_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let VALUATION_SUBRING_ABSOLUTE_VALUE_UNIQUE = prove
 (`!k v (f:A->real) g.
        valuation_subring k v /\ ~(v = ring_carrier k) /\
        absolute_value k f /\ absolute_value k g /\
        (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1)) /\
        (!x. x IN ring_carrier k ==> (x IN v <=> g x <= &1))
        ==> ?s. &0 < s /\ !x. x IN ring_carrier k ==> g x = f x rpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `?x:A. x IN ring_carrier k /\ ~(x IN v)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `g:A->real`]
    ABSOLUTE_VALUE_EQUIVALENT_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LE_REFL];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

let VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE = prove
 (`!k v m (f:A->real).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        nonarchimedean_absolute_value k f /\
        (!x. x IN ring_carrier k ==> (x IN v <=> f x <= &1))
        ==> m = {x | x IN ring_carrier k /\ f x < &1}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `v = {x:A | x IN ring_carrier k /\ (f:A->real) x <= &1}`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SMT_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]);;

let VALUATION_SUBRING_RANK_ONE_ABSOLUTE_VALUE = prove
 (`!k v (m:A->bool).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(m = {ring_0 k})
        ==> ((!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
                    ==> ?n. ring_div k (ring_pow k y n) x IN v) <=>
             ?f. nonarchimedean_absolute_value k f /\
                 !x. x IN ring_carrier k ==> (x IN v <=> f x <= &1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `?t:A. t IN m /\ ~(t = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
      DISCH_THEN(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN
      UNDISCH_TAC `~(m:A->bool = {ring_0 k})` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`]
      VALUATION_SUBRING_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:A->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->real`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `x:A`; `y:A`]
      ABSOLUTE_VALUE_SMALL_POW_DIV) THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_DIV; RING_POW; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Rank one is Krull dimension one.                                          *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_QUOTIENT_CASES = prove
 (`!k v (a:A) b.
        valuation_subring k v /\ a IN v /\ b IN v /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_mul k b (ring_inv k a) IN v \/
            ring_mul k a (ring_inv k b) IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k b (ring_inv k a):A`) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0] THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV; FIELD_UNIT] THEN
  ASM_MESON_TAC[RING_MUL_SYM; RING_INV]);;

let VALUATION_SUBRING_POWER_DIVIDES_PRIME = prove
 (`!k v (x:A).
        valuation_subring k v /\
        x IN v /\ ~(ring_inv k x IN v)
        ==> prime_ideal (subring_generated k v)
             {z | z IN v /\
                  ?n. ring_mul k (ring_pow k z n) (ring_inv k x) IN v}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `i = ring_inv k (x:A)` THEN
  SUBGOAL_THEN `(i:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z n. c IN ring_carrier k /\ z IN ring_carrier k
            ==> ring_mul k (ring_pow k (ring_mul k c z) n) i =
                ring_mul k (ring_pow k c n) (ring_mul k (ring_pow k z n) i:A)`
  (LABEL_TAC "mulpow") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z. c IN v /\ z IN v /\ (?n. ring_mul k (ring_pow k z n) i IN v)
          ==> ?n. ring_mul k (ring_pow k (ring_mul k c z) n) (i:A) IN v`
  (LABEL_TAC "lmul") THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `n:num` THEN
    USE_THEN "mulpow" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d:A. c IN v /\ ~(c = ring_0 k) /\ d IN v /\
            ring_mul k d (ring_inv k c) IN v
            ==> ring_add k c d =
                ring_mul k (ring_add k (ring_1 k)
                              (ring_mul k d (ring_inv k c))) c /\
                ring_add k (ring_1 k) (ring_mul k d (ring_inv k c)) IN v`
  (LABEL_TAC "adddec") THENL
   [REPEAT STRIP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_1]] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) j a = ring_1 r
      ==> ring_add r a b = ring_mul r (ring_add r (ring_1 r)
                                         (ring_mul r b j)) a`)) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d:A. c IN v /\ ~(c = ring_0 k) /\ d IN v /\
            ring_mul k d (ring_inv k c) IN v /\
            (?n. ring_mul k (ring_pow k c n) i IN v)
            ==> ?n. ring_mul k (ring_pow k (ring_add k c d) n) i IN v`
  (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "adddec" (MP_TAC o SPECL [`c:A`; `d:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lmul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d n. c IN v /\ ~(c = ring_0 k) /\ d IN v /\
            ring_mul k d (ring_inv k c) IN v /\
            ring_mul k (ring_pow k (ring_mul k c d) n) i IN v
            ==> ring_mul k (ring_pow k d (n + n)) (i:A) IN v`
  (LABEL_TAC "prime") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k d (n + n)) (i:A) =
      ring_mul k (ring_pow k (ring_mul k d (ring_inv k c)) n)
                 (ring_mul k (ring_pow k (ring_mul k c d) n) i)`
    SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k (ring_inv k c) n) (ring_pow k c n) =
      ring_1 (k:A ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_LINV;
                   GEN_ALL RING_POW_ONE];
      ALL_TAC] THEN
    SIMP_TAC[RING_MUL_POW; RING_POW_ADD; RING_INV;
             ASSUME `(c:A) IN ring_carrier k`;
             ASSUME `(d:A) IN ring_carrier k`] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) j a = ring_1 r
      ==> ring_mul r (ring_mul r b b) i =
          ring_mul r (ring_mul r b j) (ring_mul r (ring_mul r a b) i)`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[prime_ideal; proper_ideal; ring_ideal; PSUBSET] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    ASM_SIMP_TAC[IN_SUBRING_0];
    EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[RING_POW_1; RING_0; RING_MUL_LZERO; IN_SUBRING_0];
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_neg k z = ring_mul k (ring_neg k (ring_1 k)) (z:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NEG; IN_SUBRING_1] THEN
    USE_THEN "lmul" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_LZERO] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `b:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `a:A`; `b:A`]
      VALUATION_SUBRING_QUOTIENT_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN `ring_add k a b = ring_add k b (a:A)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_ADD_SYM]; ALL_TAC] THEN
      USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:A`; `z:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN USE_THEN "lmul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MESON_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `ring_1 k:A` THEN ASM_SIMP_TAC[IN_SUBRING_1] THEN
    ASM_SIMP_TAC[GEN_ALL RING_POW_ONE; RING_MUL_LID] THEN
    EXPAND_TAC "i" THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [DISJ1_TAC THEN EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[RING_POW_1; RING_0; RING_MUL_LZERO; IN_SUBRING_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `b:A = ring_0 k` THENL
     [DISJ2_TAC THEN EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[RING_POW_1; RING_0; RING_MUL_LZERO; IN_SUBRING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `a:A`; `b:A`]
      VALUATION_SUBRING_QUOTIENT_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `n + n:num` THEN
      USE_THEN "prime" MATCH_MP_TAC THEN EXISTS_TAC `a:A` THEN
      ASM_REWRITE_TAC[];
      DISJ1_TAC THEN EXISTS_TAC `n + n:num` THEN
      USE_THEN "prime" MATCH_MP_TAC THEN EXISTS_TAC `b:A` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul k b a = ring_mul k a (b:A)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_MUL_SYM]; ASM_REWRITE_TAC[]]]]);;

let VALUATION_SUBRING_RANK_ONE_PRIME = prove
 (`!k v (m:A->bool).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> ((!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
                    ==> ?n. ring_div k (ring_pow k y n) x IN v) <=>
             (!p. prime_ideal (subring_generated k v) p /\
                  ~(p = {ring_0 k})
                  ==> p = m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `m = {x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}`
  SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "arch") THEN X_GEN_TAC `p:A->bool` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    SUBGOAL_THEN `!z:A. z IN p ==> z IN v` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN p /\ ~(z = ring_0 k) ==> ~(ring_inv k z IN v)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subring_generated k v:A ring`; `p:A->bool`]
        RING_1_NOT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      SUBGOAL_THEN `ring_1 k = ring_mul k z (ring_inv k (z:A))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated k v:A ring`; `p:A->bool`; `z:A`;
                     `ring_inv k z:A`] IN_RING_IDEAL_RMUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `?t:A. t IN p /\ ~(t = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      UNDISCH_TAC `~(p:A->bool = {ring_0 k})` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:A) IN v /\ t IN ring_carrier k /\ ~(ring_inv k t IN v)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    REMOVE_THEN "arch" (MP_TAC o SPECL [`t:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_div k (ring_pow k y 0) t IN (v:A->bool)` THEN
      REWRITE_TAC[ring_pow; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k v:A ring`; `p:A->bool`; `y:A`;
                   `n:num`] RING_POW_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_pow k y n = ring_mul k t (ring_div k (ring_pow k y n) (t:A))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (r:A ring) t j = ring_1 r
        ==> a = ring_mul r t (ring_mul r a j)`)) THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k v:A ring`; `p:A->bool`; `t:A`;
                   `ring_div k (ring_pow k y n) (t:A)`]
      IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    DISCH_THEN(LABEL_TAC "dim") THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THENL
     [EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[RING_POW_1; RING_0; ring_div; RING_MUL_LZERO; RING_INV;
                   IN_SUBRING_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `(x:A) IN v /\ ~(ring_inv k x IN v)` THENL
     [ALL_TAC;
      EXISTS_TAC `0` THEN REWRITE_TAC[ring_pow; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_INV] THEN ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `x:A`]
      VALUATION_SUBRING_POWER_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "dim" (MP_TAC o SPEC
     `{z | z IN v /\
           ?n. ring_mul k (ring_pow k z n) (ring_inv k x) IN
               (v:A->bool)}`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_FORALL_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[RING_POW_1; FIELD_MUL_RINV; IN_SUBRING_1];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[ring_div]]);;
