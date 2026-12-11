(* ========================================================================= *)
(* The places of a number field k, the finite places (the normalized P-adic  *)
(* absolute values at the nonzero primes P of the ring of integers) and the  *)
(* infinite places: S-units for a set S of places and their rank; the        *)
(* theorem of Ostrowski for k, with the archimedean absolute values; weak    *)
(* approximation over the places.                                            *)
(*                                                                           *)
(* Uses: Library/products.ml (product), ANT/numfield.ml,                     *)
(* ANT/ring_of_integers.ml, ANT/different.ml, ANT/complex_embeddings.ml,     *)
(* ANT/sunits.ml, ANT/sunit_rank.ml, ANT/infinite_places.ml,                 *)
(* ANT/product_formula.ml, ANT/dedekind_absolute.ml, ANT/absolute_values.ml, *)
(* ANT/places.ml and Multivariate/transcendentals.ml (rpow).                 *)
(* ========================================================================= *)

needs "ANT/sunit_rank.ml";;
needs "ANT/different.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;

(* ------------------------------------------------------------------------- *)
(* S-units for a set S of places of a number field k, with S a set of        *)
(* places (normalized absolute values) rather than of primes, as usual for   *)
(* global fields; S need not contain the infinite places.                    *)
(*                                                                           *)
(*   finite_place k P = the normalized P-adic absolute value                 *)
(*                      x |-> N(P) zpow --v_P(x) (0 at 0), for a nonzero     *)
(*                      prime P of O = ring_of_integers k                    *)
(*   finite_places k  = the finite_place k P for the nonzero primes P        *)
(*   places k         = finite_places k UNION infinite_places k              *)
(*   s_unit_group_places k S = the subgroup of the multiplicative group of k *)
(*                      of the x with v(x) = 1 for every place v NOTIN S     *)
(*                                                                           *)
(* A place is here one absolute value, not a class of equivalent ones: the   *)
(* normalized P-adic absolute value at a nonzero prime P, and x |-> |g x|    *)
(* for an embedding g at an infinite place, also at a complex place (a pair  *)
(* of conjugate embeddings), where the normalized absolute value would be    *)
(* its square; hence the exponent n_v in the product formula below.          *)
(*                                                                           *)
(* (v_P(x) is dedekind_valuation (ring_of_integers k,k) I P x and N(P) is    *)
(* ideal_norm O P, as in ANT/product_formula.ml; the infinite places are the *)
(* x |-> |g x| for the complex embeddings g, ANT/infinite_places.ml.) Main   *)
(* results: a finite place is a nonarchimedean absolute value with v(x) = 1  *)
(* iff v_P(x) = 0 and v <= 1 on O (FINITE_PLACE); it determines P            *)
(* (FINITE_PLACE_INJ); there are infinitely many finite places               *)
(* (INFINITE_FINITE_PLACES); no finite place is infinite                     *)
(* (FINITE_PLACES_INFINITE_PLACES_DISJOINT); every place is an absolute      *)
(* value (PLACES_ABSOLUTE_VALUE); and the product formula over the places,   *)
(* with v x pow n_v at an infinite place v of n_v embeddings                 *)
(* (NUMBER_FIELD_PRODUCT_FORMULA_PLACES). The group: its carrier and         *)
(* operations (S_UNIT_GROUP_PLACES), commutativity, monotonicity in S. When  *)
(* S contains the infinite places it is s_unit_group k (ANT/sunits.ml) of    *)
(* the primes P with finite_place k P IN S                                   *)
(* (S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP), and every s_unit_group k T is of   *)
(* this form (S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES). For                      *)
(* S = infinite_places k it is the unit group of O                           *)
(* (S_UNIT_GROUP_PLACES_INFINITE_PLACES), for S = {} the group of roots of   *)
(* unity (S_UNIT_GROUP_PLACES_EMPTY); for finite S it is finitely generated  *)
(* (FINITELY_GENERATED_S_UNIT_GROUP_PLACES), and when moreover               *)
(* infinite_places k SUBSET S SUBSET places k it is the roots of unity times *)
(* a free abelian group of rank CARD S - 1: there are CARD S - 1             *)
(* multiplicatively independent S-units such that every S-unit is a root of  *)
(* unity times a product of integer powers of them                           *)
(* (S_UNIT_GROUP_PLACES_FUNDAMENTAL).                                        *)
(*                                                                           *)
(* Routes. The finite places: DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE   *)
(* of ANT/dedekind_absolute.ml, DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE of  *)
(* ANT/absolute_values.ml, NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS of *)
(* ANT/places.ml; an infinite place is 2 at 2, a finite one at most 1 there. *)
(* The product formula: NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES of      *)
(* ANT/product_formula.ml, grouping the embeddings by their places           *)
(* (INFINITE_PLACES_PRODUCT, from PRODUCT_IMAGE_GEN). The group: as for      *)
(* s_unit_group, with the multiplicativity of absolute values. The bridges:  *)
(* for x <> 0 and N(P) > 1, N(P) zpow --v_P(x) = 1 iff v_P(x) = 0            *)
(* (REAL_ZPOW_EQ_1_LT). The roots of unity: Kronecker's theorem              *)
(* RING_OF_INTEGERS_ROOT_OF_UNITY of ANT/complex_embeddings.ml. Rank: the    *)
(* S-unit theorem S_UNIT_GROUP_FUNDAMENTAL of ANT/sunit_rank.ml, S being the *)
(* disjoint union of the infinite places and the finite places of the        *)
(* corresponding primes.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The places of a number field.                                             *)
(* ------------------------------------------------------------------------- *)

let finite_place = new_definition
 `finite_place (k:A ring) P =
    \x. if x = ring_0 k then &0
        else &(ideal_norm (ring_of_integers k) P) zpow
             --(dedekind_valuation (ring_of_integers k,k) I P x)`;;

let finite_places = new_definition
 `finite_places (k:A ring) =
    IMAGE (finite_place k)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`;;

let places = new_definition
 `places (k:A ring) = finite_places k UNION infinite_places k`;;

let FINITE_PLACE_0 = prove
 (`!(k:A ring) P. finite_place k P (ring_0 k) = &0`,
  REWRITE_TAC[finite_place]);;

let FINITE_PLACE = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> 1 < ideal_norm (ring_of_integers k) P /\
            nonarchimedean_absolute_value k (finite_place k P) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> finite_place k P x =
                     &(ideal_norm (ring_of_integers k) P) zpow
                     --(dedekind_valuation (ring_of_integers k,k) I P x)) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> (finite_place k P x = &1 <=>
                      dedekind_valuation (ring_of_integers k,k) I P x = &0)) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> finite_place k P x <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `finite_place (k:A ring) P`]
    DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[finite_place] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[finite_place];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[finite_place] THEN
    ASM_SIMP_TAC[REAL_ZPOW_EQ_1_LT; REAL_OF_NUM_LT; INT_NEG_EQ_0];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]]);;

let FINITE_PLACE_INJ = prove
 (`!(k:A ring) P Q.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (finite_place k P = finite_place k Q <=> P = Q)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FINITE_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] FINITE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `Q:A->bool`;
                 `&(ideal_norm (ring_of_integers (k:A ring)) P):real`;
                 `&(ideal_norm (ring_of_integers (k:A ring)) Q):real`]
    DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; REAL_OF_NUM_LT] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let IN_PLACES = prove
 (`!(k:A ring) v.
        v IN places k <=>
        (?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             v = finite_place k P) \/
        v IN infinite_places k`,
  REWRITE_TAC[places; finite_places; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let IN_FINITE_PLACES = prove
 (`!(k:A ring) v.
        v IN finite_places k <=>
        ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            v = finite_place k P`,
  REWRITE_TAC[finite_places; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let FINITE_PLACE_IN_PLACES = prove
 (`!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_place k P IN places k`,
  REWRITE_TAC[IN_PLACES] THEN MESON_TAC[]);;

let FINITE_PLACE_IN_FINITE_PLACES = prove
 (`!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_place k P IN finite_places k`,
  REWRITE_TAC[IN_FINITE_PLACES] THEN MESON_TAC[]);;

let INFINITE_PLACES_SUBSET_PLACES = prove
 (`!k:A ring. infinite_places k SUBSET places k`,
  REWRITE_TAC[places] THEN SET_TAC[]);;

let FINITE_PLACES_SUBSET_PLACES = prove
 (`!k:A ring. finite_places k SUBSET places k`,
  REWRITE_TAC[places] THEN SET_TAC[]);;

let INFINITE_FINITE_PLACES = prove
 (`!k:A ring. number_field k ==> INFINITE(finite_places k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_places] THEN
  MATCH_MP_TAC INFINITE_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[FINITE_PLACE_INJ]] THEN
  REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
  MP_TAC PRIMES_INFINITE THEN REWRITE_TAC[INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\P. @p. prime p /\ ring_of_num (k:A ring) p IN P)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0 k:A})` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num k p IN {ring_0 k:A}` THEN
    REWRITE_TAC[IN_SING; RING_OF_NUM_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]);;

let FINITE_PLACES_INFINITE_PLACES_DISJOINT = prove
 (`!k:A ring.
        number_field k ==> DISJOINT (finite_places k) (infinite_places k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SET_RULE
   `DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)`] THEN
  REWRITE_TAC[finite_places; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FINITE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_num k 2:A` o last o CONJUNCTS) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `2`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[complex_embeddings; IN_ELIM_THM] o
    check (fun th -> concl th = `(g:A->complex) IN complex_embeddings k`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o CONJUNCT1) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REAL_ARITH_TAC);;

let PLACES_ABSOLUTE_VALUE = prove
 (`!(k:A ring) v. number_field k /\ v IN places k ==> absolute_value k v`,
  REWRITE_TAC[IN_PLACES; infinite_places; IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN
    ASM_SMT_TAC[FINITE_PLACE];
    MATCH_MP_TAC COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]]);;

let FINITE_FINITE_PLACE_PREIMAGE = prove
 (`!k:A ring S.
        number_field k /\ FINITE S
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ finite_place k P IN S}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`finite_place (k:A ring)`; `S:(A->real)->bool`;
                 `{P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k:A})}`]
    FINITE_IMAGE_INJ_GENERAL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FINITE_PLACE_INJ]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S-units for a set S of places.                                            *)
(* ------------------------------------------------------------------------- *)

let s_unit_group_places = new_definition
 `s_unit_group_places (k:A ring) (S:(A->real)->bool) =
  subgroup_generated (unit_group k)
   {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
        !v. v IN places k /\ ~(v IN S) ==> v x = &1}`;;

let S_UNIT_GROUP_PLACES = prove
 (`!k:A ring S.
        number_field k
        ==> group_carrier(s_unit_group_places k S) =
            {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                 !v. v IN places k /\ ~(v IN S) ==> v x = &1} /\
            group_id(s_unit_group_places k S) = ring_1 k /\
            group_inv(s_unit_group_places k S) = ring_inv k /\
            group_mul(s_unit_group_places k S) = ring_mul k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[s_unit_group_places; CONJUNCT2 SUBGROUP_GENERATED;
              UNIT_GROUP] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_1; FIELD_NONTRIVIAL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
    ASM_MESON_TAC[PLACES_ABSOLUTE_VALUE; FIELD_NONTRIVIAL];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `v:A->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_SMT_TAC[PLACES_ABSOLUTE_VALUE; REAL_INV_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    X_GEN_TAC `v:A->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:A`; `y:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_SMT_TAC[PLACES_ABSOLUTE_VALUE; REAL_MUL_LID]]);;

let S_UNIT_GROUP_PLACES_POW = prove
 (`!k:A ring S x n.
        group_pow (s_unit_group_places k S) x n = ring_pow k x n`,
  REWRITE_TAC[s_unit_group_places; GROUP_POW_SUBGROUP_GENERATED;
              UNIT_GROUP_POW]);;

let ABELIAN_S_UNIT_GROUP_PLACES = prove
 (`!k:A ring S. abelian_group(s_unit_group_places k S)`,
  SIMP_TAC[s_unit_group_places; ABELIAN_SUBGROUP_GENERATED;
           ABELIAN_UNIT_GROUP]);;

let S_UNIT_GROUP_PLACES_MONO = prove
 (`!k:A ring S T.
        S SUBSET T
        ==> group_carrier(s_unit_group_places k S) SUBSET
            group_carrier(s_unit_group_places k T)`,
  REWRITE_TAC[s_unit_group_places] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Comparison with s_unit_group (S a set of primes).                         *)
(* ------------------------------------------------------------------------- *)

let S_UNIT_GROUP_EQ = prove
 (`!k:A ring S T.
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (P IN S <=> P IN T))
        ==> s_unit_group k S = s_unit_group k T`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s_unit_group] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP = prove
 (`!k:A ring S.
        number_field k /\ infinite_places k SUBSET S
        ==> s_unit_group_places k S =
            s_unit_group k {P | prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ finite_place k P IN S}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s_unit_group_places; s_unit_group] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_PLACES] THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `finite_place k (P:A->bool)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FINITE_PLACE) THEN
    ASM_SIMP_TAC[REAL_ZPOW_EQ_1_LT; REAL_OF_NUM_LT; INT_NEG_EQ_0];
    X_GEN_TAC `v:A->real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FINITE_PLACE) THEN
      ASM_SIMP_TAC[REAL_ZPOW_EQ_1_LT; REAL_OF_NUM_LT; INT_NEG_EQ_0] THEN
      ASM_MESON_TAC[];
      ASM SET_TAC[]]]);;

let S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES = prove
 (`!k:A ring S.
        number_field k
        ==> s_unit_group k S =
            s_unit_group_places k
             (infinite_places k UNION
              IMAGE (finite_place k)
                    {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `infinite_places k UNION
     IMAGE (finite_place k)
           {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}`]
    S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC S_UNIT_GROUP_EQ THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
  MP_TAC(ISPEC `k:A ring` FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN
  ASM_REWRITE_TAC[SET_RULE
   `DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)`] THEN
  DISCH_THEN(MP_TAC o SPEC `finite_place k (P:A->bool)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[finite_places] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `P:A->bool = Q` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[FINITE_PLACE_INJ]]);;

let S_UNIT_GROUP_PLACES_INFINITE_PLACES = prove
 (`!k:A ring.
        number_field k
        ==> group_carrier(s_unit_group_places k (infinite_places k)) =
            {x | ring_unit (ring_of_integers k) x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_places(k:A ring)`]
    S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         finite_place k P IN infinite_places k} = {}:(A->bool)->bool`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `k:A ring` FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN
    ASM_REWRITE_TAC[finite_places] THEN SET_TAC[];
    ASM_SIMP_TAC[S_UNIT_GROUP_EMPTY]]);;

let S_UNIT_GROUP_PLACES_EMPTY = prove
 (`!k:A ring.
        number_field k
        ==> group_carrier(s_unit_group_places k {}) =
            {x | x IN ring_carrier k /\
                 ?n. 1 <= n /\ ring_pow k x n = ring_1 k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:(A->real)->bool`;
                   `infinite_places(k:A ring)`] S_UNIT_GROUP_PLACES_MONO) THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_SIMP_TAC[S_UNIT_GROUP_PLACES_INFINITE_PLACES] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`] RING_OF_INTEGERS_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `(x:A) IN group_carrier(s_unit_group_places k {})` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP_PLACES; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `\y:A. norm((g:A->complex) y)` o
               CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] INFINITE_PLACES_SUBSET_PLACES) THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[S_UNIT_GROUP_PLACES; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow k (ring_0 k:A) n = ring_1 k` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; LE_1; FIELD_NONTRIVIAL] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:A->real) x pow n = &1` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:A`; `n:num`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[PLACES_ABSOLUTE_VALUE; FIELD_NONTRIVIAL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
      ASM_SIMP_TAC[PLACES_ABSOLUTE_VALUE; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `x:A`] ABSOLUTE_VALUE_POS) THEN
    ASM_SIMP_TAC[PLACES_ABSOLUTE_VALUE] THEN
    REWRITE_TAC[REAL_POW_EQ_1] THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The product formula over the places.                                      *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACES_PRODUCT = prove
 (`!k (f:(A->real)->real).
        number_field k
        ==> product (infinite_places k)
              (\v. f v pow CARD {g | g IN complex_embeddings k /\
                                     (\x. norm(g x)) = v}) =
            product (complex_embeddings k) (\g. f (\x. norm(g x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`\g:A->complex. \x. norm(g x)`;
                 `\g:A->complex. (f:(A->real)->real) (\x. norm(g x))`;
                 `complex_embeddings(k:A ring)`] PRODUCT_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[GSYM infinite_places] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `product {g | g IN complex_embeddings k /\ (\x. norm(g x)) = v}
        (\g:A->complex. (f:(A->real)->real) v)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC PRODUCT_CONST THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_REWRITE_TAC[]]);;

let NUMBER_FIELD_PRODUCT_FORMULA_PLACES = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> FINITE {v | v IN finite_places k /\ ~(v x = &1)} /\
            product {v | v IN finite_places k /\ ~(v x = &1)} (\v. v x) *
            product (infinite_places k)
              (\v. v x pow CARD {g | g IN complex_embeddings k /\
                                     (\y. norm(g y)) = v}) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `finite_place(k:A ring)`]
    NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[finite_place]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{v | v IN finite_places k /\ ~(v x = &1)} =
    IMAGE (finite_place k)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(finite_place k P (x:A) = &1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[finite_places] THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_IMAGE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[FINITE_PLACE_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\v:A->real. v x`] INFINITE_PLACES_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Finite generation and the S-unit theorem with the rank CARD S - 1.        *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_S_UNIT_GROUP_PLACES = prove
 (`!k:A ring S.
        number_field k /\ FINITE S
        ==> finitely_generated_group(s_unit_group_places k S)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S' = (S:(A->real)->bool) UNION infinite_places k` THEN
  SUBGOAL_THEN
   `finitely_generated_group(s_unit_group_places k (S':(A->real)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S':(A->real)->bool`]
      S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S'" THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC FINITELY_GENERATED_S_UNIT_GROUP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_FINITE_PLACE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S'" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_INFINITE_PLACES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(s_unit_group_places k (S:(A->real)->bool)) subgroup_of
    s_unit_group_places k S'`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->real)->bool`; `S':(A->real)->bool`]
      S_UNIT_GROUP_PLACES_MONO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S'" THEN SET_TAC[];
                    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `s_unit_group_places k (S:(A->real)->bool)` GROUP_ID) THEN
    MP_TAC(ISPEC `s_unit_group_places k (S:(A->real)->bool)` GROUP_INV) THEN
    MP_TAC(ISPEC `s_unit_group_places k (S:(A->real)->bool)` GROUP_MUL) THEN
    ASM_SIMP_TAC[S_UNIT_GROUP_PLACES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s_unit_group_places k (S':(A->real)->bool)`;
                 `group_carrier(s_unit_group_places k (S:(A->real)->bool))`]
    FINITELY_GENERATED_ABELIAN_SUBGROUP) THEN
  ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP_PLACES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[GROUPS_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[S_UNIT_GROUP_PLACES]);;

let S_UNIT_GROUP_PLACES_FUNDAMENTAL = prove
 (`!k (S:(A->real)->bool).
        number_field k /\ FINITE S /\
        infinite_places k SUBSET S /\ S SUBSET places k
        ==> ?t. t HAS_SIZE (CARD S - 1) /\
                t SUBSET group_carrier(s_unit_group_places k S) /\
                (!n. group_sum (s_unit_group_places k S) t
                       (\u. group_zpow (s_unit_group_places k S) u (n u)) =
                     ring_1 k
                     ==> !u. u IN t ==> n u = &0) /\
                !x. x IN group_carrier(s_unit_group_places k S)
                    ==> ?z n. z IN ring_carrier k /\
                              (?m. 1 <= m /\ ring_pow k z m = ring_1 k) /\
                              x = ring_mul k z
                                   (group_sum (s_unit_group_places k S) t
                                     (\u. group_zpow
                                           (s_unit_group_places k S) u
                                           (n u)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP] THEN
  ABBREV_TAC
   `SP = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              finite_place k P IN (S:(A->real)->bool)}` THEN
  SUBGOAL_THEN
   `!P. P IN SP <=>
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        finite_place k P IN (S:(A->real)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "SP" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(SP:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "SP" THEN MATCH_MP_TAC FINITE_FINITE_PLACE_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S = infinite_places k UNION
        IMAGE (finite_place(k:A ring)) (SP:(A->bool)->bool)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:A->real` THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(S:(A->real)->bool) SUBSET places k` THEN
      REWRITE_TAC[SUBSET; IN_PLACES] THEN
      DISCH_THEN(MP_TAC o SPEC `v:A->real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
        DISJ2_TAC THEN EXISTS_TAC `P:A->bool` THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        SIMP_TAC[]];
      STRIP_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `infinite_places k SUBSET (S:(A->real)->bool)`)) THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(S:(A->real)->bool) - 1 =
    (CARD(infinite_places(k:A ring)) - 1) + CARD(SP:(A->bool)->bool)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      lhs(concl th) = `S:(A->real)->bool`)) THEN
    MP_TAC(MATCH_MP FINITE_PLACES_INFINITE_PLACES_DISJOINT
      (ASSUME `number_field (k:A ring)`)) THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)`] THEN
    REWRITE_TAC[finite_places; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_INFINITE_PLACES; FINITE_IMAGE] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
      X_GEN_TAC `v:A->real` THEN STRIP_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o
      rand o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`P:A->bool`; `Q:A->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `Q:A->bool`]
        FINITE_PLACE_INJ) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPEC `k:A ring` INFINITE_PLACES_NONEMPTY) THEN
    MP_TAC(ISPEC `k:A ring` FINITE_INFINITE_PLACES) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC S_UNIT_GROUP_FUNDAMENTAL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The places of a number field k: Ostrowski's theorem for k, including the  *)
(* archimedean absolute values, and weak approximation over the places. As   *)
(* above, places k = finite_places k UNION infinite_places k, with           *)
(* finite_place k P = N(P) zpow --v_P at the nonzero primes P of O =         *)
(* ring_of_integers k and the infinite places x |-> norm(g x) for the        *)
(* complex embeddings g; f is equivalent to v when f = v rpow s on k for     *)
(* some real s > 0, as in ANT/absolute_values.ml.                            *)
(*                                                                           *)
(* Main results:                                                             *)
(*                                                                           *)
(*   f archimedean absolute value on k ==> f x = norm(g x) rpow s for a      *)
(*      complex embedding g and 0 < s <= 1, with s unique and g unique up    *)
(*      to complex conjugation (NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE); so *)
(*      f is equivalent to exactly one infinite place                        *)
(*      (NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT, the companion   *)
(*      of NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT of          *)
(*      ANT/places.ml)                                                       *)
(*   Ostrowski for k: every nontrivial absolute value of k is equivalent     *)
(*      to exactly one element of places k                                   *)
(*      (NUMBER_FIELD_ABSOLUTE_VALUE_PLACE); distinct places are             *)
(*      inequivalent (PLACES_INEQUIVALENT), all are nontrivial               *)
(*      (PLACES_NONTRIVIAL), and the nonarchimedean ones are the finite      *)
(*      places (PLACES_NONARCHIMEDEAN)                                       *)
(*   weak approximation: for a finite set s of places, elements a_v of k     *)
(*      and e > 0, some x has v(x - a_v) < e for all v in s                  *)
(*      (NUMBER_FIELD_WEAK_APPROXIMATION_PLACES)                             *)
(*                                                                           *)
(* Routes. No completions are used. On the prime subfield an archimedean f   *)
(* is |g .|^s (OSTROWSKI_PRIME_SUBFIELD of ANT/places.ml,                    *)
(* NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD). For a Q-basis w of k with a     *)
(* trace-dual basis w' (NUMBER_FIELD_DUAL_BASIS, from an integral basis and  *)
(* NUMBER_FIELD_CODIFFERENT_ADJUGATE of ANT/different.ml) every y is the     *)
(* sum of the Tr(w'_i y) w_i (NUMBER_FIELD_DUAL_BASIS_EXPANSION), and an     *)
(* embedding maps Tr(z) to the sum of the conjugates of z                    *)
(* (NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS), so f y <= C d^s whenever all     *)
(* |g y| <= d (NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND). If f were     *)
(* equivalent to no infinite place, Artin-Whaples                            *)
(* (ABSOLUTE_VALUE_WEAK_APPROXIMATION) for f and the infinite places, which  *)
(* are pairwise inequivalent since they all take the value 2 at 2            *)
(* (INFINITE_PLACES_INEQUIVALENT), would give x with f x > 1 and |g x| <= e  *)
(* < 1 for all g, and f(x)^m = f(x^m) <= C (e^s)^m fails for m large. A      *)
(* finite and an infinite place differ at 2, and two finite places are       *)
(* compared by NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT         *)
(* (FINITE_PLACE_INEQUIVALENT).                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Two real lemmas, and the archimedean absolute values on the prime         *)
(* subfield of a field of characteristic 0 or a number field.                *)
(* ------------------------------------------------------------------------- *)

let REAL_RPOW_EQ_RPOW_IMP = prove
 (`!a b s t. &0 <= a /\ &0 <= b /\ &0 < t /\ a rpow s = b rpow t
             ==> b = a rpow (s / t)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(b rpow t) rpow (inv t)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RPOW_RPOW; real_div]]);;

let REAL_MUL_LT_INV_ABS_ADD1 = prove
 (`!c q. &0 <= q /\ q < inv(abs c + &1) ==> c * q < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q * (abs(c:real) + &1) < &1` MP_TAC THENL
   [UNDISCH_TAC `q < inv(abs c + &1)` THEN
    SIMP_TAC[GSYM REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs(c:real) + &1`] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:real) * q <= abs c * q` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT = prove
 (`!k (f:A->real).
        field k /\ ring_char k = 0 /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?s. &0 < s /\ s <= &1 /\
                !a. f(ring_of_int k a) = abs(real_of_int a) rpow s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] OSTROWSKI_PRIME_SUBFIELD) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_SUBFIELD_GENERATED;
               NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; REAL_NOT_LE] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:int` o CONJUNCT1) THEN
    EXISTS_TAC `ring_of_int k n:A` THEN
    REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 0 o CONJUNCTS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; int_of_num_th;
              int_neg_th; REAL_ABS_NEG; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_OF_NUM]);;

let NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD = prove
 (`!k (f:A->real).
        number_field k /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?s. &0 < s /\ s <= &1 /\
                !g x. g IN complex_embeddings k /\
                      x IN ring_carrier(subfield_generated k {})
                      ==> f x = norm(g x) rpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:A->complex`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` PRIME_SUBFIELD_CHAR_0) THEN
  ASM_REWRITE_TAC[EXTENSION] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; RING_OF_INT; COMPLEX_RING_DIV] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
              RPOW_DIV]);;

(* ------------------------------------------------------------------------- *)
(* A trace-dual pair of bases, and the bound of an archimedean absolute      *)
(* value by the absolute values of the conjugates.                           *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_DUAL_BASIS = prove
 (`!k:A ring.
        number_field k
        ==> ?n w w'.
              free_basis (subfield_generated k {},k) I n w /\
              (!j. j < n ==> w' j IN ring_carrier k) /\
              (!i j. i < n /\ j < n
                     ==> algebra_trace (subfield_generated k {},k) I
                           (ring_mul k (w i) (w' j)) =
                         if i = j then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated k {},k)
                    (I:A->A)` THEN
  SUBGOAL_THEN
   `!i. i < n ==> (w:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
    NUMBER_FIELD_CODIFFERENT_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num->num->int` (ASSUME_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `d = ring_of_int k (number_field_discriminant k):A` THEN
  ABBREV_TAC `g = \j. ring_sum k {m | m < n}
     (\m. ring_mul k (ring_of_int k ((M:num->num->int) j m))
                     ((w:num->A) m))` THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier(subfield_generated k {}) /\
    ~(d = ring_0 k) /\ (!j. (g:num->A) j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "g"] THEN
    REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED; RING_SUM] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; NUMBER_FIELD_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k d IN ring_carrier(subfield_generated k {}) /\
    ring_inv k d IN ring_carrier k /\
    ring_mul k (ring_inv k d) d = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_IN_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `w:num->A`; `\j. ring_mul k (ring_inv k d) ((g:num->A) j)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FREE_BASIS_FIELD];
    ASM_SIMP_TAC[RING_MUL];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (w i) (ring_mul k (ring_inv k d) ((g:num->A) j)) =
      ring_mul k (ring_inv k d) (ring_mul k ((w:num->A) i) (g j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) a (ring_mul r b c) =
        ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[NUMBER_FIELD_TRACE_SCALAR_MUL; RING_MUL] THEN
      EXPAND_TAC "g" THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]]);;

let NUMBER_FIELD_DUAL_BASIS_EXPANSION = prove
 (`!k:A ring n w w' y.
        number_field k /\
        free_basis (subfield_generated k {},k) I n w /\
        (!j. j < n ==> w' j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> algebra_trace (subfield_generated k {},k) I
                     (ring_mul k (w i) (w' j)) =
                   if i = j then ring_1 k else ring_0 k) /\
        y IN ring_carrier k
        ==> y = ring_sum k {i | i < n}
                  (\i. ring_mul k
                         (algebra_trace (subfield_generated k {},k) I
                            (ring_mul k (w' i) y))
                         (w i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:A` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < n ==> (c:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> algebra_trace (subfield_generated k {},k) I
              (ring_mul k ((w':num->A) j) y) = (c:num->A) j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `{i:num | i < n}`; `c:num->A`; `w:num->A`;
                   `(w':num->A) j`] NUMBER_FIELD_TRACE_MUL_LINCOMB) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {i | i < n} (\i. if i = j then (c:num->A) j
                                  else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul k ((w':num->A) j) ((w:num->A) i) =
        ring_mul k (w i) (w' j)`
      SUBST1_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND = prove
 (`!k (f:A->real).
        number_field k /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?s C. &0 < s /\ s <= &1 /\
                  !y d. y IN ring_carrier k /\ &0 <= d /\
                        (!g. g IN complex_embeddings k ==> norm(g y) <= d)
                        ==> f y <= C * d rpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DUAL_BASIS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `w:num->A`; `w':num->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `?g0:A->complex. g0 IN complex_embeddings k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INFINITE_PLACES_NONEMPTY) THEN
    ASM_REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`s:real`;
    `sum {i | i < n}
       (\i. sum (complex_embeddings k)
              (\g. norm((g:A->complex)((w':num->A) i))) rpow s *
            (f:A->real)((w:num->A) i))`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `d:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`; `y:A`]
    NUMBER_FIELD_DUAL_BASIS_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ABBREV_TAC
   `t = \i. algebra_trace (subfield_generated k {},k) I
              (ring_mul k ((w':num->A) i) y)` THEN
  SUBGOAL_THEN
   `!i. (t:num->A) i IN ring_carrier(subfield_generated k {}) /\
        t i IN ring_carrier k`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. algebra_trace (subfield_generated k {},k) I
          (ring_mul k ((w':num->A) i) y) = (t:num->A) i`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {i | i < n}
        (\i. (f:A->real)(ring_mul k ((t:num->A) i) ((w:num->A) i)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`;
                    `\i. ring_mul k ((t:num->A) i) ((w:num->A) i)`;
                    `{i:num | i < n}`] ABSOLUTE_VALUE_RING_SUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(t:num->A) i`; `(w:num->A) i`]
    ABSOLUTE_VALUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(f:A->real)((t:num->A) i) = norm((g0:A->complex)(t i)) rpow s`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[ABSOLUTE_VALUE_POS]] THEN
  REWRITE_TAC[GSYM RPOW_MUL] THEN
  MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  EXPAND_TAC "t" THEN
  SUBGOAL_THEN `ring_mul k ((w':num->A) i) y IN ring_carrier k` ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `ring_mul k ((w':num->A) i) y`]
    NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN
  CONJ_TAC THENL [ASM_SMT_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (h:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`(w':num->A) i`; `y:A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The infinite places at the integers; distinct ones are inequivalent.      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM = prove
 (`!k (g:A->complex) n.
        g IN complex_embeddings k ==> norm(g(ring_of_num k n)) = &n`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let INFINITE_PLACES_POS_LE = prove
 (`!k (v:A->real) x. v IN infinite_places k ==> &0 <= v x`,
  REWRITE_TAC[infinite_places; IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let INFINITE_PLACES_RING_OF_NUM = prove
 (`!k (v:A->real) n.
        v IN infinite_places k ==> v(ring_of_num k n) = &n`,
  REWRITE_TAC[infinite_places; IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (CONJUNCT1 th)]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let INFINITE_PLACES_INEQUIVALENT = prove
 (`!k (v:A->real) w s.
        v IN infinite_places k /\ w IN infinite_places k /\
        (!x. x IN ring_carrier k ==> w x = v x rpow s)
        ==> w = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s:real = &1` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`&2:real`; `s:real`; `&1:real`] RPOW_INJ) THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RPOW_POW; REAL_POW_1]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(x:A->real) IN infinite_places (k:A ring)`)
      (concl th)))) THEN
  REWRITE_TAC[infinite_places; IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_THEN(CONJUNCTS_THEN2
    SUBST_ALL_TAC ASSUME_TAC) THEN
  X_GEN_TAC `h:A->complex` THEN DISCH_THEN(CONJUNCTS_THEN2
    SUBST_ALL_TAC ASSUME_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM;
    EXTENSIONAL]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean absolute values of a number field.                        *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT = prove
 (`!k (f:A->real).
        number_field k /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?!v. v IN infinite_places k /\
                 ?s. &0 < s /\ !x. x IN ring_carrier k ==> f x = v x rpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`v1:A->real`; `v2:A->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s1:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `s2:real` STRIP_ASSUME_TAC))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_PLACES_INEQUIVALENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `s1 / s2:real`] THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_RPOW_EQ_RPOW_IMP THEN
    ASM_SMT_TAC[INFINITE_PLACES_POS_LE]] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bound"))))) THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier k /\ &1 < (f:A->real) a`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; REAL_NOT_LE] THEN
    MESON_TAC[RING_OF_INT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(LABEL_TAC "no") THEN
  SUBGOAL_THEN `~((f:A->real) IN infinite_places k)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "no" (MP_TAC o SPEC `f:A->real`) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `&1:real` THEN REWRITE_TAC[REAL_LT_01; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  ABBREV_TAC `e = min (&1 / &2) (((f:A->real) a - &1) / &2)` THEN
  SUBGOAL_THEN `&0 < e /\ e < &1 /\ &1 + e < (f:A->real) a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `\v:A->real. v`;
    `\v:A->real. if v = f then (a:A) else ring_0 k`;
    `(f:A->real) INSERT infinite_places k`; `e:real`]
   ABSOLUTE_VALUE_WEAK_APPROXIMATION)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_INSERT; FINITE_INFINITE_PLACES]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `&1 < (f:A->real)(ring_0 k)` THEN
          ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[PLACES_ABSOLUTE_VALUE;
                        INFINITE_PLACES_SUBSET_PLACES; SUBSET];
          ALL_TAC] THEN
        EXISTS_TAC `ring_of_num k 2:A` THEN
        ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o AP_TERM `v:A->real`) THEN
        ASM_SIMP_TAC[INFINITE_PLACES_RING_OF_NUM] THEN
        SUBGOAL_THEN `absolute_value k (v:A->real)` ASSUME_TAC THENL
         [ASM_SMT_TAC[PLACES_ABSOLUTE_VALUE;
                        INFINITE_PLACES_SUBSET_PLACES; SUBSET];
          ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC]];
      REWRITE_TAC[IN_INSERT] THEN
      MAP_EVERY X_GEN_TAC [`v:A->real`; `w:A->real`] THEN
      ASM_CASES_TAC `v:A->real = f` THEN ASM_CASES_TAC `w:A->real = f` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [DISCH_TAC THEN USE_THEN "no" (MP_TAC o SPEC `w:A->real`) THEN
        REWRITE_TAC[] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC ABSOLUTE_VALUE_EQUIVALENT_SYM THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN USE_THEN "no" (MP_TAC o SPEC `v:A->real`) THEN
        REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `w:A->real`; `c:real`]
          INFINITE_PLACES_INEQUIVALENT) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small")) THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k ==> norm(g x) <= e`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\y:A. norm((g:A->complex) y)) IN infinite_places k`
    ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "small" (MP_TAC o SPEC `\y:A. norm((g:A->complex) y)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
    COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_SUB_RZERO; ASSUME `(x:A) IN ring_carrier k`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "small" (K ALL_TAC) THEN REMOVE_THEN "no" (K ALL_TAC) THEN
  SUBGOAL_THEN `&1 < (f:A->real) x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `x:A`; `ring_sub k x (a:A)`]
      ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN `ring_sub k x (ring_sub k x a) = (a:A)` SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_sub (r:A ring) x (ring_sub r x a) = a`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (f:A->real) x pow m <= C * (e rpow s) pow m`
  (LABEL_TAC "pow") THENL
   [X_GEN_TAC `m:num` THEN
    REMOVE_THEN "bound"
     (MP_TAC o SPECL [`ring_pow k (x:A) m`; `(e:real) pow m`]) THEN
    ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL;
                 REAL_POW_LE; REAL_LT_IMP_LE] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
      REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_NORM_POW] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= (c:real)`) THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(e:real) rpow s`; `inv(abs C + &1)`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM (SPEC `s:real` RPOW_ONE)] THEN
    MATCH_MP_TAC RPOW_LT2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  REMOVE_THEN "pow" (MP_TAC o SPEC `m:num`) THEN
  MP_TAC(SPECL [`m:num`; `(f:A->real) x`] REAL_POW_LE_1) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`C:real`; `((e:real) rpow s) pow m`]
    REAL_MUL_LT_INV_ABS_ADD1) THEN
  ASM_SIMP_TAC[REAL_POW_LE; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  REAL_ARITH_TAC);;

let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE = prove
 (`!k (f:A->real).
        number_field k /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?g s. g IN complex_embeddings k /\ &0 < s /\ s <= &1 /\
                  (!x. x IN ring_carrier k ==> f x = norm(g x) rpow s) /\
                  !h t. h IN complex_embeddings k /\ &0 < t /\
                        (!x. x IN ring_carrier k ==> f x = norm(h x) rpow t)
                        ==> t = s /\
                            (h = g \/
                             h = RESTRICTION (ring_carrier k) (cnj o g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h t. (h:A->complex) IN complex_embeddings k /\
          (!x. x IN ring_carrier k ==> (f:A->real) x = norm(h x) rpow t)
          ==> f(ring_of_num k 2) = &2 rpow t`
  (LABEL_TAC "two") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM; COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "uniq")) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` (CONJUNCTS_THEN2 MP_TAC
    (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->complex`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  MAP_EVERY EXISTS_TAC [`g:A->complex`; `s:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "two" (MP_TAC o SPECL [`g:A->complex`; `s:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `2`]
      ABSOLUTE_VALUE_RING_OF_NUM_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:real`; `&1:real`; `&2:real`] RPOW_MONO_LE_EQ) THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:A->complex`; `t:real`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "two" (MP_TAC o SPECL [`h:A->complex`; `t:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "two" (MP_TAC o SPECL [`g:A->complex`; `s:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RPOW_INJ; REAL_ARITH `&0 < &2:real`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "uniq" (MP_TAC o SPECL
   [`\x:A. norm((h:A->complex) x)`; `\x:A. norm((g:A->complex) x)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    CONJ_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `h:A->complex` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_FUN_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The places: inequivalence, nontriviality, Ostrowski for number fields     *)
(* and weak approximation.                                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_PLACE_RING_OF_NUM = prove
 (`!k (P:A->bool) n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> &0 <= finite_place k P (ring_of_num k n) /\
            finite_place k P (ring_of_num k n) <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_PLACE) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; RING_OF_NUM]);;

let FINITE_PLACE_NONTRIVIAL = prove
 (`!k (P:A->bool).
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                ~(finite_place k P x = &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x:A. x IN P /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC `~(P:A->bool = {ring_0 k})` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FINITE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let FINITE_PLACE_INEQUIVALENT = prove
 (`!k (P:A->bool) Q s.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
        &0 < s /\
        (!x. x IN ring_carrier k
             ==> finite_place k Q x = finite_place k P x rpow s)
        ==> Q = P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `finite_place k (Q:A->bool)`]
    NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PLACE; FINITE_PLACE_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[finite_place]) THEN
  REWRITE_TAC[finite_place] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1:real` THEN REWRITE_TAC[REAL_LT_01; RPOW_POW; REAL_POW_1];
    EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[]]);;

let PLACES_INEQUIVALENT = prove
 (`!k (v:A->real) w s.
        number_field k /\ v IN places k /\ w IN places k /\ &0 < s /\
        (!x. x IN ring_carrier k ==> w x = v x rpow s)
        ==> w = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PLACES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "v")
    (CONJUNCTS_THEN2 (LABEL_TAC "w") STRIP_ASSUME_TAC))) THEN
  REMOVE_THEN "v" (DISJ_CASES_THEN2
    (X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  REMOVE_THEN "w" (DISJ_CASES_THEN2
    (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC FINITE_PLACE_INEQUIVALENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `s:real`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2`]
      FINITE_PLACE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`finite_place k (P:A->bool) (ring_of_num k 2)`; `&1:real`;
                   `s:real`] RPOW_LE2) THEN
    ASM_SIMP_TAC[RPOW_ONE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`; `2`]
      FINITE_PLACE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&2:real`; `s:real`] RPOW_LT_1) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC INFINITE_PLACES_INEQUIVALENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `s:real`] THEN ASM_REWRITE_TAC[]]);;

let PLACES_NONTRIVIAL = prove
 (`!k (v:A->real).
        number_field k /\ v IN places k
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(v x = &1)`,
  REWRITE_TAC[IN_PLACES] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[FINITE_PLACE_NONTRIVIAL]; ALL_TAC] THEN
  EXISTS_TAC `ring_of_num k 2:A` THEN
  ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `v:A->real`) THEN
  SUBGOAL_THEN `absolute_value k (v:A->real)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PLACES_ABSOLUTE_VALUE; INFINITE_PLACES_SUBSET_PLACES;
                  SUBSET];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; INFINITE_PLACES_RING_OF_NUM] THEN
    REAL_ARITH_TAC]);;

let PLACES_NONARCHIMEDEAN = prove
 (`!k (v:A->real).
        number_field k /\ v IN places k
        ==> (nonarchimedean_absolute_value k v <=> v IN finite_places k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [IN_PLACES]) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[FINITE_PLACE] THEN
    REWRITE_TAC[finite_places] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPEC `k:A ring` FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:A->real) IN infinite_places k` THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->complex` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN] THEN
    REWRITE_TAC[GSYM infinite_places] THEN
    MATCH_MP_TAC(SET_RULE
     `(x:B) IN t ==> DISJOINT s t ==> ~(x IN s)`) THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[]]);;

let NUMBER_FIELD_ABSOLUTE_VALUE_PLACE = prove
 (`!k (f:A->real).
        number_field k /\ absolute_value k f /\
        (?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(f x = &1))
        ==> ?!v. v IN places k /\
                 ?s. &0 < s /\ !x. x IN ring_carrier k ==> f x = v x rpow s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `nonarchimedean_absolute_value k (f:A->real)` THENL
     [MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
        NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o
        CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
      EXISTS_TAC `finite_place k (P:A->bool)` THEN
      ASM_SIMP_TAC[FINITE_PLACE_IN_PLACES] THEN
      EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[finite_place];
      MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
        NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [EXISTS_UNIQUE_THM]) THEN
      MESON_TAC[INFINITE_PLACES_SUBSET_PLACES; SUBSET]];
    MAP_EVERY X_GEN_TAC [`v1:A->real`; `v2:A->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s1:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `s2:real` STRIP_ASSUME_TAC))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PLACES_INEQUIVALENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `s1 / s2:real`] THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_RPOW_EQ_RPOW_IMP THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS; PLACES_ABSOLUTE_VALUE]]);;

let NUMBER_FIELD_WEAK_APPROXIMATION_PLACES = prove
 (`!k (s:(A->real)->bool) a e.
        number_field k /\ FINITE s /\ s SUBSET places k /\
        (!v. v IN s ==> a v IN ring_carrier k) /\ &0 < e
        ==> ?x. x IN ring_carrier k /\
                !v. v IN s ==> v(ring_sub k x (a v)) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `\v:A->real. v`; `a:(A->real)->A`; `s:(A->real)->bool`;
    `e:real`] ABSOLUTE_VALUE_WEAK_APPROXIMATION)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PLACES_ABSOLUTE_VALUE; PLACES_NONTRIVIAL; SUBSET];
    MAP_EVERY X_GEN_TAC [`v:A->real`; `w:A->real`] THEN STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `w:A->real`; `c:real`]
      PLACES_INEQUIVALENT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]]);;
