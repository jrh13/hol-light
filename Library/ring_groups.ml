(* ========================================================================= *)
(* The additive group and the unit group of a ring.                          *)
(*                                                                           *)
(*   ring_additive_group r = the group of r under ring_add r, with identity  *)
(*                           ring_0 r and inverse ring_neg r                 *)
(*   unit_group r          = the group of the units of r under ring_mul r,   *)
(*                           with identity ring_1 r and inverse ring_inv r   *)
(*                                                                           *)
(* Main results: the characterizations RING_ADDITIVE_GROUP and UNIT_GROUP    *)
(* (in the style of INTEGER_GROUP); both groups are abelian, finite sums in  *)
(* the additive group are ring sums (GROUP_SUM_RING_ADDITIVE_GROUP), and     *)
(* powers and finite products in the unit group are the ring ones            *)
(* (UNIT_GROUP_POW, UNIT_GROUP_SUM); ideals and subrings are subgroups of    *)
(* the additive group (RING_IDEAL_IMP_SUBGROUP,                              *)
(* SUBRING_IMP_SUBGROUP_ADDITIVE); the units of a field are its nonzero      *)
(* elements (FIELD_UNIT_GROUP); ring homomorphisms induce group              *)
(* homomorphisms of both groups (GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP,     *)
(* GROUP_HOMOMORPHISM_UNIT_GROUP); the units of a subring form a subgroup of *)
(* the units, isomorphic to the unit group of the subring by the identity    *)
(* (UNIT_GROUP_SUBRING_GENERATED); and distinct homomorphisms from a group   *)
(* into the units of an integral domain are linearly independent             *)
(* (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT, Dedekind's independence of        *)
(* characters).                                                              *)
(*                                                                           *)
(* Also: the unit group is finitely generated iff every unit is a product of *)
(* natural powers of finitely many units (FINITELY_GENERATED_UNIT_GROUP);    *)
(* isomorphic finite rings have equally many units and a product of two      *)
(* finite rings has the product of their numbers of units                    *)
(* (ISOMORPHIC_RING_CARD_UNITS, CARD_UNITS_PROD_RING); positive real         *)
(* multiplicative functions on a group respect the identity, inverses,       *)
(* powers and finite products (GROUP_REAL_MULTIPLICATIVE_ID_INV_POW,         *)
(* GROUP_REAL_MULTIPLICATIVE_ZPOW, GROUP_REAL_MULTIPLICATIVE_SUM).           *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The additive group of a ring. Finite sums in it are ring sums             *)
(* (GROUP_SUM_RING_ADDITIVE_GROUP).                                          *)
(* ------------------------------------------------------------------------- *)

let ring_additive_group = new_definition
 `ring_additive_group (r:A ring) =
        group(ring_carrier r,ring_0 r,ring_neg r,ring_add r)`;;

let RING_ADDITIVE_GROUP = prove
 (`(!r:A ring. group_carrier(ring_additive_group r) = ring_carrier r) /\
   (!r:A ring. group_id(ring_additive_group r) = ring_0 r) /\
   (!r:A ring. group_inv(ring_additive_group r) = ring_neg r) /\
   (!r:A ring. group_mul(ring_additive_group r) = ring_add r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ring_additive_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM ring_additive_group] THEN ANTS_TAC THENL
   [SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_ADD_ASSOC; RING_ADD_LZERO;
             RING_ADD_RZERO; RING_ADD_LNEG; RING_ADD_RNEG];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let ABELIAN_RING_ADDITIVE_GROUP = prove
 (`!r:A ring. abelian_group(ring_additive_group r)`,
  REWRITE_TAC[abelian_group; RING_ADDITIVE_GROUP] THEN
  MESON_TAC[RING_ADD_SYM]);;

let GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism(ring_additive_group r,ring_additive_group r') f`,
  SIMP_TAC[ring_homomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP]);;

let GROUP_SUM_RING_ADDITIVE_GROUP = prove
 (`!r s (f:K->A). group_sum (ring_additive_group r) s f = ring_sum r s f`,
  let lemma = prove
   (`!r s (f:K->A).
          FINITE s ==> group_sum (ring_additive_group r) s f = ring_sum r s f`,
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                RING_SUM_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; ABELIAN_RING_ADDITIVE_GROUP;
                 FINITE_RESTRICT; RING_SUM_CLAUSES; RING_ADDITIVE_GROUP]) in
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GROUP_SUM_EXPAND_CASES] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; IN_DIFF; IN_SING] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[lemma] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_SUM_RESTRICT] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_SUM_SUPPORT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_TRIVIAL THEN
    ASM_REWRITE_TAC[INFINITE]]);;

let RING_IDEAL_IMP_SUBGROUP = prove
 (`!r j:A->bool. ring_ideal r j ==> j subgroup_of ring_additive_group r`,
  SIMP_TAC[ring_ideal; subgroup_of; RING_ADDITIVE_GROUP]);;

let SUBRING_IMP_SUBGROUP_ADDITIVE = prove
 (`!r s:A->bool. s subring_of r ==> s subgroup_of ring_additive_group r`,
  SIMP_TAC[subring_of; subgroup_of; RING_ADDITIVE_GROUP]);;

let CARRIER_SUBGROUP_GENERATED_RING_IDEAL = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> group_carrier(subgroup_generated (ring_additive_group r) j) = j`,
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RING_IDEAL_IMP_SUBGROUP]);;

let RING_ADDITIVE_GROUP_PRODUCT_RING = prove
 (`!k (r:K->A ring).
        ring_additive_group(product_ring k r) =
        product_group k (\i. ring_additive_group(r i))`,
  REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PRODUCT_GROUP; PRODUCT_RING]);;

let RING_ADDITIVE_GROUP_RESTRICTED_PRODUCT_RING = prove
 (`!k (r:K->A ring) s.
        (!i. i IN k ==> s i subring_of r i)
        ==> ring_additive_group(restricted_product_ring k r s) =
            restricted_product_group k (\i. ring_additive_group(r i)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUPS_EQ] THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RESTRICTED_PRODUCT_GROUP;
               RESTRICTED_PRODUCT_RING; SUBRING_IMP_SUBGROUP_ADDITIVE]);;

(* ------------------------------------------------------------------------- *)
(* The unit group and its basic properties.                                  *)
(* ------------------------------------------------------------------------- *)

let unit_group = new_definition
 `unit_group (r:A ring) =
  group({x | ring_unit r x},ring_1 r,ring_inv r,ring_mul r)`;;

let UNIT_GROUP = prove
 (`(!r:A ring. group_carrier(unit_group r) = {x | ring_unit r x}) /\
   (!r:A ring. group_id(unit_group r) = ring_1 r) /\
   (!r:A ring. group_inv(unit_group r) = ring_inv r) /\
   (!r:A ring. group_mul(unit_group r) = ring_mul r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl unit_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM unit_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_1; RING_UNIT_INV; RING_UNIT_MUL] THEN
    SIMP_TAC[RING_MUL_LINV; RING_MUL_RINV] THEN
    MESON_TAC[RING_MUL_ASSOC; RING_MUL_LID; RING_MUL_RID;
              RING_UNIT_IN_CARRIER];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let ABELIAN_UNIT_GROUP = prove
 (`!r:A ring. abelian_group(unit_group r)`,
  REWRITE_TAC[abelian_group; UNIT_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[RING_MUL_SYM; RING_UNIT_IN_CARRIER]);;

let UNIT_GROUP_POW = prove
 (`!r:A ring x n. group_pow (unit_group r) x n = ring_pow r x n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_pow; UNIT_GROUP]);;

let UNIT_GROUP_SUM = prove
 (`!r:A ring s (f:K->A).
        FINITE s /\ (!i. i IN s ==> ring_unit r (f i))
        ==> group_sum (unit_group r) s f = ring_product r s f`,
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS); FINITE_RESTRICT;
           ABELIAN_GROUP_SUM_CLAUSES; ABELIAN_UNIT_GROUP; FORALL_IN_INSERT;
           RING_PRODUCT_CLAUSES; UNIT_GROUP; IN_ELIM_THM;
           RING_UNIT_IN_CARRIER]);;

(* An integer power of the negative of a unit in the unit group is the same  *)
(* power of the unit or its negative (UNIT_GROUP_ZPOW_RING_NEG). The unit    *)
(* group is finitely generated iff every unit is a product of natural powers *)
(* of finitely many units (FINITELY_GENERATED_UNIT_GROUP).                   *)
let UNIT_GROUP_ZPOW_RING_NEG = prove
 (`!r (x:A) n.
        ring_unit r x
        ==> group_zpow (unit_group r) (ring_neg r x) n =
            group_zpow (unit_group r) x n \/
            group_zpow (unit_group r) (ring_neg r x) n =
            ring_neg r (group_zpow (unit_group r) x n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow (unit_group r) (ring_neg r (ring_1 r)) n = ring_1 r \/
    group_zpow (unit_group r) (ring_neg r (ring_1 r)) n =
    ring_neg r (ring_1 (r:A ring))`
  MP_TAC THENL
   [SPEC_TAC(`n:int`,`n:int`) THEN
    REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
    SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE; UNIT_GROUP] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_INV_1] THEN DISJ2_TAC THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN
    SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL_LID;
             RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg r x = ring_mul r (ring_neg r (ring_1 r)) (x:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_UNIT_IN_CARRIER; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group r:A group`; `ring_neg r (ring_1 r):A`; `x:A`;
                 `n:int`] ABELIAN_GROUP_MUL_ZPOW) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `group_zpow (unit_group r) (x:A) n IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MP_TAC(ISPECL [`unit_group r:A group`; `x:A`; `n:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LNEG; RING_1]);;

let FINITELY_GENERATED_UNIT_GROUP = prove
 (`!r:A ring.
        finitely_generated_group(unit_group r) <=>
        ?t. FINITE t /\ (!u. u IN t ==> ring_unit r u) /\
            !u. ring_unit r u
                ==> ?n. u = ring_product r t (\v. ring_pow r v (n v))`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `unit_group(r:A ring)`
      FINITELY_GENERATED_ABELIAN_GROUP_POW) THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[UNIT_GROUP_POW; UNIT_GROUP_SUM; RING_UNIT_POW];
    REWRITE_TAC[finitely_generated_group; SUBGROUP_GENERATED_SUPERSET] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:A->num` SUBST1_TAC o C MATCH_MP
     (ASSUME `ring_unit r (u:A)`)) THEN
    W(MP_TAC o PART_MATCH (rand o rand) UNIT_GROUP_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[RING_UNIT_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; GSYM UNIT_GROUP_POW] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_SIMP_TAC[SUBGROUP_SUBGROUP_GENERATED; SUBGROUP_GENERATED_INC_GEN;
                 UNIT_GROUP; IN_ELIM_THM]]);;

let FIELD_UNIT_GROUP = prove
 (`!k:A ring.
        field k
        ==> group_carrier(unit_group k) = ring_carrier k DIFF {ring_0 k}`,
  SIMP_TAC[UNIT_GROUP; FIELD_UNIT; EXTENSION; IN_ELIM_THM; IN_DIFF;
           IN_SING]);;

let CARD_UNIT_GROUP_FIELD = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD(group_carrier(unit_group f)) = CARD(ring_carrier f) - 1`,
  SIMP_TAC[FIELD_UNIT_GROUP; CARD_DELETE; RING_0;
           SET_RULE `(s:A->bool) DIFF {a} = s DELETE a`]);;

let SUBGROUP_POSITIVE_REALS = prove
 (`{x:real | &0 < x} subgroup_of unit_group real_ring`,
  REWRITE_TAC[subgroup_of; UNIT_GROUP; REAL_RING_INV; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV] THEN
  SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_01; REAL_LT_INV; REAL_LT_MUL]);;

(* Positive real multiplicative functions on a group (with values in the     *)
(* subgroup of SUBGROUP_POSITIVE_REALS) map the identity to 1, inverses to   *)
(* inverses and powers to powers (GROUP_REAL_MULTIPLICATIVE_ID_INV_POW,      *)
(* GROUP_REAL_MULTIPLICATIVE_ZPOW), and finite products in an abelian group  *)
(* to products of reals (GROUP_REAL_MULTIPLICATIVE_SUM).                     *)
let GROUP_REAL_MULTIPLICATIVE_ID_INV_POW = prove
 (`!G (g:A->real).
        (!x. x IN group_carrier G ==> &0 < g x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> g(group_mul G x y) = g x * g y)
        ==> g(group_id G) = &1 /\
            (!x. x IN group_carrier G ==> g(group_inv G x) = inv(g x)) /\
            (!x n. x IN group_carrier G ==> g(group_pow G x n) = g x pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD `&0:real < x /\ x * x = x ==> x = &1`) THEN
    ASM_MESON_TAC[GROUP_ID; GROUP_MUL_LID];
    DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> y = inv x`) THEN
      ASM_MESON_TAC[GROUP_INV; GROUP_MUL_RINV];
      SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
      ASM_SIMP_TAC[group_pow; real_pow; GROUP_POW]]]);;

let GROUP_REAL_MULTIPLICATIVE_ZPOW = prove
 (`!G (g:A->real) x n.
        (!x. x IN group_carrier G ==> &0 < g x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> g(group_mul G x y) = g x * g y) /\
        x IN group_carrier G
        ==> g(group_zpow G x n) = g x zpow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->real`]
    GROUP_REAL_MULTIPLICATIVE_ID_INV_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN SPEC_TAC(`n:int`,`n:int`) THEN
  REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; REAL_ZPOW_POW] THEN
  ASM_SIMP_TAC[GROUP_POW]);;

let GROUP_REAL_MULTIPLICATIVE_SUM = prove
 (`!G (g:A->real) (x:K->A) t.
        abelian_group G /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> g(group_mul G x y) = g x * g y) /\
        g(group_id G) = &1 /\
        FINITE t /\ (!i. i IN t ==> x i IN group_carrier G)
        ==> g(group_sum G t x) = product t (\i. g(x i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS); PRODUCT_CLAUSES;
               ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FORALL_IN_INSERT;
               GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms and subrings.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_UNIT_GROUP = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism(unit_group r,unit_group r') f`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_MUL;
            RING_UNIT_IN_CARRIER]);;

(* The two groups are not equal in general: the inverse functions differ     *)
(* outside the units of the subring.                                         *)

let UNIT_GROUP_SUBRING_GENERATED = prove
 (`!r:A ring s.
        {x | ring_unit (subring_generated r s) x} subgroup_of unit_group r /\
        group_isomorphism
         (unit_group(subring_generated r s),
          subgroup_generated (unit_group r)
                             {x | ring_unit (subring_generated r s) x}) I`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`] RING_HOMOMORPHISM_INCLUSION) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP SUBGROUP_GROUP_IMAGE th)) THEN
  REWRITE_TAC[group_image; IMAGE_ID; UNIT_GROUP] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; I_DEF; IMAGE_ID;
               UNIT_GROUP; SUBSET_REFL]);;

(* The units of the image of a monomorphism are the images of the units      *)
(* (RING_MONOMORPHISM_UNITS_IMAGE), an isomorphism maps the units onto the   *)
(* units (RING_ISOMORPHISM_IMAGE_UNITS), so isomorphic finite rings have     *)
(* equally many units (ISOMORPHIC_RING_CARD_UNITS), and the units of a       *)
(* binary product are the pairs of units (RING_UNIT_PROD_RING,               *)
(* UNIT_GROUP_PROD_RING), so for finite rings their number is the product of *)
(* the numbers of units (CARD_UNITS_PROD_RING).                              *)
let RING_MONOMORPHISM_UNITS_IMAGE = prove
 (`!r r' (f:A->B).
        ring_monomorphism(r,r') f
        ==> {y | ring_unit (subring_generated r' (IMAGE f (ring_carrier r)))
                           y} =
            IMAGE f {u | ring_unit r u}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `IMAGE (f:A->B) (ring_carrier r) subring_of r'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`] SUBRING_RING_IMAGE) THEN
    ASM_REWRITE_TAC[ring_image];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[ring_unit] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism(r,r') (f:A->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    UNDISCH_TAC `ring_inv r' y = (f:A->B) b` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `y = (f:A->B) a` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RINV];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
      EXISTS_TAC `ring_inv r a:A` THEN ASM_SIMP_TAC[RING_INV] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th])]]);;

let RING_ISOMORPHISM_IMAGE_UNITS = prove
 (`!r r' (f:A->B).
        ring_isomorphism(r,r') f
        ==> IMAGE f {x | ring_unit r x} = {y | ring_unit r' y}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->A` STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    DISCH_TAC THEN EXISTS_TAC `(g:B->A) y` THEN
    ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_UNIT_IN_CARRIER]]);;

let ISOMORPHIC_RING_CARD_UNITS = prove
 (`!r r'.
        (r:A ring) isomorphic_ring (r':B ring) /\ FINITE(ring_carrier r)
        ==> CARD {y | ring_unit r' y} = CARD {x | ring_unit r x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_ring] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:A->B`) ASSUME_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_ISOMORPHISM_IMAGE_UNITS) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_INJECTIVE_EQ; RING_UNIT_IN_CARRIER];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier r:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]);;

let RING_UNIT_PROD_RING = prove
 (`!(r:A ring) (r':B ring) x y.
        ring_unit (prod_ring r r') (x,y) <=> ring_unit r x /\ ring_unit r' y`,
  REWRITE_TAC[ring_unit; PROD_RING; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  MESON_TAC[]);;

let UNIT_GROUP_PROD_RING = prove
 (`!(r:A ring) (r':B ring).
        group_isomorphism
         (unit_group(prod_ring r r'),prod_group (unit_group r) (unit_group r'))
         I`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; IMAGE_I; I_THM] THEN
  REWRITE_TAC[UNIT_GROUP; PROD_GROUP; PROD_RING] THEN
  REWRITE_TAC[EXTENSION; SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
              RING_UNIT_PROD_RING] THEN
  MESON_TAC[]);;

let CARD_UNITS_PROD_RING = prove
 (`!(r:A ring) (r':B ring).
        FINITE(ring_carrier r) /\ FINITE(ring_carrier r')
        ==> CARD {z | ring_unit (prod_ring r r') z} =
            CARD {x | ring_unit r x} * CARD {y | ring_unit r' y}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | ring_unit (prod_ring r r') z} =
    {x:A | ring_unit r x} CROSS {y:B | ring_unit r' y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                RING_UNIT_PROD_RING];
    MATCH_MP_TAC CARD_CROSS THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `ring_carrier r:A->bool`;
      EXISTS_TAC `ring_carrier r':B->bool`] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]);;

let UNIT_GROUP_PRODUCT_RING = prove
 (`!k (r:K->A ring).
        group_isomorphism
         (unit_group(product_ring k r),product_group k (\i. unit_group(r i)))
         I`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; IMAGE_I; I_THM] THEN
  REWRITE_TAC[UNIT_GROUP; PRODUCT_GROUP; PRODUCT_RING] THEN
  REWRITE_TAC[RING_UNIT_PRODUCT_RING;
              SET_RULE `{x | x IN s} = s:(K->A)->bool`] THEN
  REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[]);;

let UNIT_GROUP_RESTRICTED_PRODUCT_RING = prove
 (`!k (r:K->A ring) s.
        (!i. i IN k ==> s i subring_of r i)
        ==> group_isomorphism
             (unit_group(restricted_product_ring k r s),
              restricted_product_group k (\i. unit_group(r i))
               (\i. {x | ring_unit (subring_generated (r i) (s i)) x})) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(restricted_product_group k (\i. unit_group((r:K->A ring) i))
      (\i. {x | ring_unit (subring_generated (r i) (s i)) x})) =
    group_carrier(unit_group(restricted_product_ring k r s))`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) (CONJUNCT1 RESTRICTED_PRODUCT_GROUP) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_SUBRING_GENERATED]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[UNIT_GROUP; RING_UNIT_RESTRICTED_PRODUCT_RING] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; IMAGE_I; I_THM] THEN
  REWRITE_TAC[SUBSET_REFL; UNIT_GROUP; RESTRICTED_PRODUCT_GROUP;
              RESTRICTED_PRODUCT_RING] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's independence of characters: distinct homomorphisms from a      *)
(* group into the units of an integral domain l are linearly independent     *)
(* over l. If a combination of them with coefficients in l vanishes on the   *)
(* group, every coefficient is 0, for an indexed family                      *)
(* (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT) and for a finite set of           *)
(* homomorphisms (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_SET). The induction  *)
(* step multiplies a vanishing combination by the values at a point y and    *)
(* subtracts (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_LEMMA).                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_LEMMA = prove
 (`!(f:K->A->B) G l s d a y.
        FINITE s /\
        (!i. i IN s ==> group_homomorphism(G,unit_group l) (f i)) /\
        (!i. i IN s ==> d i IN ring_carrier l) /\
        a IN s /\ y IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> ring_sum l s (\i. ring_mul l (d i) (f i x)) = ring_0 l)
        ==> !x. x IN group_carrier G
                ==> ring_sum l s
                     (\i. ring_mul l
                           (ring_mul l (d i) (ring_sub l (f i y) (f a y)))
                           (f i x)) = ring_0 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i x. i IN s /\ x IN group_carrier G
          ==> (f:K->A->B) i x IN ring_carrier l /\
              ring_mul l (d i) (f i x) IN ring_carrier l`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:K->A->B) i z IN ring_carrier l`
      (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    SUBGOAL_THEN `group_homomorphism(G,unit_group l) ((f:K->A->B) i)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (y:A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l s
      (\i. ring_sub l (ring_mul l (d i) ((f:K->A->B) i (group_mul G y x)))
                      (ring_mul l (f a y) (ring_mul l (d i) (f i x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(f:K->A->B) i (group_mul G y x) = ring_mul l (f i y) (f i x)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `group_homomorphism(G,unit_group l) ((f:K->A->B) i)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th])
        THEN
      REWRITE_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r c u v w:B.
        c IN ring_carrier r /\ u IN ring_carrier r /\
        v IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_mul r (ring_mul r c (ring_sub r u v)) w =
            ring_sub r (ring_mul r c (ring_mul r u w))
                       (ring_mul r v (ring_mul r c w))`) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_LMUL; RING_MUL; RING_MUL_RZERO;
                 RING_SUB_REFL; RING_0]]);;

let GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT = prove
 (`!(f:K->A->B) G l s c.
        integral_domain l /\ FINITE s /\
        (!i. i IN s ==> group_homomorphism(G,unit_group l) (f i)) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j)
               ==> ?x. x IN group_carrier G /\ ~(f i x = f j x)) /\
        (!i. i IN s ==> c i IN ring_carrier l) /\
        (!x. x IN group_carrier G
             ==> ring_sum l s (\i. ring_mul l (c i) (f i x)) = ring_0 l)
        ==> !i. i IN s ==> c i = ring_0 l`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET (s:K->bool)
            ==> !d. (!i. i IN t ==> d i IN ring_carrier l) /\
                    (!x. x IN group_carrier G
                         ==> ring_sum l t
                               (\i. ring_mul l (d i) ((f:K->A->B) i x)) =
                             ring_0 l)
                    ==> !i. i IN t ==> d i = ring_0 l`
   (fun th -> MP_TAC(SPEC `s:K->bool` th) THEN
              ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN X_GEN_TAC `d:K->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")) THEN
    MP_TAC(MP ih (ASSUME `(t:K->bool) SUBSET s`))) THEN
  SUBGOAL_THEN
   `!i. i IN a INSERT t
        ==> group_homomorphism(G,unit_group l) ((f:K->A->B) i)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN a INSERT t /\ x IN group_carrier G
          ==> (f:K->A->B) i x IN ring_carrier l`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism(G,unit_group l) ((f:K->A->B) i)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(fun ih ->
    SUBGOAL_THEN `!i. i IN t ==> (d:K->B) i = ring_0 l` ASSUME_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:K`; `a:K`]) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC
       `\j. ring_mul l (d j) (ring_sub l ((f:K->A->B) j y) (f a y))` ih) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_SUB; IN_INSERT] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`f:K->A->B`; `G:A group`; `l:B ring`;
                       `(a:K) INSERT t`; `d:K->B`; `a:K`; `y:A`]
            GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_LEMMA) THEN
        ASM_SIMP_TAC[FINITE_INSERT; IN_INSERT] THEN
        DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
        ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUB; RING_0; IN_INSERT;
                     RING_SUB_REFL; RING_MUL_LZERO; RING_MUL_RZERO;
                     RING_ADD_LZERO; RING_SUM];
        DISCH_THEN(MP_TAC o SPEC `i:K`) THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0;
                     IN_INSERT]];
      ALL_TAC]) THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT] THEN
  SUBGOAL_THEN
   `ring_sum l t
      (\i. ring_mul l (d i) ((f:K->A->B) i (group_id G))) =
    ring_0 l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; GROUP_ID; IN_INSERT];
    ALL_TAC] THEN
  REMOVE_THEN "sum" (MP_TAC o SPEC `group_id G:A`) THEN
  SUBGOAL_THEN `group_homomorphism(G,unit_group l) ((f:K->A->B) a)`
  MP_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; GROUP_ID;
    IN_INSERT; RING_MUL_LZERO; RING_SUM_0; RING_ADD_RZERO; RING_MUL_RID;
    REWRITE_RULE[UNIT_GROUP] (MATCH_MP GROUP_HOMOMORPHISM_OF_ID th)]));;

let GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_SET = prove
 (`!G l:B ring s c.
        integral_domain l /\ FINITE s /\
        (!f. f IN s ==> group_homomorphism(G,unit_group l) f) /\
        (!f g. f IN s /\ g IN s /\ ~(f = g)
               ==> ?x:A. x IN group_carrier G /\ ~(f x = g x)) /\
        (!f. f IN s ==> c f IN ring_carrier l) /\
        (!x. x IN group_carrier G
             ==> ring_sum l s (\f. ring_mul l (c f) (f x)) = ring_0 l)
        ==> !f. f IN s ==> c f = ring_0 l`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\f:A->B. f`; `G:A group`; `l:B ring`; `s:(A->B)->bool`;
                 `c:(A->B)->B`] GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* Multiplication by a unit is an automorphism of the additive group of a    *)
(* ring.                                                                     *)
(* ========================================================================= *)

let RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM = prove
 (`!r (a:A).
        ring_unit r a
        ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_automorphism; group_isomorphism] THEN
  EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
                ring_mul r (ring_inv r a) a = ring_1 r /\
                ring_mul r a (ring_inv r a) = ring_1 r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
               RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Multiples in the additive group of a ring; the additive group of the      *)
(* integers modulo n; the n-th powers of the units form a subgroup of the    *)
(* unit group.                                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_RING_ADDITIVE_GROUP = prove
 (`!(r:A ring) x n.
        x IN ring_carrier r
        ==> group_pow (ring_additive_group r) x n =
            ring_mul r (ring_of_num r n) x`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; RING_ADDITIVE_GROUP; ring_of_num] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_of_num r n:A`; `x:A`]
   (RING_RULE `!r a x:A. a IN ring_carrier r /\ x IN ring_carrier r
                         ==> ring_add r x (ring_mul r a x) =
                             ring_mul r (ring_add r a (ring_1 r)) x`)) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let GROUP_ZPOW_RING_ADDITIVE_GROUP = prove
 (`!(r:A ring) x n.
        x IN ring_carrier r
        ==> group_zpow (ring_additive_group r) x n =
            ring_mul r (ring_of_int r n) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_zpow; ring_of_int] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
               RING_MUL_LNEG; RING_OF_NUM]);;

let RING_ADDITIVE_GROUP_INTEGER_MOD_RING = prove
 (`!n. ring_additive_group(integer_mod_ring n) = integer_mod_group n`,
  GEN_TAC THEN REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[INTEGER_MOD_GROUP; INTEGER_MOD_RING] THEN
  ASM_CASES_TAC `n = 0` THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; INTEGER_MOD_RING; LE_1]);;

let RING_UNIT_POWERS_SUBGROUP = prove
 (`!r:A ring n. {ring_pow r x n | x | ring_unit r x} subgroup_of unit_group r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_POW];
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[RING_UNIT_1; RING_POW_ONE];
    REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `ring_inv r x:A` THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_INV_POW; RING_UNIT_IN_CARRIER];
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r x y:A` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL_POW; RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The carrier of the quotient of the additive group of a ring by an ideal   *)
(* is that of the quotient ring, and the unit group of the integers modulo a *)
(* prime q has q - 1 elements.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_CARRIER_QUOTIENT_RING_ADDITIVE_GROUP = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> group_carrier(quotient_group (ring_additive_group r) j) =
            ring_carrier(quotient_ring r j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:A->bool) normal_subgroup_of ring_additive_group r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP;
                  RING_IDEAL_IMP_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_RING; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[right_coset; ring_coset; group_setmul; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_SING] THEN
  X_GEN_TAC `z:A` THEN
  SUBGOAL_THEN `(j:A->bool) SUBSET ring_carrier r` MP_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN
  ASM_MESON_TAC[RING_ADD_SYM]);;

let UNIT_GROUP_INTEGER_MOD_RING_PRIME = prove
 (`!q. prime q
       ==> FINITE(group_carrier(unit_group(integer_mod_ring q))) /\
           CARD(group_carrier(unit_group(integer_mod_ring q))) = q - 1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field(integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT_GROUP; FINITE_DIFF; FINITE_INTEGER_MOD_RING] THEN
  ASM_SIMP_TAC[CARD_DIFF; FINITE_INTEGER_MOD_RING; SING_SUBSET; RING_0;
               CARD_SING; CARD_INTEGER_MOD_RING; FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* The cosets of a subset s of a ring in its additive group are the ring     *)
(* cosets ring_coset r s a (the sets a + s).                                 *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_RING_ADDITIVE_GROUP = prove
 (`!(r:A ring) s a.
        left_coset (ring_additive_group r) a s = ring_coset r s a`,
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; ring_coset; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SIMPLE_IMAGE; ETA_AX]);;

let RIGHT_COSET_RING_ADDITIVE_GROUP = prove
 (`!(r:A ring) s a.
        s SUBSET ring_carrier r /\ a IN ring_carrier r
        ==> right_coset (ring_additive_group r) s a = ring_coset r s a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; ring_coset; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM SET_TAC[]);;

(* A ring homomorphism g that maps the ideal j into the ideal k takes the    *)
(* coset of a modulo j into the coset of g a modulo k: the image of the      *)
(* coset, enlarged by k, is that coset.                                      *)
let RING_SETADD_IMAGE_RING_COSET = prove
 (`!r s (g:A->B) j k a.
        ring_homomorphism(r,s) g /\ ring_ideal r j /\ ring_ideal s k /\
        IMAGE g j SUBSET k /\ a IN ring_carrier r
        ==> ring_setadd s (IMAGE g (ring_coset r j a)) k =
            ring_coset s k (g a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group(r:A ring)`;
                 `ring_additive_group(s:B ring)`; `g:A->B`;
                 `j:A->bool`; `k:B->bool`; `a:A`]
    GROUP_SETMUL_IMAGE_RIGHT_COSET) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_IDEAL_IMP_SUBGROUP;
    RIGHT_COSET_RING_ADDITIVE_GROUP; RING_IDEAL_IMP_SUBSET;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_setadd s k (IMAGE (g:A->B) (ring_coset r j a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SETADD_SYM THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_COSET; SUBSET;
                  RING_IDEAL_IMP_SUBSET];
    REWRITE_TAC[group_setmul; ring_setadd; RING_ADDITIVE_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of a nonzero element of a field, taken in its unit group.  *)
(* ------------------------------------------------------------------------- *)

let FIELD_ZPOW_CLAUSES = prove
 (`!k (t:A).
        field k /\ t IN ring_carrier k /\ ~(t = ring_0 k)
        ==> (!e. group_zpow (unit_group k) t e IN ring_carrier k) /\
            (!e. ~(group_zpow (unit_group k) t e = ring_0 k)) /\
            (!n. group_zpow (unit_group k) t (&n) = ring_pow k t n) /\
            (!e1 e2. group_zpow (unit_group k) t (e1 + e2) =
                     ring_mul k (group_zpow (unit_group k) t e1)
                                (group_zpow (unit_group k) t e2)) /\
            (!e. group_zpow (unit_group k) t (--e) =
                 ring_inv k (group_zpow (unit_group k) t e)) /\
            (!e n. group_zpow (unit_group k) t (e * &n) =
                   ring_pow k (group_zpow (unit_group k) t e) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ring_unit k (group_zpow (unit_group k) (t:A) e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `t:A`; `e:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP FIELD_UNIT
    (ASSUME `field(k:A ring)`)]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; GROUP_ZPOW_ADD; GROUP_ZPOW_NEG;
               GROUP_ZPOW_MUL] THEN
  REWRITE_TAC[UNIT_GROUP]);;
