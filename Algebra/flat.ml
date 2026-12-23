(* ========================================================================= *)
(* Flat modules over a commutative ring.                                     *)
(*                                                                           *)
(*   flat_module r M   <=> for every ideal j of r the multiplication map     *)
(*                         j (x) M -> M, a (x) x |-> a x, is injective       *)
(*                                                                           *)
(* Modules are the pairs M = (G,e) of Algebra/modules.ml and tensor products *)
(* those of Algebra/tensor.ml; the ideal j stands in the statements as the   *)
(* module module_on (ring_module r) j, and a map u (x) 1 as                  *)
(* tensor_module_map r (N',M) (N,M) u (\x. x). The definition speaks of      *)
(* ideals only, so that it has no type variable besides those of r and M.    *)
(*                                                                           *)
(* Main results: a flat module M preserves monomorphisms, that is, u (x) 1   *)
(* is injective for every monomorphism u: N' -> N of r-modules of any types  *)
(* (FLAT_MODULE_TENSOR_MONOMORPHISM); free modules are flat; flat modules    *)
(* are torsion-free, and over a principal ideal domain the torsion-free      *)
(* modules are flat (FLAT_MODULE_PID); a retract of a flat module is flat,   *)
(* and a finite product or a direct sum of modules is flat if and only if    *)
(* each of them is; the base change of a flat module along a ring            *)
(* homomorphism is flat (FLAT_MODULE_BASE_CHANGE).                           *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;

(* ------------------------------------------------------------------------- *)
(* The definition, by the ideal criterion. The multiplication map of j is    *)
(* the map j (x) M -> r (x) M induced by the inclusion of j, followed by the *)
(* isomorphism r (x) M ~= M; so M is flat if and only if the induced maps    *)
(* are injective (FLAT_MODULE_INCLUSION).                                    *)
(* ------------------------------------------------------------------------- *)

let flat_module = new_definition
 `flat_module (r:A ring) (M:B group#(A->B->B)) <=>
        !j. ring_ideal r j
            ==> module_monomorphism r
                 (tensor_module r (module_on (ring_module r) j,M),M)
                 (tensor_lift r (module_on (ring_module r) j,M) M (SND M))`;;

let FLAT_MODULE_INCLUSION = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !j. ring_ideal r j
                 ==> module_monomorphism r
                      (tensor_module r (module_on (ring_module r) j,M),
                       tensor_module r (ring_module r,M))
                      (tensor_module_map r
                        (module_on (ring_module r) j,M) (ring_module r,M)
                        (\x. x) (\x. x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_module] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (ring_module r) (j:A->bool)`;
    `M:B group#(A->B->B)`; `ring_module r:A group#(A->A->A)`;
    `M:B group#(A->B->B)`; `\x:A. x`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  ABBREV_TAC
   `t = tensor_module_map r
         (module_on (ring_module r) j,M:B group#(A->B->B))
         (ring_module r,M) (\x. x) (\x. x)` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE; TENSOR_LIFT_GEN;
               MODULE_BILINEAR_RING_IDEAL] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (module_on (ring_module r) j,M:B group#(A->B->B))))
        ==> tensor_lift r (module_on (ring_module r) j,M) M (SND M) z =
            tensor_lift r (ring_module r,M) M (SND M) (t z)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_LIFT_GEN; MODULE_RING_MODULE;
                 MODULE_BILINEAR_RING_IDEAL;
                 MODULE_VAR_RULE MODULE_BILINEAR_RING_MODULE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `tensor_module r (ring_module r,M:B group#(A->B->B))` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_LIFT_GEN; MODULE_RING_MODULE;
                 MODULE_VAR_RULE MODULE_BILINEAR_RING_MODULE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    (MODULE_VAR_RULE MODULE_ISOMORPHISM_TENSOR_RING_MODULE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM o
    CONJUNCT1) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Free modules are flat: for a module N the map N (x) r^(k) -> N^(k) with   *)
(* x (x) y |-> (y_i x)_i is an isomorphism                                   *)
(* (MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE of Algebra/tensor.ml),  *)
(* and for an ideal N = j the multiplication map j (x) r^(k) -> r^(k) is     *)
(* this isomorphism followed by the inclusion of j^(k).                      *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). flat_module r (free_module r k)`,
  let lemma = prove
   (`!r (k:K->bool) (M:B group#(A->B->B)) N.
          module_homomorphism r (M,N) (\x. x)
          ==> module_homomorphism r (sum_module k (\i. M),sum_module k (\i. N))
                                  (\x. x)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; IMAGE_ID;
                SUBSET] THEN
    REWRITE_TAC[sum_module; FST; SND; SUM_GROUP_CLAUSES; IN_ELIM_THM;
                IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_module] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_MODULE] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM free_module] o
    SPEC `k:K->bool` o MATCH_MP lemma) THEN
  MP_TAC(ISPECL [`r:A ring`; `module_on (ring_module r) (j:A->bool)`;
                 `k:K->bool`] MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `module_on (ring_module r) (j:A->bool)`;
                 `k:K->bool`]
    MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `free_module (r:A ring) (k:K->bool)`]
    MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r
      (module_on (ring_module r) (j:A->bool),free_module r (k:K->bool))`;
    `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. module_on (ring_module r) (j:A->bool))`;
    `free_module (r:A ring) (k:K->bool)`]
   MODULE_MONOMORPHISM_SQUARE) THEN
  MAP_EVERY EXISTS_TAC
   [`\x:K->A. x`;
    `tensor_lift r
      (module_on (ring_module r) (j:A->bool),free_module r (k:K->bool))
      (sum_module k (\i. module_on (ring_module r) j))
      (\x y. RESTRICTION k
              (\i. SND (module_on (ring_module r) j) (y i) x))`;
    `\x:K->A. x`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_FREE_MODULE];
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN SIMP_TAC[];
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `free_module (r:A ring) (k:K->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ETA_AX; TENSOR_LIFT_GEN; MODULE_FREE_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `sum_module (k:K->bool) (\i. module_on (ring_module r) (j:A->bool))` THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN
    REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_ON; RING_MODULE; FREE_MODULE;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RING_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* A flat module over any ring is torsion-free: for a regular element a the  *)
(* map x |-> a (x) x is an isomorphism from M onto (a) (x) M                 *)
(* (MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL of Algebra/tensor.ml), and the *)
(* multiplication map takes a (x) x to a x; so x |-> a x is injective on M.  *)
(* Over a principal ideal domain the torsion-free modules are flat: every    *)
(* ideal is (a) for some a, the multiplication map of (0) is injective since *)
(* (0) (x) M is trivial, and for a nonzero a it is x |-> a x on M ~=         *)
(* (a) (x) M. Over a field every module is flat.                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_IMP_TORSION_FREE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ flat_module r M
        ==> module_torsion r M = {group_id(FST M)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
      SUBMODULE_MODULE_TORSION) THEN
    ASM_REWRITE_TAC[submodule] THEN MESON_TAC[IN_SUBGROUP_ID]] THEN
  REWRITE_TAC[SUBSET; module_torsion; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ideal_generated r {a:A}` o
    GEN_REWRITE_RULE I [flat_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_MONOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_ALT; o_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_RING_IDEAL; MODULE_BILINEAR_RING_IDEAL;
               RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_INC_GEN; IN_SING;
               SUBMODULE_RING_MODULE;
               ISPECL [`r:A ring`; `ring_module (r:A ring)`]
                 CARRIER_MODULE_ON_SUBMODULE]);;

let FLAT_MODULE_PID = prove
 (`!r (M:B group#(A->B->B)).
        PID r /\ module r M
        ==> (flat_module r M <=> module_torsion r M = {group_id(FST M)})`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[FLAT_MODULE_IMP_TORSION_FREE]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[flat_module] THEN X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ ideal_generated r {a} = j`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; principal_ideal]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`;
                 `ideal_generated r {a:A}`] CARRIER_MODULE_ON_SUBMODULE) THEN
  ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_ALT; TENSOR_LIFT_GEN; MODULE_RING_IDEAL;
               MODULE_BILINEAR_RING_IDEAL] THEN
  ASM_CASES_TAC `a:A = ring_0 r` THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `module_on (ring_module r) (ideal_generated r {a:A})`;
      `M:B group#(A->B->B)`] TENSOR_MODULE_TRIVIAL_LEFT) THEN
    ASM_REWRITE_TAC[trivial_group; MODULE_ON; SUBGROUP_GENERATED;
                    RING_MODULE; IDEAL_GENERATED_0] THEN
    SIMP_TAC[IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `M:B group#(A->B->B)`]
                MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_RING_IDEAL; MODULE_BILINEAR_RING_IDEAL;
               IDEAL_GENERATED_INC_GEN; IN_SING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x IN module_torsion r (M:B group#(A->B->B))` MP_TAC THENL
   [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_REGULAR];
    ASM_SIMP_TAC[IN_SING; PURE_TENSOR_ZERO_GEN; MODULE_RING_IDEAL;
                 IDEAL_GENERATED_INC_GEN]]);;

let FLAT_MODULE_FIELD = prove
 (`!r (M:B group#(A->B->B)). field r /\ module r M ==> flat_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FLAT_MODULE_PID; FIELD_IMP_PID; FST] THEN
  ASM_MESON_TAC[MODULE_BASIS_EXISTS; MODULE_BASIS_TORSION_FREE]);;

(* ------------------------------------------------------------------------- *)
(* A flat module M preserves monomorphisms: if u: N -> F is injective, then  *)
(* so is u (x) 1: N (x) M -> F (x) M. The proof takes this section and the   *)
(* next two. Here F is a free module and the values of u are supported in a  *)
(* fixed finite set t of coordinates. Induction on t: split off one          *)
(* coordinate i, whose image is an ideal j, and chase                        *)
(* N0 (x) M -> N (x) M -> j (x) M with N0 = {x | u x i = 0}.                 *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) t.
        flat_module r M /\ module r M /\ FINITE t
        ==> !(N:C group#(A->C->C)) u.
                module r N /\ module_monomorphism r (N,free_module r k) u /\
                (!x i. x IN group_carrier(FST N) /\ i IN k /\ ~(i IN t)
                       ==> u x i = ring_0 r)
                ==> module_monomorphism r
                     (tensor_module r (N,M),
                      tensor_module r (free_module r k,M))
                     (tensor_module_map r (N,M) (free_module r k,M)
                                        u (\x. x))`,
  let lemma = prove
   (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
       (P:E group#(A->E->E)) (Q:F group#(A->F->F)) f g h a b c.
          module_exactness r (M1,M2,M3) (f,g) /\
          module_homomorphism r (M2,P) b /\ module_homomorphism r (P,Q) h /\
          module_monomorphism r (M1,P) a /\ module_monomorphism r (M3,Q) c /\
          (!x. x IN group_carrier(FST M1) ==> b(f x) = a x) /\
          (!y. y IN group_carrier(FST M2) ==> c(g y) = h(b y))
          ==> module_monomorphism r (M2,P) b`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
      `G3:D group`; `e3:A->D->D`; `GP:E group`; `eP:A->E->E`;
      `GQ:F group`; `eQ:A->F->F`;
      `f:B->C`; `g:C->D`; `h:E->F`; `a:B->E`; `b:C->E`; `c:D->F`] THEN
    REWRITE_TAC[module_monomorphism; module_exactness;
                GROUP_MONOMORPHISM_ALT] THEN
    STRIP_TAC THEN
    ASSUM_LIST(fun ths ->
      MAP_EVERY
       (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
       (filter (can (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
               ths)) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                group_image; group_kernel]) THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x. x IN group_carrier G1 /\ (f:B->C) x = y`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (t:K->bool)` THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                [MODULE_MONOMORPHISM_INJECTIVE]) THEN
    SUBGOAL_THEN
     `group_carrier(FST(N:C group#(A->C->C))) = {group_id(FST N)}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
      X_GEN_TAC `x:C` THEN EQ_TAC THENL
       [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN MESON_TAC[GROUP_ID]] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FREE_MODULE] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CONJUNCT1 FREE_MODULE;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_FREE_MODULE;
                 MODULE_HOMOMORPHISM_ID; IN_SING;
                 REWRITE_RULE[trivial_group] TENSOR_MODULE_TRIVIAL_LEFT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(i:K) IN k` THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_INSERT]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `module_homomorphism r (free_module r (k:K->bool),ring_module r)
                          (\y:K->A. y i) /\
    module_homomorphism r (N:C group#(A->C->C),ring_module r)
                          (\x. (u:C->K->A) x i)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module(r:A ring)`;
                     `i:K`] MODULE_HOMOMORPHISM_SUM_PROJECTION) THEN
      ASM_REWRITE_TAC[GSYM free_module];
      DISCH_TAC THEN
      SUBGOAL_THEN `(\x:C. (u:C->K->A) x i) = (\y:K->A. y i) o u`
      SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE] THEN
      EXISTS_TAC `free_module (r:A ring) (k:K->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `j = group_image (FST(N:C group#(A->C->C)),FST(ring_module r))
                    (\x. (u:C->K->A) x i)` THEN
  POP_ASSUM(LABEL_TAC "jdef") THEN
  ABBREV_TAC
   `n0 = group_kernel (FST(N:C group#(A->C->C)),FST(ring_module r))
                      (\x. (u:C->K->A) x i)` THEN
  POP_ASSUM(LABEL_TAC "ndef") THEN
  SUBGOAL_THEN
   `ring_ideal r (j:A->bool) /\ submodule r (N:C group#(A->C->C)) n0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "jdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "ndef" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM SUBMODULE_RING_MODULE; SUBMODULE_GROUP_IMAGE_GEN;
                 SUBMODULE_GROUP_KERNEL_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (module_on (ring_module r) (j:A->bool)) /\
    module r (module_on (N:C group#(A->C->C)) n0) /\
    group_carrier(FST(module_on (ring_module r) j)) = j /\
    group_carrier(FST(module_on N n0)) = n0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_RING_IDEAL; MODULE_MODULE_ON; SUBMODULE_RING_MODULE;
                 ISPEC `r:A ring` CARRIER_MODULE_ON_SUBMODULE;
                 ISPECL [`r:A ring`; `ring_module (r:A ring)`]
                   CARRIER_MODULE_ON_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r
     (N:C group#(A->C->C),module_on (ring_module r) (j:A->bool))
     (\x. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
    USE_THEN "jdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[group_image] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism r
     (module_on (N:C group#(A->C->C)) n0,free_module r (k:K->bool))
     (u:C->K->A)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_monomorphism r (N:C group#(A->C->C),free_module r (k:K->bool))
                            (u:C->K->A)` THEN
    ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE;
                 MODULE_HOMOMORPHISM_FROM_SUBMODULE] THEN
    MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `FST(ring_module (r:A ring))`;
                   `\x. (u:C->K->A) x i`] GROUP_KERNEL_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`module_on (N:C group#(A->C->C)) n0`; `u:C->K->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ndef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; RING_MODULE] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `l:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `l:K = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (N:C group#(A->C->C)) n0`; `N:C group#(A->C->C)`;
    `module_on (ring_module r) (j:A->bool)`; `M:B group#(A->B->B)`;
    `\x:C. x`; `\x. (u:C->K->A) x i`] TENSOR_MODULE_RIGHT_EXACT) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] FLAT_MODULE_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[module_exactness; MODULE_EPIMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_MONOMORPHISM_INCLUSION; group_image; IMAGE_ID;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    USE_THEN "ndef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_kernel; MODULE_ON; SUBGROUP_GENERATED];
    STRIP_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (module_on (N:C group#(A->C->C)) n0,M:B group#(A->B->B))`;
    `tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B))`;
    `tensor_module r
      (module_on (ring_module r) (j:A->bool),M:B group#(A->B->B))`;
    `tensor_module r (free_module r (k:K->bool),M:B group#(A->B->B))`;
    `tensor_module r (ring_module r,M:B group#(A->B->B))`] lemma) THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_module_map r (module_on (N:C group#(A->C->C)) n0,
                          M:B group#(A->B->B)) (N,M) (\x. x) (\z. z)`;
    `tensor_module_map r (N:C group#(A->C->C),M:B group#(A->B->B))
                         (module_on (ring_module r) j,M)
                         (\x. (u:C->K->A) x i) (\z. z)`;
    `tensor_module_map r (free_module r (k:K->bool),M:B group#(A->B->B))
                         (ring_module r,M) (\y. y i) (\x. x)`;
    `tensor_module_map r (module_on (N:C group#(A->C->C)) n0,
                          M:B group#(A->B->B))
                         (free_module r (k:K->bool),M) u (\x. x)`;
    `tensor_module_map r (module_on (ring_module r) (j:A->bool),
                          M:B group#(A->B->B))
                         (ring_module r,M) (\x. x) (\x. x)`] THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_FREE_MODULE; MODULE_RING_MODULE;
               MODULE_HOMOMORPHISM_ID; GSYM TENSOR_MODULE_MAP_COMPOSE;
               MODULE_MONOMORPHISM_INCLUSION; MODULE_RING_IDEAL;
               MODULE_MONOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_EPIMORPHISM_IMP_HOMOMORPHISM; o_DEF; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Next, F is any free module. Each element of N (x) M comes from some       *)
(* N_t (x) M, where N_t is the submodule of the x whose images under u are   *)
(* supported in the finite set t; the images of the N_t (x) M in N (x) M     *)
(* form a directed family of submodules that contains the pure tensors.      *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FREE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:C group#(A->C->C)) u.
        flat_module r M /\ module r M /\ module r N /\
        module_monomorphism r (N,free_module r k) u
        ==> module_monomorphism r
             (tensor_module r (N,M),tensor_module r (free_module r k,M))
             (tensor_module_map r (N,M) (free_module r k,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `n = \t:K->bool.
          {x | x IN group_carrier(FST(N:C group#(A->C->C))) /\
               (u:C->K->A) x IN
               {y | y IN group_carrier(FST(free_module r k)) /\
                    !i. i IN k /\ ~(i IN t) ==> y i = ring_0 r}}` THEN
  POP_ASSUM(LABEL_TAC "ndef") THEN
  SUBGOAL_THEN
   `(!t. submodule r (N:C group#(A->C->C)) ((n:(K->bool)->C->bool) t)) /\
    (!t t'. t SUBSET t' ==> n t SUBSET n t') /\
    (!x. x IN group_carrier(FST N) ==> ?t. FINITE t /\ x IN n t)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "supp"))) THENL
   [USE_THEN "ndef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      EXISTS_TAC `free_module (r:A ring) (k:K->bool)` THEN
      ASM_REWRITE_TAC[SUBMODULE_FREE_MODULE_SUPPORT];
      SET_TAC[];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      EXISTS_TAC `{i | i IN k /\ ~((u:C->K->A) x i = ring_0 r)}` THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:C` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module r (module_on (N:C group#(A->C->C))
                            ((n:(K->bool)->C->bool) t)) /\
        group_carrier(FST(module_on N (n t))) = n t /\
        module_homomorphism r (module_on N (n t),N) (\x. x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_HOMOMORPHISM_FROM_SUBMODULE;
                 MODULE_HOMOMORPHISM_ID;
                 ISPEC `r:A ring` CARRIER_MODULE_ON_SUBMODULE];
    ALL_TAC] THEN
  ABBREV_TAC
   `im = \t. group_image
              (FST(tensor_module r
                    (module_on (N:C group#(A->C->C))
                               ((n:(K->bool)->C->bool) t),
                     M:B group#(A->B->B))),
               FST(tensor_module r (N,M)))
              (tensor_module_map r (module_on N (n t),M) (N,M)
                                   (\x. x) (\y. y))` THEN
  POP_ASSUM(LABEL_TAC "imdef") THEN
  SUBGOAL_THEN
   `(!t. submodule r
          (tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))
          ((im:(K->bool)->((C#B->A)->bool)->bool) t)) /\
    (!t x y. x IN n t /\ y IN group_carrier(FST M)
             ==> pure_tensor r (N,M) x y IN im t)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "imdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN THEN
      ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                   MODULE_TENSOR_MODULE];
      REPEAT STRIP_TAC THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC
       `pure_tensor r (module_on (N:C group#(A->C->C))
                                 ((n:(K->bool)->C->bool) t),
                       M:B group#(A->B->B)) x y` THEN
      ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN; TENSOR_MODULE_MAP_GEN;
                   MODULE_HOMOMORPHISM_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t t'. t SUBSET t'
           ==> (im:(K->bool)->((C#B->A)->bool)->bool) t SUBSET im t'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
    USE_THEN "imdef" (fun th -> GEN_REWRITE_TAC
      (BINDER_CONV o LAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
    REWRITE_TAC[group_image; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO THEN
    EXISTS_TAC `tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B))` THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID; ETA_AX] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r
      (N:C group#(A->C->C),M:B group#(A->B->B)))) SUBSET
    UNIONS {(im:(K->bool)->((C#B->A)->bool)->bool) t | FINITE t}`
  MP_TAC THENL
   [MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS_DIRECTED THEN
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
                      EXISTS_IN_GSPEC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        MESON_TAC[FINITE_EMPTY];
        ALL_TAC] THEN
      X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `t':K->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `t UNION t':K->bool` THEN
      ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION];
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`x:C`; `y:B`] THEN STRIP_TAC THEN
      REMOVE_THEN "supp" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN DISCH_TAC] THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_ALT; TENSOR_MODULE_MAP_GEN;
               MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  X_GEN_TAC `z:(C#B->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:(C#B->A)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:K->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  USE_THEN "imdef" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(C#B->A)->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `w = group_id(FST(tensor_module r
          (module_on (N:C group#(A->C->C)) ((n:(K->bool)->C->bool) t),
           M:B group#(A->B->B))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`; `t:K->bool`]
                  FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o ISPECL
     [`module_on (N:C group#(A->C->C)) ((n:(K->bool)->C->bool) t)`;
      `u:C->K->A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE;
                   MODULE_HOMOMORPHISM_FROM_SUBMODULE] THEN
      USE_THEN "ndef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
      MESON_TAC[];
      REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "ker" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM TENSOR_MODULE_MAP_COMPOSE; MODULE_FREE_MODULE;
                   MODULE_HOMOMORPHISM_ID; o_DEF; ETA_AX]];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Last, u: N' -> N is a monomorphism of modules of any types. First the     *)
(* inclusion of a submodule, by the four lemma applied to a free             *)
(* presentation F -> N restricted to F' -> N'; then any monomorphism, by     *)
(* factoring through its image. So flatness is equivalent to the             *)
(* preservation of monomorphisms between modules of the type of r            *)
(* (FLAT_MODULE_EQ_TENSOR_MONOMORPHISM). The tensor product u (x) v of two   *)
(* monomorphisms u: M -> M' and v: N -> N' is a monomorphism when N and M'   *)
(* are flat, or M and N' (MODULE_MONOMORPHISM_TENSOR_MODULE_MAP).            *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:D group#(A->D->D)) n.
        flat_module r M /\ module r M /\ module r N /\ submodule r N n
        ==> module_monomorphism r
             (tensor_module r (module_on N n,M),tensor_module r (N,M))
             (tensor_module_map r (module_on N n,M) (N,M) (\x. x) (\z. z))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `FM = free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))` THEN
  ABBREV_TAC
   `ph = \c:D->A. group_sum (FST(N:D group#(A->D->D))) (group_carrier(FST N))
                            (\y. SND N (c y) y)` THEN
  SUBGOAL_THEN
   `module r (FM:(D->A)group#(A->(D->A)->(D->A))) /\
    module_epimorphism r (FM,N:D group#(A->D->D)) (ph:(D->A)->D)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "epi")) THENL
   [MAP_EVERY EXPAND_TAC ["FM"; "ph"] THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_EPIMORPHISM_FREE_MODULE_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_id(FST(N:D group#(A->D->D))) IN n /\ n SUBSET group_carrier(FST N) /\
    submodule r N {group_id(FST N)}`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`]
      (MODULE_VAR_RULE SUBMODULE_TRIVIAL)) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[submodule; IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = {c | c IN group_carrier(FST(FM:(D->A)group#(A->(D->A)->(D->A)))) /\
             (ph:(D->A)->D) c IN {group_id(FST(N:D group#(A->D->D)))}}` THEN
  POP_ASSUM(LABEL_TAC "kdef") THEN
  ABBREV_TAC
   `f = {c | c IN group_carrier(FST(FM:(D->A)group#(A->(D->A)->(D->A)))) /\
             (ph:(D->A)->D) c IN n}` THEN
  POP_ASSUM(LABEL_TAC "fdef") THEN
  SUBGOAL_THEN
   `submodule r (FM:(D->A)group#(A->(D->A)->(D->A))) k /\
    submodule r FM f /\ k SUBSET f`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "kdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "fdef" (SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      EXISTS_TAC `N:D group#(A->D->D)` THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      EXISTS_TAC `N:D group#(A->D->D)` THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k) /\
    module r (module_on FM f) /\
    module r (module_on (N:D group#(A->D->D)) n) /\
    module r (module_on N {group_id(FST N)}) /\
    group_carrier(FST(module_on FM k)) = k /\
    group_carrier(FST(module_on FM f)) = f /\
    group_carrier(FST(module_on N n)) = n /\
    group_id(FST(module_on N n)) = group_id(FST N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MODULE_ON;
                 ISPEC `r:A ring` CARRIER_MODULE_ON_SUBMODULE] THEN
    REWRITE_TAC[MODULE_ON; SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,module_on FM f)
     (\x:D->A. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_SIMP_TAC[MODULE_MONOMORPHISM_INCLUSION; IMAGE_ID;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f,
      module_on (N:D group#(A->D->D)) n) (ph:(D->A)->D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FROM_SUBMODULE] THEN
    USE_THEN "fdef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ph:(D->A)->D) f = n` ASSUME_TAC THENL
   [USE_THEN "epi" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_SURJECTIVE]) THEN
    USE_THEN "fdef" (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `n SUBSET group_carrier(FST(N:D group#(A->D->D)))` THEN
    REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r
     (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f,
      module_on (N:D group#(A->D->D)) n) (ph:(D->A)->D)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_exactness r
     (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,module_on FM f,
      module_on (N:D group#(A->D->D)) n) ((\x:D->A. x),(ph:(D->A)->D)) /\
    module_exactness r (module_on FM k,FM,N) ((\x:D->A. x),ph)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[module_exactness; group_image; group_kernel; IMAGE_ID;
                 MODULE_EPIMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_MONOMORPHISM_INCLUSION;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    USE_THEN "kdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "fdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_SING] THEN
    UNDISCH_TAC `group_id(FST(N:D group#(A->D->D))) IN n` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k`;
                 `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f`;
                 `module_on (N:D group#(A->D->D)) n`; `M:B group#(A->B->B)`;
                 `\x:D->A. x`; `ph:(D->A)->D`] TENSOR_MODULE_RIGHT_EXACT) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k`;
                 `FM:(D->A)group#(A->(D->A)->(D->A))`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`; `\x:D->A. x`; `ph:(D->A)->D`]
    TENSOR_MODULE_RIGHT_EXACT) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `group_carrier(FST(N:D group#(A->D->D)))`;
                 `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f`;
                 `\x:D->A. x`] FLAT_MODULE_TENSOR_MONOMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INCLUSION] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,
                      M:B group#(A->B->B))`;
    `tensor_module r (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f,
                      M:B group#(A->B->B))`;
    `tensor_module r (module_on (N:D group#(A->D->D)) n,M:B group#(A->B->B))`;
    `module_on (N:D group#(A->D->D)) {group_id(FST N)}`;
    `tensor_module r (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,
                      M:B group#(A->B->B))`;
    `tensor_module r (FM:(D->A)group#(A->(D->A)->(D->A)),M:B group#(A->B->B))`;
    `tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))`;
    `module_on (N:D group#(A->D->D)) {group_id(FST N)}`;
    `tensor_module_map r
      (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,M:B group#(A->B->B))
      (module_on FM f,M) (\x. x) (\z. z)`;
    `tensor_module_map r
      (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f,M:B group#(A->B->B))
      (module_on (N:D group#(A->D->D)) n,M) (ph:(D->A)->D) (\z. z)`;
    `\w:(D#B->A)->bool.
       group_id(FST(module_on (N:D group#(A->D->D)) {group_id(FST N)}))`;
    `tensor_module_map r
      (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k,M:B group#(A->B->B))
      (FM,M) (\x. x) (\z. z)`;
    `tensor_module_map r
      (FM:(D->A)group#(A->(D->A)->(D->A)),M:B group#(A->B->B))
      (N:D group#(A->D->D),M) (ph:(D->A)->D) (\z. z)`;
    `\w:(D#B->A)->bool.
       group_id(FST(module_on (N:D group#(A->D->D)) {group_id(FST N)}))`;
    `\x:((D->A)#B->A)->bool. x`;
    `tensor_module_map r
      (module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f,M:B group#(A->B->B))
      (FM,M) (\x. x) (\x. x)`;
    `tensor_module_map r
      (module_on (N:D group#(A->D->D)) n,M:B group#(A->B->B))
      (N,M) (\x. x) (\z. z)`;
    `\x:D. x`]
   MODULE_FOUR_LEMMA_MONO) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_ID; MODULE_MONOMORPHISM_ID] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) k`;
    `M:B group#(A->B->B)`; `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f`;
    `M:B group#(A->B->B)`; `FM:(D->A)group#(A->(D->A)->(D->A))`;
    `M:B group#(A->B->B)`;
    `\x:D->A. x`; `\z:B. z`; `\x:D->A. x`; `\x:B. x`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f`;
    `M:B group#(A->B->B)`; `FM:(D->A)group#(A->(D->A)->(D->A))`;
    `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
    `\x:D->A. x`; `\x:B. x`; `ph:(D->A)->D`; `\z:B. z`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (FM:(D->A)group#(A->(D->A)->(D->A))) f`;
    `M:B group#(A->B->B)`; `module_on (N:D group#(A->D->D)) n`;
    `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
    `ph:(D->A)->D`; `\z:B. z`; `\x:D. x`; `\z:B. z`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_MONOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_MONOMORPHISM_INCLUSION;
               MODULE_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o GSYM)) THEN
  ASM_SIMP_TAC[MODULE_EXACTNESS_EPIMORPHISM_ZERO; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID; MODULE_MONOMORPHISM_INCLUSION;
               MODULE_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let FLAT_MODULE_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (N',M),tensor_module r (N,M))
             (tensor_module_map r (N',M) (N,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = group_image (FST(N':C group#(A->C->C)),
                               FST(N:D group#(A->D->D))) (u:C->D)` THEN
  SUBGOAL_THEN
   `submodule r (N:D group#(A->D->D)) n /\
    module_isomorphism r (N':C group#(A->C->C),module_on N n) (u:C->D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_ONTO_IMAGE; SUBMODULE_GROUP_IMAGE_GEN;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `module_on (N:D group#(A->D->D)) n`; `M:B group#(A->B->B)`;
                 `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
                 `u:C->D`; `\x:B. x`; `\x:D. x`; `\z:B. z`]
    TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_HOMOMORPHISM_ID;
               MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_MONOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_MONOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_MONOMORPHISM_EQ THEN
  EXISTS_TAC
   `tensor_module_map r (module_on N n,M) (N,M) (\x:D. x) (\z:B. z) o
    tensor_module_map r (N':C group#(A->C->C),M:B group#(A->B->B))
                        (module_on N n,M) (u:C->D) (\x:B. x)` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_MONOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_HOMOMORPHISM_ID; o_THM] THEN
  MATCH_MP_TAC MODULE_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tensor_module r (module_on (N:D group#(A->D->D)) n,
                               M:B group#(A->B->B))` THEN
  ASM_SIMP_TAC[FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE;
               MODULE_ISOMORPHISM_IMP_MONOMORPHISM;
               MODULE_ISOMORPHISM_TENSOR_MODULE_MAP; MODULE_ISOMORPHISM_ID]);;

(* The same with the flat module as the left factor: 1 (x) u is injective.   *)
let FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (M,N'),tensor_module r (M,N))
             (tensor_module_map r (M,N') (M,N) (\x. x) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`; `u:C->D`]
                MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN ASM_REWRITE_TAC[]);;

let FLAT_MODULE_EQ_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !(N':A group#(A->A->A)) (N:A group#(A->A->A)) u.
                module r N' /\ module r N /\ module_monomorphism r (N',N) u
                ==> module_monomorphism r
                     (tensor_module r (N',M),tensor_module r (N,M))
                     (tensor_module_map r (N',M) (N,M) u (\x. x)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_INCLUSION] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_MONOMORPHISM_INCLUSION;
                 SUBMODULE_RING_MODULE; MODULE_RING_MODULE]]);;

let MODULE_MONOMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        (flat_module r N /\ flat_module r M' \/
         flat_module r M /\ flat_module r N') /\
        module_monomorphism r (M,M') u /\ module_monomorphism r (N,N') v
        ==> module_monomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f. module_monomorphism r
         (tensor_module r (M,N),tensor_module r (M',N')) f /\
        (!z. z IN group_carrier(FST(tensor_module r (M,N)))
             ==> tensor_module_map r (M,N) (M',N') u v z = f z)
        ==> module_monomorphism r
             (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)),
              tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E)))
             (tensor_module_map r (M,N) (M',N') (u:B->D) (v:C->E))`
  MATCH_MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MESON_TAC[];
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)] THENL
   [EXISTS_TAC
     `tensor_module_map r (M',N) (M',N') (\x:D. x) (v:C->E) o
      tensor_module_map r (M:B group#(A->B->B),N:C group#(A->C->C))
                          (M',N) (u:B->D) (\x:C. x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_module r (M':D group#(A->D->D),N:C group#(A->C->C))`;
      MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                     `M':D group#(A->D->D)`; `N:C group#(A->C->C)`;
                     `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                     `u:B->D`; `\x:C. x`; `\x:D. x`; `v:C->E`]
        TENSOR_MODULE_MAP_COMPOSE)];
    EXISTS_TAC
     `tensor_module_map r (M,N') (M',N') (u:B->D) (\x:E. x) o
      tensor_module_map r (M:B group#(A->B->B),N:C group#(A->C->C))
                          (M,N') (\x:B. x) (v:C->E)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N':E group#(A->E->E))`;
      MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                     `M:B group#(A->B->B)`; `N':E group#(A->E->E)`;
                     `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                     `\x:B. x`; `v:C->E`; `u:B->D`; `\x:E. x`]
        TENSOR_MODULE_MAP_COMPOSE)]] THEN
  ASM_SIMP_TAC[FLAT_MODULE_TENSOR_MONOMORPHISM;
               FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT;
               MODULE_MONOMORPHISM_IMP_HOMOMORPHISM; MODULE_HOMOMORPHISM_ID;
               o_THM] THEN
  REWRITE_TAC[o_DEF; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Trivial modules, retracts, finite products and direct sums. A trivial     *)
(* module is flat, and so is a retract of a flat module, in particular a     *)
(* direct summand (FLAT_MODULE_RETRACT). So flatness is invariant under      *)
(* isomorphism (ISOMORPHIC_MODULE_FLATNESS), and the ring is flat over       *)
(* itself, as a free module on one generator. A binary product is flat if    *)
(* and only if both factors are (FLAT_MODULE_PROD_MODULE): under the         *)
(* isomorphism (M1 x M2) (x) N ~= (M1 (x) N) x (M2 (x) N) of                 *)
(* Algebra/tensor.ml (MODULE_ISOMORPHISM_TENSOR_PROD_MODULE) tensoring with  *)
(* an injection acts componentwise, and each factor is a retract of the      *)
(* product. Since                                                            *)
(* product_module (a INSERT k) M ~= M a x product_module k M                 *)
(* (ISOMORPHIC_PRODUCT_MODULE_INSERT of Algebra/modules.ml), a product of    *)
(* finitely many modules is flat if and only if all of them are              *)
(* (FLAT_MODULE_PRODUCT_MODULE). The same holds for a direct sum over any    *)
(* index set (FLAT_MODULE_SUM_MODULE): for a monomorphism u: N' -> N, every  *)
(* element of N' (x) sum_module k M is fixed by the map induced by the       *)
(* truncation of the sum to some finite t SUBSET k (the elements fixed by    *)
(* these maps form a directed family of submodules that contains the pure    *)
(* tensors), the truncation factors through N' (x) product_module t M, and   *)
(* tensoring with u commutes with these maps; each summand is a retract of   *)
(* the sum.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_IMP_FLAT_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ trivial_group(FST M) ==> flat_module r M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_module] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE; TENSOR_LIFT_GEN;
               MODULE_RING_IDEAL; MODULE_BILINEAR_RING_IDEAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `module_on (ring_module r) (j:A->bool)`;
                 `M:B group#(A->B->B)`] TENSOR_MODULE_TRIVIAL_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[trivial_group; IN_SING]);;

let FLAT_MODULE_RETRACT = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) i p.
        flat_module r P /\ module r P /\
        module_homomorphism r (M,P) i /\ module_homomorphism r (P,M) p /\
        (!x. x IN group_carrier(FST M) ==> p(i x) = x)
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `P:C group#(A->C->C)`; `M:B group#(A->B->B)`; `p:C->B`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (N':A group#(A->A->A),M:B group#(A->B->B))`;
    `tensor_module r (N:A group#(A->A->A),M:B group#(A->B->B))`;
    `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))`;
    `tensor_module r (N:A group#(A->A->A),P:C group#(A->C->C))`]
   MODULE_MONOMORPHISM_SQUARE) THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_module_map r (N':A group#(A->A->A),P:C group#(A->C->C)) (N,P)
                         (u:A->A) (\x. x)`;
    `tensor_module_map r (N':A group#(A->A->A),M:B group#(A->B->B)) (N',P)
                         (\x. x) (i:B->C)`;
    `tensor_module_map r (N:A group#(A->A->A),M:B group#(A->B->B)) (N,P)
                         (\x. x) (i:B->C)`] THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
               FLAT_MODULE_TENSOR_MONOMORPHISM; module_monomorphism] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_LEFT_INVERTIBLE THEN
    EXISTS_TAC
     `tensor_module_map r (N':A group#(A->A->A),P:C group#(A->C->C))
                          (N',M:B group#(A->B->B)) (\x. x) (p:C->B)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID];
      MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),M:B group#(A->B->B))` THEN
      ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID]];
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC `tensor_module r (N:A group#(A->A->A),P:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
     [EXISTS_TAC `tensor_module r (N:A group#(A->A->A),M:B group#(A->B->B))`;
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))`] THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID]]);;

let ISOMORPHIC_MODULE_FLATNESS = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,M')
        ==> (flat_module r M <=> flat_module r M')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M':C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC
   `isomorphic_module r (M:B group#(A->B->B),M':C group#(A->C->C))` THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:B->C`; `g:C->B`] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `M':C group#(A->C->C)`;
                         `M:B group#(A->B->B)`; `g:C->B`; `f:B->C`]
                        FLAT_MODULE_RETRACT);
    MATCH_MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                         `M':C group#(A->C->C)`; `f:B->C`; `g:C->B`]
                        FLAT_MODULE_RETRACT)] THEN
  ASM_REWRITE_TAC[]);;

let FLAT_MODULE_RING_MODULE = prove
 (`!r:A ring. flat_module r (ring_module r)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {one}`;
                 `ring_module(r:A ring)`] ISOMORPHIC_MODULE_FLATNESS) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `one`; `\i:1. ring_module(r:A ring)`]
                ISOMORPHIC_SUM_MODULE_SING) THEN
  REWRITE_TAC[]);;

let FLAT_MODULE_PROD_MODULE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)).
        module r M1 /\ module r M2
        ==> (flat_module r (prod_module M1 M2) <=>
             flat_module r M1 /\ flat_module r M2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`]
     (MODULE_VAR_RULE MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`r:A ring`; `M1:B group#(A->B->B)`;
        `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
        `\x:B. x,group_id(FST(M2:C group#(A->C->C)))`; `FST:B#C->B`]
       FLAT_MODULE_RETRACT);
      MATCH_MP_TAC(ISPECL
       [`r:A ring`; `M2:C group#(A->C->C)`;
        `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
        `\y:C. group_id(FST(M1:B group#(A->B->B))),y`; `SND:B#C->C`]
       FLAT_MODULE_RETRACT)] THEN
    ASM_REWRITE_TAC[MODULE_PROD_MODULE;
                    MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM; MODULE_PROD_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP;
               MODULE_PROD_MODULE] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r
      (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
       N':A group#(A->A->A))`;
    `tensor_module r
      (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
       N:A group#(A->A->A))`;
    `prod_module
      (tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A)))
      (tensor_module r (M2:C group#(A->C->C),N'))`;
    `prod_module
      (tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A)))
      (tensor_module r (M2:C group#(A->C->C),N))`]
   MODULE_MONOMORPHISM_SQUARE) THEN
  MAP_EVERY EXISTS_TAC
   [`\(x,y). tensor_module_map r (M1:B group#(A->B->B),N') (M1,N)
                               (\x. x) (u:A->A) x,
             tensor_module_map r (M2:C group#(A->C->C),N') (M2,N)
                               (\x. x) u y`;
    `tensor_lift r
      (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
       N':A group#(A->A->A))
      (prod_module (tensor_module r (M1,N')) (tensor_module r (M2,N')))
      (\w z. pure_tensor r (M1,N') (FST w) z,
             pure_tensor r (M2,N') (SND w) z)`;
    `tensor_lift r
      (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
       N:A group#(A->A->A))
      (prod_module (tensor_module r (M1,N)) (tensor_module r (M2,N)))
      (\w z. pure_tensor r (M1,N) (FST w) z,
             pure_tensor r (M2,N) (SND w) z)`] THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_PROD_MODULE;
               MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_IMP_MONOMORPHISM;
               MODULE_ISOMORPHISM_TENSOR_PROD_MODULE] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_MONOMORPHISM_PROD_MODULE_PAIRED THEN
    ASM_SIMP_TAC[ETA_AX; FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT];
    DISCH_THEN(ASSUME_TAC o
      MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM)] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `prod_module
     (tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A)))
     (tensor_module r (M2:C group#(A->C->C),N))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r
       (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
        N:A group#(A->A->A))` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_PROD_MODULE;
                 MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_ISOMORPHISM_TENSOR_PROD_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `prod_module
       (tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A)))
       (tensor_module r (M2:C group#(A->C->C),N'))` THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_ISOMORPHISM_TENSOR_PROD_MODULE];
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MODULE; IN_CROSS] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_PROD_MODULE;
                 MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_TENSOR_PROD_MODULE;
                 PROD_MODULE; IN_CROSS]]);;

let FLAT_MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\ (!i. i IN k ==> module r (M i))
        ==> (flat_module r (product_module k M) <=>
             !i. i IN k ==> flat_module r (M i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN GEN_TAC THEN
    MATCH_MP_TAC TRIVIAL_IMP_FLAT_MODULE THEN
    SIMP_TAC[MODULE_PRODUCT_MODULE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[trivial_group; product_module; PRODUCT_GROUP;
                CARTESIAN_PRODUCT_EMPTY; FST] THEN
    REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`; FUN_EQ_THM; RESTRICTION;
                NOT_IN_EMPTY];
    MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `M:K->B group#(A->B->B)` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `product_module (a INSERT k) (M:K->B group#(A->B->B))`;
      `prod_module ((M:K->B group#(A->B->B)) a) (product_module k M)`]
     ISOMORPHIC_MODULE_FLATNESS) THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; FORALL_IN_INSERT;
                 ISOMORPHIC_PRODUCT_MODULE_INSERT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FLAT_MODULE_PROD_MODULE; MODULE_PRODUCT_MODULE]]);;

let FLAT_MODULE_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i))
        ==> (flat_module r (sum_module k M) <=>
             !i. i IN k ==> flat_module r (M i))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(M:K->B group#(A->B->B)) i`;
      `sum_module k (M:K->B group#(A->B->B))`;
      `\x:B. RESTRICTION k
              (\j. if j = i then x
                   else group_id(FST((M:K->B group#(A->B->B)) j)))`;
      `\x:K->B. x i`] FLAT_MODULE_RETRACT) THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_HOMOMORPHISM_SUM_INJECTION;
                 MODULE_HOMOMORPHISM_SUM_PROJECTION; RESTRICTION];
    DISCH_TAC] THEN
  SUBGOAL_THEN `module r (sum_module k (M:K->B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SUM_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `e = \t (y:K->B).
          RESTRICTION k
           (\i. if i IN t then y i
                else group_id(FST((M:K->B group#(A->B->B)) i)))` THEN
  SUBGOAL_THEN
   `(!t x. (e:(K->bool)->(K->B)->(K->B)) t (RESTRICTION t x) = e t x) /\
    (!t t' x. t SUBSET t' ==> e t' (e t x) = e t x) /\
    (!t x. x IN group_carrier(FST(sum_module k (M:K->B group#(A->B->B)))) /\
           {i | i IN k /\ ~(x i = group_id(FST(M i)))} SUBSET t
           ==> e t x = x) /\
    (!x. x IN group_carrier(FST(sum_module k (M:K->B group#(A->B->B))))
         ==> FINITE {i | i IN k /\ ~(x i = group_id(FST(M i)))})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION] THEN
      SET_TAC[];
      MAP_EVERY X_GEN_TAC [`t:K->bool`; `x:K->B`] THEN
      REWRITE_TAC[SUM_MODULE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; SUBSET] THEN
      STRIP_TAC THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUM_MODULE; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k
        ==> module_homomorphism r
             (sum_module k (M:K->B group#(A->B->B)),product_module t M)
             (RESTRICTION t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `sum_module k (M:K->B group#(A->B->B))`;
      `M:K->B group#(A->B->B)`; `\(i:K) (x:K->B). x i`; `t:K->bool`]
     MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_SUM_PROJECTION; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET k
        ==> module_homomorphism r
             (product_module t (M:K->B group#(A->B->B)),sum_module k M)
             ((e:(K->bool)->(K->B)->(K->B)) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SUM_MODULE; PRODUCT_MODULE; IN_ELIM_THM] THEN
    EXPAND_TAC "e" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:K->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[RESTRICTION] THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_SMUL_ID_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET k
        ==> module_homomorphism r
             (sum_module k (M:K->B group#(A->B->B)),sum_module k M)
             ((e:(K->bool)->(K->B)->(K->B)) t) /\
            module r (product_module t M) /\
            flat_module r (product_module t M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(e:(K->bool)->(K->B)->(K->B)) t = \x. e t (RESTRICTION t x)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `product_module t (M:K->B group#(A->B->B))` THEN
      ASM_SIMP_TAC[ETA_AX];
      FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; FLAT_MODULE_PRODUCT_MODULE]];
    ALL_TAC] THEN
  ABBREV_TAC `S = sum_module k (M:K->B group#(A->B->B))` THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `fx = \t. {z | z IN group_carrier(FST(tensor_module r
                    (N':A group#(A->A->A),
                     S:(K->B)group#(A->(K->B)->(K->B))))) /\
                  tensor_module_map r (N',S) (N',S) (\a. a)
                    ((e:(K->bool)->(K->B)->(K->B)) t) z = z}` THEN
  POP_ASSUM(LABEL_TAC "fxdef") THEN
  SUBGOAL_THEN
   `(!t. FINITE t /\ t SUBSET k
         ==> submodule r
              (tensor_module r
                (N':A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B))))
              ((fx:(K->bool)->(((A#(K->B))->A)->bool)->bool) t)) /\
    (!t t'. FINITE t /\ t SUBSET k /\ FINITE t' /\ t' SUBSET k /\
            t SUBSET t'
            ==> fx t SUBSET fx t')`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fxdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_EQUALIZER THEN
      EXISTS_TAC
       `tensor_module r
         (N':A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))` THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                   MODULE_HOMOMORPHISM_ID; ETA_AX];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:((A#(K->B))->A)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")) THEN
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "fix" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th] THEN
        GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      ASM_SIMP_TAC[GSYM TENSOR_MODULE_MAP_COMPOSE; MODULE_HOMOMORPHISM_ID;
                   o_DEF; ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r
      (N':A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B))))) SUBSET
    UNIONS {(fx:(K->bool)->(((A#(K->B))->A)->bool)->bool) t |
            FINITE t /\ t SUBSET k}`
  MP_TAC THENL
   [MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS_DIRECTED THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
                  EXISTS_IN_GSPEC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET];
        ALL_TAC] THEN
      X_GEN_TAC `t:K->bool` THEN REPEAT DISCH_TAC THEN
      X_GEN_TAC `t':K->bool` THEN REPEAT DISCH_TAC THEN
      EXISTS_TAC `t UNION t':K->bool` THEN
      ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION];
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
      EXISTS_TAC
       `{i | i IN k /\
             ~((x:K->B) i = group_id(FST((M:K->B group#(A->B->B)) i)))}` THEN
      USE_THEN "fxdef" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; PURE_TENSOR_BILINEAR_GEN; SUBSET_RESTRICT;
                   TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                   SUBSET_REFL]];
    GEN_REWRITE_TAC LAND_CONV [SUBSET] THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN DISCH_TAC] THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_ALT; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID] THEN
  X_GEN_TAC `z:((A#(K->B))->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:((A#(K->B))->A)->bool`) THEN
  USE_THEN "fxdef" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:K->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fix"))) THEN
  SUBGOAL_THEN
   `tensor_module_map r
     (N':A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))
     (N',product_module t (M:K->B group#(A->B->B))) (\a. a) (RESTRICTION t)
     z =
    group_id(FST(tensor_module r (N',product_module t M)))`
  (LABEL_TAC "w0") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `product_module t (M:K->B group#(A->B->B))`;
      `N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`]
     FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N':A group#(A->A->A)`;
      `S:(K->B)group#(A->(K->B)->(K->B))`; `N':A group#(A->A->A)`;
      `product_module t (M:K->B group#(A->B->B))`; `\a:A. a`;
      `RESTRICTION (t:K->bool):(K->B)->(K->B)`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REMOVE_THEN "ker" (MP_TAC o AP_TERM
     `tensor_module_map r
       (N:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))
       (N,product_module t (M:K->B group#(A->B->B))) (\a. a)
       (RESTRICTION t)`);
    REMOVE_THEN "w0" (MP_TAC o AP_TERM
     `tensor_module_map r
       (N':A group#(A->A->A),product_module t (M:K->B group#(A->B->B)))
       (N',S:(K->B)group#(A->(K->B)->(K->B))) (\a. a)
       ((e:(K->bool)->(K->B)->(K->B)) t)`)] THEN
  ASM_SIMP_TAC[GSYM TENSOR_MODULE_MAP_COMPOSE; MODULE_HOMOMORPHISM_ID;
               o_DEF; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* Base change preserves flatness: for a ring homomorphism h: r -> s and a   *)
(* flat r-module M the s-module base_change_module (r,s) h M is flat. By the *)
(* cancellation isomorphism N (x)_s (s (x)_r M) ~= N (x)_r M                 *)
(* (TENSOR_MODULE_BASE_CHANGE_CANCEL of Algebra/tensor.ml), tensoring it     *)
(* with a monomorphism of s-modules is tensoring M over r with that          *)
(* monomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->B) (M:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module r M /\ flat_module r M
        ==> flat_module s (base_change_module (r,s) h M)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM;
               MODULE_BASE_CHANGE_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`N':B group#(B->B->B)`; `N:B group#(B->B->B)`; `u:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `module r (restrict_scalars (h:A->B) (N':B group#(B->B->B))) /\
    module r (restrict_scalars h (N:B group#(B->B->B))) /\
    module_monomorphism r (restrict_scalars h N',restrict_scalars h N)
                          (u:B->B)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; RESTRICT_SCALARS] THEN
    ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN; MODULE_MONOMORPHISM_INJECTIVE;
                  MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:C group#(A->C->C)`;
    `restrict_scalars (h:A->B) (N':B group#(B->B->B))`;
    `restrict_scalars (h:A->B) (N:B group#(B->B->B))`; `u:B->B`]
   FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    LABEL_TAC "mono" th THEN
    ASSUME_TAC(MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `N':B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (M:C group#(A->C->C))`;
    `N:B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (M:C group#(A->C->C))`;
    `u:B->B`; `\x:(B#C->A)->bool. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE; MODULE_HOMOMORPHISM_ID;
               MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:B group#(B->B->B)`;
                 `M:C group#(A->C->C)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N':B group#(B->B->B)`;
                 `M:C group#(A->C->C)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),
                 base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))))
        ==> f1 z IN
            group_carrier(FST(tensor_module r (restrict_scalars h N',M)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LEFT_TENSOR_MODULE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),
                 base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))))
        ==> tensor_module_map s (N',base_change_module (r,s) h M)
             (N:B group#(B->B->B),base_change_module (r,s) h M) u (\x. x) z =
            g2 (tensor_module_map r (restrict_scalars h N',M)
                 (restrict_scalars h N,M) u (\x. x) (f1 z))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN group_carrier(FST(tensor_module r
                (restrict_scalars (h:A->B) (N':B group#(B->B->B)),
                 M:C group#(A->C->C))))
          ==> tensor_module_map s (N',base_change_module (r,s) h M)
               (N:B group#(B->B->B),base_change_module (r,s) h M) u (\x. x)
               (g1 x) =
              g2 (tensor_module_map r (restrict_scalars h N',M)
                   (restrict_scalars h N,M) u (\x. x) x)`
     (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `restrict_scalars (h:A->B)
       (tensor_module s (N:B group#(B->B->B),
          base_change_module (r,s) h (M:C group#(A->C->C))))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `restrict_scalars (h:A->B)
         (tensor_module s (N':B group#(B->B->B),
            base_change_module (r,s) h (M:C group#(A->C->C))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE;
        MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN] THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (restrict_scalars (h:A->B) (N:B group#(B->B->B)),
                         M:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[RESTRICT_SCALARS] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                   MODULE_MONOMORPHISM_IMP_HOMOMORPHISM; RESTRICT_SCALARS;
                   BASE_CHANGE_MODULE; PURE_TENSOR_BILINEAR_GEN;
                   MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE;
                   ALGEBRA_MODULE; RING_1]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`z1:(B#((B#C->A)->bool)->B)->bool`;
    `z2:(B#((B#C->A)->bool)->B)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o AP_TERM
     `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z1 = f1 z2`
   (MP_TAC o AP_TERM
     `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`)
  THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  ASM_SIMP_TAC[]);;
