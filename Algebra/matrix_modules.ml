(* ========================================================================= *)
(* The column vectors over a ring as a module, and matrices as the           *)
(* homomorphisms between these modules.                                      *)
(*                                                                           *)
(*   ring_vector_module r  = (ring_vector_group r,ring_vector_cmul r): the   *)
(*                           vectors A^N with entries in r as an r-module,   *)
(*                           r^N for short                                   *)
(*   ring_matrix_of r f    = the matrix whose j-th column is                 *)
(*                           f(ring_vector_basis r j)                        *)
(*                                                                           *)
(* The vectors and matrices are those of Algebra/matrix_groups.ml, the       *)
(* modules those of Algebra/modules.ml. Main results: r^N is a module with   *)
(* the basis ring_vector_basis r j, j in 1..N                                *)
(* (MODULE_BASIS_RING_VECTOR_BASIS), so it is finite free, of dimension N    *)
(* unless r is the trivial ring, and isomorphic to the free module on 1..N;  *)
(* the product with a matrix is a module homomorphism, every module          *)
(* homomorphism f from r^N to r^M is the product with ring_matrix_of r f     *)
(* (RING_MATRIX_VECTOR_MUL_MATRIX_OF), and GL_N(r) is isomorphic to the      *)
(* group of module automorphisms of r^N                                      *)
(* (GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM); two matrices are   *)
(* conjugate by an element of GL_N(r) iff a module automorphism of r^N       *)
(* intertwines them (RING_MATRIX_SIMILAR_INTERTWINE).                        *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/permutations.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/matrix_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The column vectors over a ring as a module, on which the matrices act by  *)
(* module homomorphisms.                                                     *)
(* ------------------------------------------------------------------------- *)

let ring_vector_module = new_definition
 `ring_vector_module (r:A ring) =
        (ring_vector_group r:(A^N)group,ring_vector_cmul r:A->A^N->A^N)`;;

let RING_VECTOR_MODULE = prove
 (`!K:A ring.
        FST(ring_vector_module K:(A^N)group#(A->A^N->A^N)) =
        ring_vector_group K /\
        SND(ring_vector_module K:(A^N)group#(A->A^N->A^N)) =
        ring_vector_cmul K`,
  REWRITE_TAC[ring_vector_module; FST; SND]);;

let MODULE_RING_VECTOR_MODULE = prove
 (`!r:A ring. module r (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  GEN_TAC THEN
  REWRITE_TAC[ring_vector_module; module_def; ABELIAN_RING_VECTOR_GROUP] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; ring_vector_add; ring_vector_cmul;
              IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MUL; RING_ADD_LDISTRIB;
           RING_ADD_RDISTRIB; RING_MUL_ASSOC; RING_MUL_LID]);;

let SUBMODULE_RING_VECTOR_MODULE = prove
 (`!(a:R ring) (t:R^N->bool).
        submodule a (ring_vector_module a) t <=>
        (!x. x IN t ==> ring_vector a x) /\
        ring_vector_0 a IN t /\
        (!x y. x IN t /\ y IN t ==> ring_vector_add a x y IN t) /\
        (!c x. c IN ring_carrier a /\ x IN t ==> ring_vector_cmul a c x IN t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[submodule; ring_vector_module; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `x:R^N` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_vector_neg a (x:R^N) =
    ring_vector_cmul a (ring_neg a (ring_1 a)) x`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_vector a (x:R^N)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[ring_vector; CART_EQ; RING_VECTOR_NEG_COMPONENT;
             RING_VECTOR_CMUL_COMPONENT] THEN
    SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
    ASM_SIMP_TAC[RING_NEG; RING_1]]);;

let MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> module_homomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),
              ring_vector_module r:(A^M)group#(A->A^M->A^M))
             (ring_matrix_vector_mul r m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_vector_module; module_homomorphism; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RING_MATRIX_VECTOR_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ADD_LDISTRIB;
               RING_MATRIX_VECTOR_MUL_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* r^N is isomorphic to the free module on 1..N, with the standard basis as  *)
(* a basis: it is finite free, of dimension N unless r is the trivial ring,  *)
(* homomorphisms out of it are determined by their values on the basis, and  *)
(* if b_1, ..., b_N span a module and are independent then                   *)
(* v |-> sum_i v_i b_i is an isomorphism from r^N.                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR = prove
 (`!r:A ring.
        module_homomorphism r
         (free_module r (1..dimindex(:N)),
          ring_vector_module r:(A^N)group#(A->A^N->A^N))
         (\x. lambda i. x i)`,
  GEN_TAC THEN
  REWRITE_TAC[FREE_MODULE_ALT; ring_vector_module; module_homomorphism] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP;
              ring_vector_add; ring_vector_cmul; SUM_GROUP_CLAUSES;
              IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RESTRICTION; IN_NUMSEG]);;

let RING_VECTOR_FREE_MODULE_BASIS = prove
 (`!(r:A ring) j.
        (lambda i. free_module_basis r (1..dimindex(:N)) j i):A^N =
        ring_vector_basis r j`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis; free_module_basis;
           RESTRICTION; IN_NUMSEG]);;

let RING_VECTOR_IN_FREE_MODULE_IMAGE = prove
 (`!r (v:A^N).
        ring_vector r v
        ==> RESTRICTION (1..dimindex(:N)) (\i. v$i) IN
              group_carrier(FST(free_module r (1..dimindex(:N)))) /\
            (lambda i. RESTRICTION (1..dimindex(:N)) (\i. v$i) i):A^N = v`,
  REWRITE_TAC[ring_vector; CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `1..dimindex(:N)` THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RESTRICTION; IN_NUMSEG]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_RING_VECTOR = prove
 (`!r:A ring.
        module_isomorphism r
         (free_module r (1..dimindex(:N)),
          ring_vector_module r:(A^N)group#(A->A^N->A^N))
         (\x. lambda i. x i)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `r:A ring` MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR) THEN
  MP_TAC(ISPEC `r:A ring` RING_VECTOR_IN_FREE_MODULE_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `1..dimindex(:N)`] (CONJUNCT1 FREE_MODULE)) THEN
  REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM
               (SPEC_ALL MODULE_FREE_MODULE)] THEN
  REWRITE_TAC[FREE_MODULE_ALT; ring_vector_module] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; RING_VECTOR_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; IN_NUMSEG];
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (1..dimindex(:N)) (\i. (v:A^N)$i)` THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ring_vector r (v:A^N)`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM; CART_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `1..dimindex(:N)` THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[LAMBDA_BETA]]);;

let MODULE_BASIS_RING_VECTOR_BASIS = prove
 (`!r:A ring.
        module_basis r (ring_vector_module r:(A^N)group#(A->A^N->A^N))
                       (IMAGE (ring_vector_basis r) (1..dimindex(:N)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (1..dimindex(:N))`;
    `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
    `\x:num->A. (lambda i. x i):A^N`;
    `IMAGE (free_module_basis (r:A ring) (1..dimindex(:N)))
           (1..dimindex(:N))`]
   MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; MODULE_RING_VECTOR_MODULE;
              MODULE_ISOMORPHISM_FREE_MODULE_RING_VECTOR;
              MODULE_BASIS_FREE_MODULE] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; RING_VECTOR_FREE_MODULE_BASIS; ETA_AX]);;

let FINITE_FREE_MODULE_RING_VECTOR_MODULE = prove
 (`!r:A ring.
        finite_free_module r (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  EXISTS_TAC `IMAGE (ring_vector_basis r:num->A^N) (1..dimindex(:N))` THEN
  SIMP_TAC[MODULE_BASIS_RING_VECTOR_BASIS; FINITE_IMAGE; FINITE_NUMSEG]);;

let MODULE_DIMENSION_RING_VECTOR_MODULE = prove
 (`!r:A ring.
        ~trivial_ring r
        ==> module_dimension r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N)) =
            dimindex(:N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
    `IMAGE (ring_vector_basis r:num->A^N) (1..dimindex(:N))`]
   MODULE_DIMENSION_EQ_CARD_GEN) THEN
  ASM_SIMP_TAC[GSYM TRIVIAL_RING_10; MODULE_RING_VECTOR_MODULE;
               MODULE_BASIS_RING_VECTOR_BASIS; FINITE_IMAGE;
               FINITE_NUMSEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[RING_VECTOR_BASIS_EQ]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_RING_VECTOR_MODULE = prove
 (`!r (H:C group) (e:A->C->C) f g.
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),(H,e)) f /\
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),(H,e)) g /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> f(ring_vector_basis r j) = g(ring_vector_basis r j))
        ==> !v. ring_vector r v ==> f v = g v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `(H:C group,e:A->C->C)`;
                 `(f:A^N->C) o (\x. lambda i. x i)`;
                 `(g:A^N->C) o (\x. lambda i. x i)`]
      MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; RING_VECTOR_FREE_MODULE_BASIS; IN_NUMSEG] THEN
    MP_TAC(ISPEC `r:A ring` MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector_module]) THEN
    REWRITE_TAC[FREE_MODULE_ALT; ring_vector_module] THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(ring_vector_group r:(A^N)group,
                 ring_vector_cmul r:A->A^N->A^N)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
    MP_TAC(SPEC `RESTRICTION (1..dimindex(:N)) (\i. (v:A^N)$i)` th)) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A^N`] RING_VECTOR_IN_FREE_MODULE_IMAGE) THEN
  ASM_SIMP_TAC[o_THM]);;

let MODULE_SPAN_RING_VECTOR_BASIS = prove
 (`!r:A ring.
        module_span r (ring_vector_module r)
          (IMAGE (ring_vector_basis r) (1..dimindex(:N))) =
        group_carrier(FST(ring_vector_module r:(A^N)group#(A->A^N->A^N)))`,
  GEN_TAC THEN MP_TAC(ISPEC `r:A ring` MODULE_BASIS_RING_VECTOR_BASIS) THEN
  SIMP_TAC[module_basis]);;

let FINITELY_GENERATED_RING_VECTOR_MODULE = prove
 (`!r:A ring.
        finitely_generated_module r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  SIMP_TAC[FINITE_FREE_IMP_FINITELY_GENERATED_MODULE;
           FINITE_FREE_MODULE_RING_VECTOR_MODULE]);;

let GROUP_SUM_RING_VECTOR_BASIS = prove
 (`!r (M:B group#(A->B->B)) (b:num->B) j.
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M)) /\
        1 <= j /\ j <= dimindex(:N)
        ==> group_sum (FST M) (1..dimindex(:N))
             (\i. SND M ((ring_vector_basis r j:A^N)$i) (b i)) = b j`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:num->B`; `j:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {j}
     (\i. (e:A->B->B) ((ring_vector_basis r j:A^N)$i) (b i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[SING_SUBSET; IN_NUMSEG; IN_SING] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_COMPONENT];
    REWRITE_TAC[GROUP_SUM_SING] THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_COMPONENT]]);;

let MODULE_HOMOMORPHISM_RING_VECTOR_SUM = prove
 (`!r (M:B group#(A->B->B)) (b:num->B).
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M))
        ==> module_homomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),M)
             (\v. group_sum (FST M) (1..dimindex(:N))
                    (\i. SND M (v$i) (b i)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_ADD_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_MUL_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[module_homomorphism; RING_VECTOR_MODULE; GROUP_HOMOMORPHISM;
              RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              ring_vector] THEN
  ASM_SIMP_TAC[RING_VECTOR_ADD_COMPONENT; RING_VECTOR_CMUL_COMPONENT]);;

(* The last hypothesis is the independence of b_1, ..., b_N: a combination   *)
(* sum_i v_i b_i is zero only if all its coefficients are.                   *)
let MODULE_ISOMORPHISM_RING_VECTOR_SUM = prove
 (`!r (M:B group#(A->B->B)) (b:num->B).
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M)) /\
        module_span r M (IMAGE b (1..dimindex(:N))) = group_carrier(FST M) /\
        (!v:A^N. ring_vector r v /\
                 group_sum (FST M) (1..dimindex(:N)) (\i. SND M (v$i) (b i)) =
                 group_id(FST M)
                 ==> v = ring_vector_0 r)
        ==> module_isomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),M)
             (\v. group_sum (FST M) (1..dimindex(:N))
                    (\i. SND M (v$i) (b i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:num->B`]
    MODULE_HOMOMORPHISM_RING_VECTOR_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_VECTOR_MODULE; RING_VECTOR_GROUP; IN_ELIM_THM];
    MATCH_MP_TAC(SET_RULE
     `IMAGE (f:A->B) s = t
      ==> !y. y IN t ==> ?x. x IN s /\ f x = y`)] THEN
  REWRITE_TAC[GSYM MODULE_SPAN_RING_VECTOR_BASIS] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `IMAGE (ring_vector_basis r:num->A^N) (1..dimindex(:N))` o
    MATCH_MP (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN)
     (ISPEC `r:A ring` MODULE_RING_VECTOR_MODULE))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_MODULE; RING_VECTOR_GROUP;
              IN_ELIM_THM; RING_VECTOR_BASIS] THEN
  DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  ASM_SIMP_TAC[IN_NUMSEG; o_THM; GROUP_SUM_RING_VECTOR_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* Every homomorphism f between modules of column vectors is the product     *)
(* with a matrix, ring_matrix_of r f, and the matrix of g o f is the product *)
(* of the matrices of g and f; GL_N(r) is the automorphism group of r^N; and *)
(* two matrices are similar iff an automorphism of r^N intertwines them.     *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_of = new_definition
 `(ring_matrix_of (r:A ring) (f:A^N->A^M)):A^N^M =
        lambda i j. (f(ring_vector_basis r j))$i`;;

let RING_MATRIX_OF = prove
 (`!r (f:A^N->A^M).
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),
          ring_vector_module r:(A^M)group#(A->A^M->A^M)) f
        ==> ring_matrix r (ring_matrix_of r f)`,
  REWRITE_TAC[ring_vector_module; module_homomorphism; group_homomorphism;
              RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix] THEN
  SIMP_TAC[ring_matrix_of; LAMBDA_BETA] THEN
  ASM_SMT_TAC[ring_vector; RING_VECTOR_BASIS]);;

let RING_MATRIX_VECTOR_MUL_MATRIX_OF = prove
 (`!r (f:A^N->A^M).
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),
          ring_vector_module r:(A^M)group#(A->A^M->A^M)) f
        ==> !v. ring_vector r v
                ==> ring_matrix_vector_mul r (ring_matrix_of r f) v = f v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_OF) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_vector_group r:(A^M)group`;
                 `ring_vector_cmul r:A->A^M->A^M`;
                 `ring_matrix_vector_mul r (ring_matrix_of r (f:A^N->A^M))`;
                 `f:A^N->A^M`]
        MODULE_HOMOMORPHISMS_EQ_FROM_RING_VECTOR_MODULE) THEN
  REWRITE_TAC[GSYM ring_vector_module] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS] THEN
  ASM_SIMP_TAC[ring_matrix_of; LAMBDA_BETA]);;

let RING_MATRIX_OF_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_of r (ring_matrix_vector_mul r m) = m`,
  SIMP_TAC[CART_EQ; ring_matrix_of; LAMBDA_BETA;
           RING_MATRIX_VECTOR_MUL_BASIS]);;

let RING_MATRIX_OF_ID = prove
 (`!r:A ring. ring_matrix_of r (\v:A^N. v) = ring_matrix_1 r`,
  SIMP_TAC[ring_matrix_of; CART_EQ; LAMBDA_BETA; RING_VECTOR_BASIS_COMPONENT;
           RING_MATRIX_1_COMPONENT]);;

let RING_MATRIX_OF_COMPOSE = prove
 (`!r (f:A^P->A^N) (g:A^N->A^M).
        module_homomorphism r (ring_vector_module r,ring_vector_module r) f /\
        module_homomorphism r (ring_vector_module r,ring_vector_module r) g
        ==> ring_matrix_of r (g o f) =
            ring_matrix_mul r (ring_matrix_of r g) (ring_matrix_of r f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
  EXISTS_TAC `r:A ring` THEN
  SUBGOAL_THEN
   `module_homomorphism r (ring_vector_module r,ring_vector_module r)
     ((g:A^N->A^M) o (f:A^P->A^N))`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:A^P. ring_vector r v ==> ring_vector r (f v:A^N)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF; RING_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_OF; RING_MATRIX_MUL; RING_VECTOR_BASIS;
               GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
               RING_MATRIX_VECTOR_MUL_MATRIX_OF; o_THM]);;

let MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^N).
        m IN group_carrier(general_linear_group r)
        ==> module_isomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),
              ring_vector_module r)
             (ring_matrix_vector_mul r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`]
                MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`]
                MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV; ring_vector_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_vector_mul r (ring_matrix_inv r (m:A^N^N))` THEN
  ASM_REWRITE_TAC[module_isomorphisms; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV;
               RING_MATRIX_VECTOR_MUL_LID]);;

let RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP = prove
 (`!r (f:A^N->A^N).
        module_isomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),ring_vector_module r) f
        ==> ring_matrix_of r f IN group_carrier(general_linear_group r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^N->A^N` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SURJECTIVE; RING_MATRIX_OF] THEN
  X_GEN_TAC `y:A^N` THEN DISCH_TAC THEN EXISTS_TAC `(g:A^N->A^N) y` THEN
  SUBGOAL_THEN `ring_vector r ((g:A^N->A^N) y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF; RING_MATRIX_VECTOR_MUL];
    RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_MODULE; RING_VECTOR_GROUP;
                                IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF]]);;

let RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP_EQ = prove
 (`!r (f:A^N->A^N).
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),ring_vector_module r) f
        ==> (ring_matrix_of r f IN group_carrier(general_linear_group r) <=>
             module_isomorphism r
              (ring_vector_module r:(A^N)group#(A->A^N->A^N),
               ring_vector_module r) f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_ISOMORPHISM_EQ) THEN
  EXISTS_TAC `ring_matrix_vector_mul r (ring_matrix_of r (f:A^N->A^N))` THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE; RING_VECTOR_MODULE;
               MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL; RING_VECTOR_GROUP;
               IN_ELIM_THM; RING_MATRIX_VECTOR_MUL_MATRIX_OF]);;

(* Vectors b 1, ..., b N that span r^N are the columns of an element of      *)
(* GL_N(r).                                                                  *)
let GENERAL_LINEAR_GROUP_EXISTS_SPANNING_COLUMNS = prove
 (`!r (b:num->A^N).
        (!j. 1 <= j /\ j <= dimindex(:N) ==> ring_vector r (b j)) /\
        module_span r (ring_vector_module r) (IMAGE b (1..dimindex(:N))) =
        group_carrier(ring_vector_group r)
        ==> ?g. g IN group_carrier(general_linear_group r) /\
                !j. 1 <= j /\ j <= dimindex(:N)
                    ==> ring_matrix_vector_mul r g (ring_vector_basis r j) =
                        b j`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(lambda i j. (b j:A^N)$i):A^N^N` THEN
  MP_TAC(ISPECL [`r:A ring`; `b:num->A^N`]
   (INST_TYPE [`:N`,`:M`] RING_MATRIX_LAMBDA_COLUMNS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g = (lambda i j. (b j:A^N)$i):A^N^N` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SURJECTIVE] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                 `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                 `ring_matrix_vector_mul r (g:A^N^N)`;
                 `IMAGE (ring_vector_basis r:num->A^N) (1..dimindex(:N))`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE; MODULE_SPAN_RING_VECTOR_BASIS;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL; RING_VECTOR_MODULE;
               RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
               RING_VECTOR_BASIS; GSYM IMAGE_o] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul r (g:A^N^N) o ring_vector_basis r)
          (1..dimindex(:N)) = IMAGE b (1..dimindex(:N))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[IN_NUMSEG; o_THM];
    ASM_REWRITE_TAC[RING_VECTOR_GROUP] THEN SET_TAC[]]);;

(* The elements of module_automorphism_group are the identity outside the    *)
(* carrier of the module, hence the conditional.                             *)
let GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM = prove
 (`!r:A ring.
        group_isomorphism
         (general_linear_group r:(A^N^N)group,
          module_automorphism_group r
           (ring_vector_module r:(A^N)group#(A->A^N->A^N)))
         (\m v. if ring_vector r v then ring_matrix_vector_mul r m v else v)`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM
   (ISPEC `r:A ring` GROUP_ACTION_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; MODULE_AUTOMORPHISM_GROUP;
              SYMMETRIC_GROUP; RING_VECTOR_MODULE; RING_VECTOR_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MODULE_VAR_RULE MODULE_ISOMORPHISM_EQ) THEN
    EXISTS_TAC `ring_matrix_vector_mul r (m:A^N^N)` THEN
    ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE; RING_VECTOR_MODULE;
                 MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL;
                 RING_VECTOR_GROUP; IN_ELIM_THM];
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A^N->A^N` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_matrix_of r (f:A^N->A^N)` THEN
    ASM_SIMP_TAC[RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:A^N` THEN COND_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[permutes; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FUN_EQ_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_vector_basis r j:A^N`) THEN
    REWRITE_TAC[RING_VECTOR_BASIS]]);;

let ISOMORPHIC_GENERAL_LINEAR_GROUP_AUTOMORPHISM = prove
 (`!r:A ring.
        (general_linear_group r:(A^N^N)group) isomorphic_group
        module_automorphism_group r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM]);;

let RING_MATRIX_SIMILAR_INTERTWINE = prove
 (`!r (A:A^N^N) B.
        ring_matrix r A /\ ring_matrix r B
        ==> ((?P. P IN group_carrier(general_linear_group r) /\
                  A = ring_matrix_mul r (ring_matrix_mul r P B)
                                        (ring_matrix_inv r P)) <=>
             (?g. module_isomorphism r
                   (ring_vector_module r,ring_vector_module r) g /\
                  !x. ring_vector r x
                      ==> g(ring_matrix_vector_mul r A x) =
                          ring_matrix_vector_mul r B (g x)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `ring_matrix_vector_mul r (ring_matrix_inv r (P:A^N^N))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_INV;
                   RING_MATRIX_DET_INV; RING_UNIT_INV];
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL_ASSOC;
                   RING_MATRIX_INV; RING_MATRIX_MUL; RING_MATRIX_VECTOR_MUL;
                   RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `g:A^N->A^N`]
    RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `g:A^N->A^N`]
    RING_MATRIX_VECTOR_MUL_MATRIX_OF) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
               IN_GENERAL_LINEAR_GROUP] THEN
  ABBREV_TAC `Q = ring_matrix_of r (g:A^N->A^N)` THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_inv r (Q:A^N^N)` THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_DET_INV; RING_UNIT_INV;
               RING_MATRIX_INV_INV] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (Q:A^N^N) (A:A^N^N) = ring_matrix_mul r (B:A^N^N) Q`
  (MP_TAC o AP_TERM
    `ring_matrix_mul r (ring_matrix_inv r (Q:A^N^N)):A^N^N->A^N^N`)
  THENL
   [MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                 RING_VECTOR_BASIS; RING_MATRIX_VECTOR_MUL];
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]]);;
