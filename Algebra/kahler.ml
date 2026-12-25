(* ========================================================================= *)
(* Derivations and Kahler differentials (Matsumura, Commutative Ring Theory; *)
(* Eisenbud, Commutative Algebra with a View Toward Algebraic Geometry).     *)
(*                                                                           *)
(*   derivation (r,s) h M D       D: s -> M is additive, D(x y) = x Dy +     *)
(*                                y Dx, and D kills the image of h: r -> s   *)
(*   trivial_extension_ring s M   the ring s * M on the pairs (x,m), with    *)
(*                                (x,m) (y,n) = (x y,x n + y m)              *)
(*   kahler_module (r,s) h        the s-module Omega_{s/r} of differentials  *)
(*   kahler_d (r,s) h             the universal derivation d: s -> Omega     *)
(*   kahler_lift (r,s) h M D      the s-linear map Omega -> M, dx |-> D x    *)
(*                                                                           *)
(* Here s is an r-algebra through h, and M is an s-module (a pair of a group *)
(* and a scalar multiplication, as in Algebra/modules.ml). The first part of *)
(* the file is on derivations: the rules of calculation, derivations as the  *)
(* sections of s * M, derivations of polynomial rings and of localizations,  *)
(* partial derivatives and the chain rule. The second part is on Omega: the  *)
(* r-derivations of s into M correspond to the s-linear maps from            *)
(* Omega_{s/r} to M (KAHLER_MODULE_UNIVERSAL, KAHLER_LIFT); Omega is free on *)
(* the dX_v for polynomial rings and their localizations; the two            *)
(* fundamental exact sequences; localization and base change; the Jacobian   *)
(* presentation of Omega for r[X]/j (KAHLER_MODULE_JACOBIAN, and from        *)
(* generators of j KAHLER_MODULE_POLY_QUOTIENT); a finite field extension is *)
(* separable iff its Omega is trivial, and Omega of a purely transcendental  *)
(* extension k(s)/k is free on the dx, x IN s.                               *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;

(* ------------------------------------------------------------------------- *)
(* Derivations. For an r-algebra h: r -> s and an s-module M, an             *)
(* r-derivation D: s -> M is additive, satisfies the Leibniz rule            *)
(* D(x y) = x Dy + y Dx, and kills the image of r. The definition asks       *)
(* nothing of h and M: the theorems assume that h is a ring homomorphism and *)
(* that M is a module where they need it.                                    *)
(* ------------------------------------------------------------------------- *)

let derivation = new_definition
 `derivation (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C)) (D:B->C) <=>
        (!x. x IN ring_carrier s ==> D x IN group_carrier(FST M)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_add s x y) = group_mul (FST M) (D x) (D y)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_mul s x y) =
                   group_mul (FST M) (SND M x (D y)) (SND M y (D x))) /\
        (!a. a IN ring_carrier r ==> D(h a) = group_id(FST M))`;;

let DERIVATION_IN_CARRIER = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x. x IN ring_carrier s ==> D x IN group_carrier(FST M)`,
  SIMP_TAC[derivation]);;

let DERIVATION_ADD = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_add s x y) = group_mul (FST M) (D x) (D y)`,
  SIMP_TAC[derivation]);;

let DERIVATION_MUL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_mul s x y) =
                      group_mul (FST M) (SND M x (D y)) (SND M y (D x))`,
  SIMP_TAC[derivation]);;

let DERIVATION_ALGEBRA_MAP = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !a. a IN ring_carrier r ==> D(h a) = group_id(FST M)`,
  SIMP_TAC[derivation]);;

let DERIVATION_IMP_GROUP_HOMOMORPHISM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> group_homomorphism (ring_additive_group s,FST M) D`,
  SIMP_TAC[derivation; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
           FORALL_IN_IMAGE]);;

(* The notion in the form of the textbooks: an additive map with the Leibniz *)
(* rule that kills the image of r.                                           *)
let DERIVATION_EQ_GROUP_HOMOMORPHISM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D <=>
        group_homomorphism (ring_additive_group s,FST M) D /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_mul s x y) =
                   group_mul (FST M) (SND M x (D y)) (SND M y (D x))) /\
        (!a. a IN ring_carrier r ==> D(h a) = group_id(FST M))`,
  REWRITE_TAC[derivation; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE; CONJ_ASSOC]);;

let DERIVATION_0 = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D ==> D(ring_0 s) = group_id(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP DERIVATION_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP]);;

let DERIVATION_NEG = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x. x IN ring_carrier s
                ==> D(ring_neg s x) = group_inv (FST M) (D x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o
    MATCH_MP DERIVATION_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP]);;

let DERIVATION_SUB = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        derivation (r,s) h M D
        ==> !x y. x IN ring_carrier s /\ y IN ring_carrier s
                  ==> D(ring_sub s x y) = group_div (FST M) (D x) (D y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ring_sub; group_div] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP DERIVATION_ADD th; MATCH_MP DERIVATION_NEG th;
             RING_NEG]));;

(* A derivation is additive on finite sums.                                  *)
let DERIVATION_SUM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D (f:K->B) k.
        derivation (r,s) h M D /\ FINITE k /\
        (!i. i IN k ==> f i IN ring_carrier s)
        ==> D(ring_sum s k f) = group_sum (FST M) k (\i. D(f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_SUM_RING_ADDITIVE_GROUP; GSYM o_DEF] THEN
  MATCH_MP_TAC GROUP_SUM_HOMOMORPHIC_IMAGE THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; RING_ADDITIVE_GROUP] THEN
  ASM_MESON_TAC[DERIVATION_IMP_GROUP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* DERIVATION_ASM_SIMP_TAC ths simplifies with the assumptions, the theorems *)
(* ths, the module laws instantiated to each assumption module s M and the   *)
(* derivation laws of the section above instantiated to each assumption      *)
(* derivation (r,s) h M D (it is GEN_MODULE_DEEP_ASM_SIMP_TAC of             *)
(* Algebra/modules.ml with these laws). An assumption about a module         *)
(* restrict_scalars f M is also used unfolded, for the pair                  *)
(* (FST M,\a. SND M (f a)), so that the laws speak of the group and the      *)
(* scalar multiplication of M.                                               *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_ASM_SIMP_TAC =
  let tac = GEN_MODULE_DEEP_ASM_SIMP_TAC
   [DERIVATION_IN_CARRIER; DERIVATION_ADD; DERIVATION_MUL;
    DERIVATION_ALGEBRA_MAP; DERIVATION_0; DERIVATION_NEG; DERIVATION_SUB] in
  let unfold (_,th) =
    let c = fst(dest_const(fst(strip_comb(concl th)))) in
    if c <> "module" && c <> "derivation" then failwith "unfold" else
    let th' = REWRITE_RULE[restrict_scalars] th in
    if concl th' = concl th then failwith "unfold" else th' in
  fun ths (asl,w as gl) ->
    let ex = mapfilter unfold asl in
    if ex = [] then tac ths gl else
    (MAP_EVERY ASSUME_TAC ex THEN tac (RESTRICT_SCALARS::ths) THEN
     MAP_EVERY (fun th -> UNDISCH_THEN (concl th) (K ALL_TAC)) ex) gl;;

(* ------------------------------------------------------------------------- *)
(* A derivation kills 1 and the integers of s, so it is also a derivation    *)
(* over the integers (DERIVATION_OVER_INTEGERS); it is linear over r, and    *)
(* the derivations are the r-linear maps with the Leibniz rule               *)
(* (DERIVATION_EQ_MODULE_HOMOMORPHISM); a derivation may be changed outside  *)
(* the carrier of s, and its composite with a module homomorphism is a       *)
(* derivation.                                                               *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_1 = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> D(ring_1 s) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_1 s:B`; `ring_1 s:B`] o
    MATCH_MP DERIVATION_MUL) THEN
  REWRITE_TAC[RING_1; FST; SND] THEN
  SUBGOAL_THEN `ring_mul s (ring_1 s) (ring_1 s) = ring_1(s:B ring)`
  SUBST1_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->C)(ring_1 s) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_1 s:B` o
                MATCH_MP DERIVATION_IN_CARRIER) THEN
    REWRITE_TAC[RING_1; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->C->C) (ring_1 s) (D(ring_1 s)) = D(ring_1 s)`
  SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RID; GROUP_ID]);;

let DERIVATION_RING_OF_NUM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> !n. D(ring_of_num s n) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_of_num] THENL
   [ASM_MESON_TAC[DERIVATION_0];
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP DERIVATION_ADD th; RING_OF_NUM; RING_1]) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                   `D:B->C`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID]]);;

let DERIVATION_RING_OF_INT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> !n. D(ring_of_int s n) = group_id(FST M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_RING_OF_NUM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_NEG o CONJUNCT2) THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES] THEN
  ASM_SIMP_TAC[RING_OF_NUM; GROUP_INV_ID]);;

let DERIVATION_OVER_INTEGERS = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> derivation (integer_ring,s) (ring_of_int s) M D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP DERIVATION_RING_OF_INT th) THEN MP_TAC(CONJUNCT2 th)) THEN
  REWRITE_TAC[derivation] THEN SIMP_TAC[]);;

let DERIVATION_ALGEBRA_SMUL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D a x.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D /\
        a IN ring_carrier r /\ x IN ring_carrier s
        ==> D(ring_mul s (h a) x) = SND M (h a) (D x)`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    MODULE_ASM_SIMP_TAC[GROUP_MUL_RID]]);;

(* For an s-module M the derivations are the r-linear maps from s, as an     *)
(* r-module, to M with the Leibniz rule: given that rule, killing the image  *)
(* of r is the same as being linear over r.                                  *)
let DERIVATION_EQ_MODULE_HOMOMORPHISM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        ring_homomorphism (r,s) h /\ module s M
        ==> (derivation (r,s) h M D <=>
             module_homomorphism r
              (algebra_module (r,s) h,restrict_scalars h M) D /\
             (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                    ==> D(ring_mul s x y) =
                        group_mul (FST M) (SND M x (D y)) (SND M y (D x))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DERIVATION_EQ_GROUP_HOMOMORPHISM; module_homomorphism;
              algebra_module; RESTRICT_SCALARS; RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q ==> (r <=> s)) ==> (p /\ q /\ r <=> (p /\ s) /\ q)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DERIVATION_ALGEBRA_SMUL THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[DERIVATION_EQ_GROUP_HOMOMORPHISM];
    DISCH_THEN(LABEL_TAC "lin") THEN X_GEN_TAC `a:A` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `ring_mul s ((h:A->B) a) (ring_1 s) = h a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  REMOVE_THEN "lin" (MP_TAC o SPECL [`a:A`; `ring_1 s:B`]) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `\x:B. ring_0 s:B`;
                 `M:C group#(B->C->C)`; `D:B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[DERIVATION_EQ_GROUP_HOMOMORPHISM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_OF_ID; RING_ADDITIVE_GROUP];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[MODULE_SMUL_ID_GEN]]);;

let DERIVATION_EQ = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        derivation (r,s) h M D /\ (!x. x IN ring_carrier s ==> D' x = D x) /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier s
        ==> derivation (r,s) h M D'`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

let DERIVATION_COMPOSE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) (N:D group#(B->D->D)) D f.
        module s M /\ derivation (r,s) h M D /\ module_homomorphism s (M,N) f
        ==> derivation (r,s) h N (f o D)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
    `H:D group`; `g:B->D->D`; `D:B->C`; `f:C->D`] THEN
  REWRITE_TAC[derivation; FST; SND; o_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The r-derivations of s into M are closed under the module operations: the *)
(* zero map, sums, inverses and scalar multiples of derivations are          *)
(* derivations, and so is the sum of a finite family of derivations.         *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_ZERO = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)).
        module s M ==> derivation (r,s) h M (\x. group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN
  REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let DERIVATION_GROUP_MUL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        module s M /\ derivation (r,s) h M D /\ derivation (r,s) h M D'
        ==> derivation (r,s) h M (\x. group_mul (FST M) (D x) (D' x))`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID] THEN
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[]);;

let DERIVATION_GROUP_INV = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> derivation (r,s) h M (\x. group_inv (FST M) (D x))`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[GROUP_INV_MUL; GROUP_INV_ID]);;

let DERIVATION_SCALAR = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D a.
        module s M /\ derivation (r,s) h M D /\ a IN ring_carrier s
        ==> derivation (r,s) h M (\x. SND M a (D x))`,
  REWRITE_TAC[FORALL_PAIR_THM; derivation; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[]);;

let DERIVATION_GROUP_SUM = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) (D:K->B->C) k.
        module s M /\ FINITE k /\ (!i. i IN k ==> derivation (r,s) h M (D i))
        ==> derivation (r,s) h M (\x. group_sum (FST M) k (\i. D i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[DERIVATION_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `(D:K->B->C) i`;
                 `\x. group_sum (FST(M:C group#(B->C->C))) k
                       (\i. (D:K->B->C) i x)`]
    DERIVATION_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT] THEN
  UNDISCH_TAC `derivation (r,s) (h:A->B) M ((D:K->B->C) i)` THEN
  REWRITE_TAC[derivation] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* In any module: the power rule D(x^(n+1)) = ((n+1) x^n) Dx, derivations    *)
(* at inverses, D(1/u) = -(1/u)^2 Du, and the product rule for a finite      *)
(* product and for a finite product of powers (DERIVATION_PRODUCT,           *)
(* DERIVATION_PRODUCT_POW).                                                  *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_POW = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D x n.
        module s M /\ derivation (r,s) h M D /\ x IN ring_carrier s
        ==> D(ring_pow s x (SUC n)) =
            SND M (ring_mul s (ring_of_num s (SUC n)) (ring_pow s x n)) (D x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`;
    `x:B`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP DERIVATION_IN_CARRIER) THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_ADD_LZERO] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ring_pow s (x:B) n IN ring_carrier s /\
    ring_of_num s n:B IN ring_carrier s`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow s (x:B) n`,`X:B`) THEN
  SPEC_TAC(`ring_of_num s n:B`,`N:B`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `ring_mul s x X:B`] o
    REWRITE_RULE[FST; SND] o MATCH_MP DERIVATION_MUL) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul (s:B ring) (ring_add s N (ring_1 s)) X IN ring_carrier s /\
    ring_mul s x X IN ring_carrier s /\
    ring_mul s x (ring_mul s (ring_add s N (ring_1 s)) X) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
                 GSYM(MATCH_MP MODULE_ADD_SMUL th);
                 RING_MUL; RING_ADD; RING_1]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(N:B) IN ring_carrier s`; `(X:B) IN ring_carrier s`;
    `(x:B) IN ring_carrier s`] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC);;

let DERIVATION_INV = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D u.
        module s M /\ derivation (r,s) h M D /\ ring_unit s u
        ==> D(ring_inv s u) =
            group_inv (FST M)
              (SND M (ring_inv s u) (SND M (ring_inv s u) (D u)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`;
    `u:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:C group,e:B->C->C)`;
                 `D:B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier s /\ ring_inv s u IN ring_carrier s /\
    ring_mul s u (ring_inv s u) = ring_1 s /\
    ring_mul s (ring_inv s u) u = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; RING_MUL_RINV; RING_MUL_LINV; ring_unit];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`u:B`; `ring_inv s u:B`] o
    REWRITE_RULE[FST; SND] o MATCH_MP DERIVATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP DERIVATION_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(e:B->C->C) u (D(ring_inv s u)) =
    group_inv G (e (ring_inv s u) ((D:B->C) u))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_inv s u:B`; `u:B`; `(D:B->C)(ring_inv s u)`]) THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

(* The product rule for a finite product, in any module: D(prod_i f i) is    *)
(* the sum over i of (prod_{j <> i} f j) D(f i).                             *)
let DERIVATION_PRODUCT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D (f:K->B) k.
        module s M /\ derivation (r,s) h M D /\ FINITE k /\
        (!i. i IN k ==> f i IN ring_carrier s)
        ==> D(ring_product s k f) =
            group_sum (FST M) k
             (\i. SND M (ring_product s (k DELETE i) f) (D(f i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`; `D:B->C`;
    `f:K->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP DERIVATION_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; GROUP_SUM_CLAUSES_EXISTS] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:C group,e:B->C->C)`;
                   `D:B->C`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `u:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; ABELIAN_GROUP_SUM_CLAUSES;
               FINITE_RESTRICT] THEN
  SUBGOAL_THEN `(a INSERT u) DELETE (a:K) = u` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G u
     (\i. (e:B->C->C) (ring_product s ((a INSERT u) DELETE i) f)
                      ((D:B->C) (f i))) =
    e ((f:K->B) a) (D (ring_product s u f))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:B ring`; `G:C group`; `e:B->C->C`; `(f:K->B) a`; `u:K->bool`;
      `\i. (e:B->C->C) (ring_product s (u DELETE i) f) (D((f:K->B) i))`]
     MODULE_SMUL_GROUP_SUM) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[RING_PRODUCT];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a INSERT u) DELETE (i:K) = a INSERT (u DELETE i)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [REWRITE_RULE[FST; SND] (MATCH_MP DERIVATION_MUL th); RING_PRODUCT]) THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT; GROUP_SUM]);;

(* The same for a product of powers: D(prod_i x_i^(n_i)) is the sum over i   *)
(* of (n_i prod_j x_j^(m_j)) D(x_i), where m_i = n_i - 1 and m_j = n_j for   *)
(* the other j.                                                              *)
let DERIVATION_PRODUCT_POW = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D (x:K->B) nu k.
        module s M /\ derivation (r,s) h M D /\ FINITE k /\
        (!i. i IN k ==> x i IN ring_carrier s)
        ==> D(ring_product s k (\i. ring_pow s (x i) (nu i))) =
            group_sum (FST M) k
             (\i. SND M
                   (ring_mul s (ring_of_num s (nu i))
                     (ring_product s k
                       (\j. ring_pow s (x j)
                             (if j = i then nu j - 1 else nu j))))
                   (D(x i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`; `\i. ring_pow s ((x:K->B) i) (nu i)`; `k:K->bool`]
    DERIVATION_PRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
  ABBREV_TAC `p = ring_product s (k DELETE i)
                   (\i. ring_pow s ((x:K->B) i) (nu i))` THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier s /\ (x:K->B) i IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product s k
     (\j. ring_pow s ((x:K->B) j) (if j = i then nu j - 1 else nu j)) =
    ring_mul s (ring_pow s (x i) (nu i - 1)) p`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`;
                   `\j. ring_pow s ((x:K->B) j)
                          (if j = i then nu j - 1 else nu j)`;
                   `k:K->bool`; `i:K`] RING_PRODUCT_DELETE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `(nu:K->num) i` num_CASES)
  THENL
   [REWRITE_TAC[ring_pow; RING_OF_NUM_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                   `D:B->C`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1] THEN ASM_SIMP_TAC[DERIVATION_POW] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [GSYM(MATCH_MP MODULE_MUL_SMUL_GEN th); RING_MUL; RING_POW;
    RING_OF_NUM]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul s p (ring_mul s c y) = ring_mul s c (ring_mul s y (p:B))`) THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Derivations of s into itself, that is with M = ring_module s. Their       *)
(* iterates are additive and commute with the integers, and                  *)
(* D(x^(n+1)) = (n+1) x^n D(x). On a finite product, D(prod_t f t) is the    *)
(* sum over t of D(f t) times the product of the f t' for t' <> t            *)
(* (DERIVATION_RING_PRODUCT), in particular for products of powers           *)
(* (DERIVATION_RING_PRODUCT_POW). On a finite sum,                           *)
(* D(sum_i y_i) = sum_i D(y_i) and                                           *)
(* D(sum_i h(c_i) y_i) = sum_i h(c_i) D(y_i). The iterate D^n of x^(m+n) b   *)
(* is a multiple of x^m, and D^n(x^n b) = n! D(x)^n b + x c for some c       *)
(* (DERIVATION_ITER_POW_LEADING).                                            *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_RING_MODULE = prove
 (`!k s (h:A->B) D.
        derivation (k,s) h (ring_module s) D <=>
        (!x. x IN ring_carrier s ==> D x IN ring_carrier s) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_add s x y) = ring_add s (D x) (D y)) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> D(ring_mul s x y) =
                   ring_add s (ring_mul s x (D y)) (ring_mul s y (D x))) /\
        (!a. a IN ring_carrier k ==> D(h a) = ring_0 s)`,
  REWRITE_TAC[derivation; RING_MODULE; RING_ADDITIVE_GROUP]);;

let DERIVATION_RING_MODULE_ITER = prove
 (`!k s (h:A->B) D.
        derivation (k,s) h (ring_module s) D
        ==> !n. (!x. x IN ring_carrier s ==> ITER n D x IN ring_carrier s) /\
                (!x y. x IN ring_carrier s /\ y IN ring_carrier s
                       ==> ITER n D (ring_add s x y) =
                           ring_add s (ITER n D x) (ITER n D y)) /\
                (!m x. x IN ring_carrier s
                       ==> ITER n D (ring_mul s (ring_of_num s m) x) =
                           ring_mul s (ring_of_num s m) (ITER n D x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `ring_module(s:B ring)`;
                 `D:B->B`] DERIVATION_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN
   `!m x. x IN ring_carrier s
          ==> (D:B->B)(ring_mul s (ring_of_num s m) x) =
              ring_mul s (ring_of_num s m) (D x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER; RING_ADD; RING_MUL; RING_OF_NUM]);;

let DERIVATION_RING_MODULE_POW = prove
 (`!k s (h:A->B) D x n.
        derivation (k,s) h (ring_module s) D /\ x IN ring_carrier s
        ==> D(ring_pow s x (SUC n)) =
            ring_mul s (ring_of_num s (SUC n))
                       (ring_mul s (ring_pow s x n) (D x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `ring_module(s:B ring)`;
                 `D:B->B`; `x:B`; `n:num`] DERIVATION_POW) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ASM_SIMP_TAC[RING_POW] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  ASM_REWRITE_TAC[]);;

let DERIVATION_RING_PRODUCT = prove
 (`!k s (h:A->B) D (f:K->B) tt.
        derivation (k,s) h (ring_module s) D /\
        FINITE tt /\ (!t. t IN tt ==> f t IN ring_carrier s)
        ==> D(ring_product s tt f) =
            ring_sum s tt
             (\t. ring_mul s (ring_product s (tt DELETE t) f) (D(f t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `ring_module(s:B ring)`;
                 `D:B->B`; `f:K->B`; `tt:K->bool`] DERIVATION_PRODUCT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ASM_SIMP_TAC[ring_module; GROUP_SUM_RING_ADDITIVE_GROUP]);;

let DERIVATION_RING_PRODUCT_POW = prove
 (`!k s (h:A->B) D (x:K->B) nu tt.
        derivation (k,s) h (ring_module s) D /\
        FINITE tt /\ (!t. t IN tt ==> x t IN ring_carrier s)
        ==> D(ring_product s tt (\t. ring_pow s (x t) (nu t))) =
            ring_sum s tt
             (\t. ring_mul s (ring_of_num s (nu t))
                   (ring_mul s
                     (ring_product s tt
                       (\t'. ring_pow s (x t')
                        (if t' = t then nu t' - 1 else nu t')))
                     (D(x t))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `ring_module(s:B ring)`;
                 `D:B->B`; `x:K->B`; `nu:K->num`; `tt:K->bool`]
    DERIVATION_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ring_module; GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
  REWRITE_TAC[RING_OF_NUM; RING_PRODUCT] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [DERIVATION_RING_MODULE]) THEN
  ASM_SIMP_TAC[]);;

let DERIVATION_RING_MODULE_SUM = prove
 (`!k s (h:A->B) D (f:K->B) t.
        derivation (k,s) h (ring_module s) D /\ FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier s)
        ==> D(ring_sum s t f) = ring_sum s t (\i. D(f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP DERIVATION_SUM th) THEN MP_TAC th) THEN
  SIMP_TAC[ring_module; GROUP_SUM_RING_ADDITIVE_GROUP]);;

let DERIVATION_RING_SUM_SMUL = prove
 (`!k s (h:A->B) D (c:L->A) (y:L->B) E.
        ring_homomorphism(k,s) h /\ derivation (k,s) h (ring_module s) D /\
        FINITE E /\
        (!i. i IN E ==> c i IN ring_carrier k /\ y i IN ring_carrier s)
        ==> D(ring_sum s E (\i. ring_mul s (h(c i)) (y i))) =
            ring_sum s E (\i. ring_mul s (h(c i)) (D(y i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
  REWRITE_TAC[RING_MODULE; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> concl th = `ring_homomorphism(k:A ring,s:B ring) h`)) THEN
  SPEC_TAC(`E:L->bool`,`E:L->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUM; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM; RING_MUL_RZERO; RING_ADD_RZERO]);;

let DERIVATION_ITER_POW_MUL = prove
 (`!k s (h:A->B) D x.
        derivation (k,s) h (ring_module s) D /\ x IN ring_carrier s
        ==> !n m b. b IN ring_carrier s
                    ==> ?c. c IN ring_carrier s /\
                            ITER n D (ring_mul s (ring_pow s x (m + n)) b) =
                            ring_mul s (ring_pow s x m) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`]
    DERIVATION_RING_MODULE_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [DERIVATION_RING_MODULE]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `b:B`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s /\ (D:B->B) b IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_mul s (ring_pow s x (m + SUC n)) b) =
    ring_mul s (ring_pow s x (m + n))
     (ring_add s (ring_mul s x (D b))
                 (ring_mul s (ring_of_num s (SUC(m + n)))
                  (ring_mul s b (D x))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `ring_pow s (x:B) (m + n) IN ring_carrier s` MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num s (SUC(m + n)):B IN ring_carrier s` MP_TAC THENL
     [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `(D:B->B) b IN ring_carrier s` THEN
    UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
    UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
    UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
    SPEC_TAC(`ring_of_num s (SUC(m + n)):B`,`N:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) (m + n)`,`X:B`) THEN
    SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN SPEC_TAC(`(D:B->B) b`,`Db:B`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `ring_add s (ring_mul s x ((D:B->B) b))
               (ring_mul s (ring_of_num s (SUC(m + n)))
                (ring_mul s b (D x)))`]) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ITER_ALT]);;

let DERIVATION_ITER_POW_LEADING = prove
 (`!k s (h:A->B) D x.
        derivation (k,s) h (ring_module s) D /\ x IN ring_carrier s
        ==> !n b. b IN ring_carrier s
                  ==> ?c. c IN ring_carrier s /\
                          ITER n D (ring_mul s (ring_pow s x n) b) =
                          ring_add s
                           (ring_mul s (ring_of_num s (FACT n))
                                       (ring_mul s (ring_pow s (D x) n) b))
                           (ring_mul s x c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`]
    DERIVATION_RING_MODULE_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_ITER_POW_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`]
    DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [DERIVATION_RING_MODULE]) THEN
  SUBGOAL_THEN `(D:B->B) x IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; ring_pow; FACT; RING_OF_NUM_1] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `ring_0 s:B` THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LID; RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(D:B->B) b IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul s (ring_pow s x (1 + n)) ((D:B->B) b) IN ring_carrier s /\
    ring_mul s (ring_pow s x n) (ring_mul s ((D:B->B) x) b) IN
    ring_carrier s /\
    ring_mul s ((D:B->B) x) b IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_mul s (ring_pow s x (SUC n)) b) =
    ring_add s (ring_mul s (ring_pow s x (1 + n)) (D b))
               (ring_mul s (ring_of_num s (SUC n))
                           (ring_mul s (ring_pow s x n) (ring_mul s (D x) b)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[ARITH_RULE `1 + n = SUC n`] THEN
    SUBGOAL_THEN `ring_pow s (x:B) (SUC n) IN ring_carrier s /\
                  ring_pow s (x:B) n IN ring_carrier s /\
                  ring_of_num s (SUC n):B IN ring_carrier s`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `(D:B->B) b IN ring_carrier s` THEN
    UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
    UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
    SPEC_TAC(`ring_of_num s (SUC n):B`,`N:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) n`,`X:B`) THEN
    SPEC_TAC(`ring_pow s (x:B) (SUC n)`,`X1:B`) THEN
    SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN SPEC_TAC(`(D:B->B) b`,`Db:B`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ITER_ALT] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul s ((D:B->B) x) b`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `1`; `(D:B->B) b`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c1:B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_add s c1 (ring_mul s (ring_of_num s (SUC n)) c2):B` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_POW_1] THEN
  REWRITE_TAC[FACT; RING_OF_NUM_MUL; ring_pow] THEN
  SUBGOAL_THEN `ring_pow s ((D:B->B) x) n IN ring_carrier s /\
                ring_of_num s (SUC n):B IN ring_carrier s /\
                ring_of_num s (FACT n):B IN ring_carrier s`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `(c1:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(c2:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(D:B->B) x IN ring_carrier s` THEN
  UNDISCH_TAC `(b:B) IN ring_carrier s` THEN
  UNDISCH_TAC `(x:B) IN ring_carrier s` THEN
  SPEC_TAC(`ring_of_num s (FACT n):B`,`Ff:B`) THEN
  SPEC_TAC(`ring_of_num s (SUC n):B`,`N:B`) THEN
  SPEC_TAC(`ring_pow s ((D:B->B) x) n`,`Y:B`) THEN
  SPEC_TAC(`(D:B->B) x`,`Dx:B`) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Change of the base, of the ring and of the module. For a ring             *)
(* homomorphism f: s -> s', a derivation D of s' gives the derivation D o f  *)
(* of s into the same module, seen through f. For r -> s -> t (h, then g) an *)
(* s-derivation of t is an r-derivation for g o h that kills the image of s, *)
(* and conversely. Derivations depend on the base only through the image of  *)
(* r in s, and on the module only through its group and the action of the    *)
(* carrier of s. A derivation that kills the kernel of an epimorphism from s *)
(* onto t descends to t; in particular one that kills an ideal j descends to *)
(* the quotient ring s/j. If an ideal kills the module, the values of a      *)
(* derivation on the ideal and on a set that generates it have the same      *)
(* span. The elements on which two derivations into M agree form a subring   *)
(* of s, and a subfield if s is a field.                                     *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_RESTRICT = prove
 (`!r s s' (h:A->B) (f:B->D) (M:C group#(D->C->C)) D.
        ring_homomorphism(s,s') f /\ derivation (r,s') (f o h) M D
        ==> derivation (r,s) h (restrict_scalars f M) (D o f)`,
  REWRITE_TAC[derivation; ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM;
              RESTRICT_SCALARS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let DERIVATION_ALGEBRA_TOWER = prove
 (`!r s t (h:A->B) (g:B->C) (M:D group#(C->D->D)) D.
        IMAGE h (ring_carrier r) SUBSET ring_carrier s
        ==> (derivation (s,t) g M D <=>
             derivation (r,t) (g o h) M D /\
             !y. y IN ring_carrier s ==> D(g y) = group_id(FST M))`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  SMT_TAC[]);;

let DERIVATION_BASE_SUBSET = prove
 (`!r r' s (h:A->B) (h':R->B) (M:C group#(B->C->C)) D.
        IMAGE h (ring_carrier r) SUBSET IMAGE h' (ring_carrier r') /\
        derivation (r',s) h' M D
        ==> derivation (r,s) h M D`,
  REWRITE_TAC[derivation; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;

let DERIVATION_BASE_IMAGE = prove
 (`!r r' s (h:A->B) (h':R->B) (M:C group#(B->C->C)) D.
        IMAGE h (ring_carrier r) = IMAGE h' (ring_carrier r')
        ==> (derivation (r,s) h M D <=> derivation (r',s) h' M D)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] DERIVATION_BASE_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

let DERIVATION_ACTION_EQ = prove
 (`!r s (h:A->B) G (e:B->C->C) e' D.
        (!a x. a IN ring_carrier s /\ x IN group_carrier G ==> e' a x = e a x)
        ==> (derivation (r,s) h (G,e') D <=> derivation (r,s) h (G,e) D)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[derivation; FST; SND] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* A derivation D of s into a module M over t, a module over s through an    *)
(* epimorphism g: s -> t, that kills the kernel of g descends: D is D' o g   *)
(* on s for a derivation D' of t into M, over any base map k that agrees     *)
(* with g o h on r.                                                          *)
let DERIVATION_EPIMORPHISM_DESCENT = prove
 (`!r s t (h:A->B) (g:B->C) k (M:D group#(C->D->D)) D.
        ring_homomorphism(r,s) h /\ ring_epimorphism(s,t) g /\
        (!a. a IN ring_carrier r ==> k a = g(h a)) /\
        derivation (r,s) h (restrict_scalars g M) D /\
        (!x. x IN ring_kernel (s,t) g ==> D x = group_id(FST M))
        ==> ?D'. derivation (r,t) k M D' /\
                 !x. x IN ring_carrier s ==> D'(g x) = D x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    MATCH_MP DERIVATION_SUB) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    GEN_REWRITE_RULE I [derivation]) THEN
  SUBGOAL_THEN `?D'. !x. x IN ring_carrier s ==> (D:B->D) x = D'((g:B->C) x)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM FUNCTION_FACTORS_LEFT_GEN] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`FST(M:D group#(C->D->D))`; `(D:B->D) x`; `(D:B->D) y`]
      GROUP_DIV_EQ_ID) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[IN_RING_KERNEL_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D':C->D` THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN ASM_SIMP_TAC[derivation] THEN
  UNDISCH_THEN `IMAGE (g:B->C) (ring_carrier s) = ring_carrier t`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let gh = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM th in
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD gh);
                 GSYM(MATCH_MP RING_HOMOMORPHISM_MUL gh);
                 RING_ADD; RING_MUL]) THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* A derivation D of s into a module M over s/j, a module over s through the *)
(* coset map, that kills j descends: ring_quotient_lift s j D is a           *)
(* derivation of s/j into M, and it takes the coset of x to D x.             *)
let DERIVATION_QUOTIENT_DESCENT = prove
 (`!r s (h:A->B) j (M:C group#((B->bool)->C->C)) D.
        ring_homomorphism(r,s) h /\ ring_ideal s j /\
        derivation (r,s) h (restrict_scalars (ring_coset s j) M) D /\
        (!x. x IN j ==> D x = group_id(FST M))
        ==> (!x. x IN ring_carrier s
                 ==> ring_quotient_lift s j D (ring_coset s j x) = D x) /\
            derivation (r,quotient_ring s j) (ring_coset s j o h) M
                       (ring_quotient_lift s j D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    MATCH_MP DERIVATION_SUB) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    GEN_REWRITE_RULE I [derivation]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_quotient_lift s j (D:B->C) (ring_coset s j x) = D x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_QUOTIENT_LIFT_RING_COSET THEN
    ASM_MESON_TAC[GROUP_DIV_EQ_ID];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[derivation; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC; IMP_CONJ;
               RIGHT_FORALL_IMP_THM; QUOTIENT_RING_ADD; QUOTIENT_RING_MUL;
               RING_ADD; RING_MUL] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]);;

(* If the ideal generated by a set b kills an s-module M, the values of a    *)
(* derivation D into M on that ideal span the same submodule as its values   *)
(* on b: D(a x) = a D x + x D a, and x D a is zero for x in the ideal.       *)
let MODULE_SPAN_DERIVATION_IDEAL_GENERATED = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D b.
        module s M /\ derivation (r,s) h M D /\
        (!a x. a IN ideal_generated s b /\ x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M))
        ==> module_span s M {D x | x | x IN ideal_generated s b} =
            module_span s M {D x | x | x IN b /\ x IN ring_carrier s}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN ideal_generated s b ==> x IN ring_carrier s`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; IDEAL_GENERATED_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[IDEAL_GENERATED_INC_GEN]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ABBREV_TAC `n = module_span s (M:C group#(B->C->C))
                   {D x | x | x IN b /\ x IN ring_carrier s}` THEN
  SUBGOAL_THEN
   `submodule s (M:C group#(B->C->C)) n /\
    !x. x IN b /\ x IN ring_carrier s ==> (D:B->C) x IN n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    CONJ_TAC THENL [DERIVATION_ASM_SIMP_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated s b SUBSET
    {x | x IN ideal_generated s b /\ (D:B->C) x IN n}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  GEN_REWRITE_TAC LAND_CONV [IDEAL_GENERATED_RESTRICT] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    ASM_MESON_TAC[IDEAL_GENERATED_INC_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `ideal_generated s b:B->bool`] ring_ideal) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (MODULE_VAR_RULE SUBMODULE_CLOSED)
   (ASSUME `submodule s (M:C group#(B->C->C)) n`)) THEN STRIP_TAC THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN DERIVATION_ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[] THEN
  DERIVATION_ASM_SIMP_TAC[]);;

let SUBRING_OF_DERIVATION_EQUALITIES = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        module s M /\ derivation (r,s) h M D /\ derivation (r,s) h M D'
        ==> {x | x IN ring_carrier s /\ D x = D' x} subring_of s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`] DERIVATION_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D':B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  DERIVATION_ASM_SIMP_TAC[]);;

let SUBFIELD_OF_DERIVATION_EQUALITIES = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D D'.
        field s /\ module s M /\
        derivation (r,s) h M D /\ derivation (r,s) h M D'
        ==> {x | x IN ring_carrier s /\ D x = D' x} subfield_of s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_DERIVATION_EQUALITIES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `M:C group#(B->C->C)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_INV] THEN
  ASM_CASES_TAC `x = ring_0 s:B` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[RING_INV_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s (x:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`; `x:B`] DERIVATION_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D':B->C`; `x:B`] DERIVATION_INV) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trivial extension s * M of a ring s by an s-module M: the pairs       *)
(* (x,m), added componentwise, with (x,m) (y,n) = (x y,x n + y m). The       *)
(* projection to s and x |-> (x,0) are ring homomorphisms; the kernel of the *)
(* projection is {0} x M, and the product of two of its elements is zero.    *)
(* (x,m) is a unit iff x is, with inverse (1/x,-(1/x)^2 m). The derivations  *)
(* of s into M are the sections of the projection: a ring homomorphism f     *)
(* from s to s * M with FST o f the identity, such that SND o f kills the    *)
(* image of r, is x |-> (x,D x) for the r-derivation D = SND o f; and a      *)
(* derivation D of s into an s'-module M through f: s -> s' gives the ring   *)
(* homomorphism x |-> (f x,D x) from s to s' * M.                            *)
(* ------------------------------------------------------------------------- *)

let trivial_extension_ring = new_definition
 `trivial_extension_ring (s:B ring) (M:C group#(B->C->C)) =
        ring(ring_carrier s CROSS group_carrier(FST M),
             (ring_0 s,group_id(FST M)),
             (ring_1 s,group_id(FST M)),
             (\p. ring_neg s (FST p),group_inv (FST M) (SND p)),
             (\p q. ring_add s (FST p) (FST q),
                    group_mul (FST M) (SND p) (SND q)),
             (\p q. ring_mul s (FST p) (FST q),
                    group_mul (FST M) (SND M (FST p) (SND q))
                                      (SND M (FST q) (SND p))))`;;

let TRIVIAL_EXTENSION_RING = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_carrier(trivial_extension_ring s M) =
            ring_carrier s CROSS group_carrier(FST M) /\
            ring_0(trivial_extension_ring s M) = (ring_0 s,group_id(FST M)) /\
            ring_1(trivial_extension_ring s M) = (ring_1 s,group_id(FST M)) /\
            ring_neg(trivial_extension_ring s M) =
            (\p. ring_neg s (FST p),group_inv (FST M) (SND p)) /\
            ring_add(trivial_extension_ring s M) =
            (\p q. ring_add s (FST p) (FST q),
                   group_mul (FST M) (SND p) (SND q)) /\
            ring_mul(trivial_extension_ring s M) =
            (\p q. ring_mul s (FST p) (FST q),
                   group_mul (FST M) (SND M (FST p) (SND q))
                                     (SND M (FST q) (SND p)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl trivial_extension_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM trivial_extension_ring] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
    MODULE_NORM_TAC[RING_ADD_LDISTRIB; RING_ADD_LZERO; RING_ADD_LNEG;
                    RING_MUL_LID; RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                    RING_MUL_AC; RING_ADD_AC];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]]);;

let TRIVIAL_EXTENSION_RING_MODULE = prove
 (`!s:B ring.
        ring_carrier(trivial_extension_ring s (ring_module s)) =
        ring_carrier s CROSS ring_carrier s /\
        ring_0(trivial_extension_ring s (ring_module s)) =
          (ring_0 s,ring_0 s) /\
        ring_1(trivial_extension_ring s (ring_module s)) =
          (ring_1 s,ring_0 s) /\
        ring_add(trivial_extension_ring s (ring_module s)) =
        (\p q. ring_add s (FST p) (FST q),ring_add s (SND p) (SND q)) /\
        ring_mul(trivial_extension_ring s (ring_module s)) =
        (\p q. ring_mul s (FST p) (FST q),
               ring_add s (ring_mul s (FST p) (SND q))
                          (ring_mul s (FST q) (SND p)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_module s:B group#(B->B->B)`]
    TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

let TRIVIAL_EXTENSION_RING_MODULE_NEG = prove
 (`!s:B ring.
        ring_neg(trivial_extension_ring s (ring_module s)) =
        (\p. ring_neg s (FST p),ring_neg s (SND p))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_module s:B group#(B->B->B)`]
    TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE; RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

let RING_ADDITIVE_GROUP_TRIVIAL_EXTENSION = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_additive_group (trivial_extension_ring s M) =
            prod_group (ring_additive_group s) (FST M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PROD_GROUP] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST = prove
 (`!s (M:C group#(B->C->C)).
        module s M ==> ring_homomorphism(trivial_extension_ring s M,s) FST`,
  SIMP_TAC[ring_homomorphism; TRIVIAL_EXTENSION_RING; SUBSET; FORALL_IN_IMAGE;
           FORALL_PAIR_THM; IN_CROSS; FST]);;

let RING_KERNEL_TRIVIAL_EXTENSION_FST = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_kernel (trivial_extension_ring s M,s) FST =
            {ring_0 s} CROSS group_carrier(FST M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[ring_kernel; MATCH_MP TRIVIAL_EXTENSION_RING th]) THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[RING_0]);;

let RING_MUL_TRIVIAL_EXTENSION_KERNEL = prove
 (`!s (M:C group#(B->C->C)) p q.
        module s M /\
        p IN ring_kernel (trivial_extension_ring s M,s) FST /\
        q IN ring_kernel (trivial_extension_ring s M,s) FST
        ==> ring_mul (trivial_extension_ring s M) p q =
            ring_0 (trivial_extension_ring s M)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_KERNEL_TRIVIAL_EXTENSION_FST; TRIVIAL_EXTENSION_RING] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  MODULE_ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION = prove
 (`!s (M:C group#(B->C->C)).
        module s M
        ==> ring_homomorphism(s,trivial_extension_ring s M)
                             (\x. x,group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; TRIVIAL_EXTENSION_RING; SUBSET;
               FORALL_IN_IMAGE; IN_CROSS; FST; SND] THEN
  MODULE_NORM_TAC[GROUP_INV_ID; RING_NEG; RING_ADD; RING_MUL]);;

let RING_UNIT_TRIVIAL_EXTENSION = prove
 (`!s (M:C group#(B->C->C)) x m.
        module s M /\ x IN ring_carrier s /\ m IN group_carrier(FST M)
        ==> (ring_unit (trivial_extension_ring s M) (x,m) <=> ring_unit s x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B ring`; `G:C group`; `e:B->C->C`; `x:B`; `m:C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  ASM_REWRITE_TAC[ring_unit; EXISTS_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
  EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w. w IN group_carrier G ==> (e:B->C->C) x (e y w) = w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`; `w:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`y:B`; `group_inv G ((e:B->C->C) y (e y m))`] THEN
  MODULE_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]);;

let RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        module s M /\
        ring_homomorphism(s,trivial_extension_ring s M) f /\
        (!x. x IN ring_carrier s ==> FST(f x) = x) /\
        (!a. a IN ring_carrier r ==> SND(f(h a)) = group_id(FST M))
        ==> derivation (r,s) h M (SND o f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TRIVIAL_EXTENSION_RING th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS_FST_SND] THEN STRIP_TAC THEN
  REWRITE_TAC[derivation; o_THM] THEN ASM_SIMP_TAC[]);;

let RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION = prove
 (`!r s s' (h:A->B) (f:B->D) (M:C group#(D->C->C)) D.
        ring_homomorphism(s,s') f /\ module s' M /\
        derivation (r,s) h (restrict_scalars f M) D
        ==> ring_homomorphism(s,trivial_extension_ring s' M) (\x. f x,D x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIVIAL_EXTENSION_RING) THEN
  SUBGOAL_THEN `module s (restrict_scalars (f:B->D) (M:C group#(D->C->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `s':D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `restrict_scalars (f:B->D) (M:C group#(D->C->C))`;
                 `D:B->C`] DERIVATION_1) THEN
  ASM_REWRITE_TAC[RESTRICT_SCALARS] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> rand(concl th) = `f:B->D`)) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_CROSS;
                  PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DERIVATION_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Derivations of polynomial rings, of localizations and of tensor products  *)
(* of algebras. The r-derivations of r[X_v | v IN s] into a module are       *)
(* determined by their values on the variables, which can be anything        *)
(* (POLY_RING_DERIVATION_EXISTS, below, after the gradient). The derivations *)
(* of a localization S^-1 s into an S^-1 s-module M are determined by their  *)
(* values on the a/1, and every derivation D of s into M (an s-module        *)
(* through a |-> a/1) extends: the homomorphism a |-> (a/1,D a) from s to    *)
(* S^-1 s * M sends S to units, so it factors through S^-1 s.                *)
(* ------------------------------------------------------------------------- *)

let DERIVATIONS_EQ_FROM_POLY_RING = prove
 (`!r (s:V->bool) (M:C group#(((V->num)->A)->C->C)) D D'.
        derivation (r,poly_ring r s) (poly_const r) M D /\
        derivation (r,poly_ring r s) (poly_const r) M D' /\
        (!v. v IN s ==> D(poly_var r v) = D'(poly_var r v))
        ==> !p. p IN ring_carrier(poly_ring r s) ==> D p = D' p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `\p. p IN ring_carrier(poly_ring r (s:V->bool)) /\
                      (D:((V->num)->A)->C) p = D' p`] POLY_RING_INDUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN
    DERIVATION_ASM_SIMP_TAC[POLY_CONST; POLY_VAR; RING_ADD; RING_MUL];
    SIMP_TAC[]]);;

let DERIVATIONS_EQ_FROM_RING_LOCALIZATION = prove
 (`!r s S (h:A->(B#B)->bool) (M:C group#(((B#B)->bool)->C->C)) D D'.
        ring_multsys s S /\ module (ring_localization s S) M /\
        derivation (r,ring_localization s S) h M D /\
        derivation (r,ring_localization s S) h M D' /\
        (!a. a IN ring_carrier s
             ==> D(ring_fractionate s S a) = D'(ring_fractionate s S a))
        ==> !z. z IN ring_carrier(ring_localization s S) ==> D z = D' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_LOCALIZATION_CARRIER th]) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; ring_div] THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (ring_localization s S) (ring_fractionate s S (b:B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_fractionate] THEN MATCH_MP_TAC RING_UNIT_LOCALEQUIV THEN
    ASM_MESON_TAC[ring_multsys];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization s (S:B->bool)`;
                 `h:A->(B#B)->bool`; `M:C group#(((B#B)->bool)->C->C)`;
                 `D:((B#B)->bool)->C`; `ring_fractionate s S (b:B)`]
    DERIVATION_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization s (S:B->bool)`;
                 `h:A->(B#B)->bool`; `M:C group#(((B#B)->bool)->C->C)`;
                 `D':((B#B)->bool)->C`; `ring_fractionate s S (b:B)`]
    DERIVATION_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  DERIVATION_ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_INV]);;

let RING_LOCALIZATION_DERIVATION_EXISTS = prove
 (`!r s (h:A->B) S (M:C group#(((B#B)->bool)->C->C)) D.
        ring_homomorphism(r,s) h /\ ring_multsys s S /\
        module (ring_localization s S) M /\
        derivation (r,s) h (restrict_scalars (ring_fractionate s S) M) D
        ==> ?D'. derivation (r,ring_localization s S)
                            (ring_fractionate s S o h) M D' /\
                 !a. a IN ring_carrier s
                     ==> D'(ring_fractionate s S a) = D a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `ring_localization s (S:B->bool)`; `h:A->B`;
    `ring_fractionate s (S:B->bool)`; `M:C group#(((B#B)->bool)->C->C)`;
    `D:B->C`] RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `S:B->bool`;
    `trivial_extension_ring (ring_localization s S)
                            (M:C group#(((B#B)->bool)->C->C))`;
    `\a:B. ring_fractionate s S a,(D:B->C) a`]
   RING_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_UNIT_TRIVIAL_EXTENSION o
      snd) THEN
    DERIVATION_ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ring_fractionate] THEN
    MATCH_MP_TAC RING_UNIT_LOCALEQUIV THEN ASM_SMT_TAC[ring_multsys];
    DISCH_THEN(X_CHOOSE_THEN `f:((B#B)->bool)->((B#B)->bool)#C`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ring_localization s S)
        ==> FST((f:((B#B)->bool)->((B#B)->bool)#C) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`s:B ring`; `S:B->bool`; `ring_localization s (S:B->bool)`;
      `FST o (f:((B#B)->bool)->((B#B)->bool)#C)`;
      `I:((B#B)->bool)->((B#B)->bool)`]
     RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `trivial_extension_ring (ring_localization s S)
                 (M:C group#(((B#B)->bool)->C->C))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST];
    ALL_TAC] THEN
  EXISTS_TAC `SND o (f:((B#B)->bool)->((B#B)->bool)#C)` THEN
  ASM_SIMP_TAC[o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
  ASM_SIMP_TAC[o_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DERIVATION_ASM_SIMP_TAC[]);;

(* The same for s (x)_r r' as an r'-algebra: an r-derivation E of s into a   *)
(* module M over s (x)_r r' extends to an r'-derivation D of s (x)_r r' with *)
(* D(x (x) 1) = E x, by the coproduct property of the tensor ring applied to *)
(* the trivial extension, and the r'-derivations of s (x)_r r' are           *)
(* determined by their values on the x (x) 1.                                *)
let TENSOR_RING_DERIVATION_EXISTS = prove
 (`!r s r' (h:A->B) (k:A->C) (M:D group#(((B#C->A)->bool)->D->D)) E.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,r') k /\
        module (tensor_ring (r,s,r') (h,k)) M /\
        derivation (r,s) h
         (restrict_scalars (tensor_ring_inl (r,s,r') (h,k)) M) E
        ==> ?D. derivation (r',tensor_ring (r,s,r') (h,k))
                           (tensor_ring_inr (r,s,r') (h,k)) M D /\
                !x. x IN ring_carrier s
                    ==> D(tensor_ring_inl (r,s,r') (h,k) x) = E x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r':C ring`;
    `trivial_extension_ring (tensor_ring (r,s,r') (h:A->B,k:A->C))
                            (M:D group#(((B#C->A)->bool)->D->D))`;
    `h:A->B`; `k:A->C`;
    `\c. tensor_ring_inl (r,s,r') (h:A->B,k:A->C) (h c),
         group_id(FST(M:D group#(((B#C->A)->bool)->D->D)))`;
    `\x. tensor_ring_inl (r,s,r') (h:A->B,k:A->C) x,(E:B->D) x`;
    `(\z. z,group_id(FST(M:D group#(((B#C->A)->bool)->D->D)))) o
     tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`]
   TENSOR_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM; PAIR_EQ] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_INL_INR] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[ETA_AX];
      FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
        MATCH_MP DERIVATION_ALGEBRA_MAP);
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (r,s,r') (h:A->B,k:A->C)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B#C->A)->bool)->((B#C->A)->bool)#D`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C))
        ==> FST((q:((B#C->A)->bool)->((B#C->A)->bool)#D) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `r':C ring`;
      `tensor_ring (r,s,r') (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
      `FST o (q:((B#C->A)->bool)->((B#C->A)->bool)#D)`;
      `I:((B#C->A)->bool)->((B#C->A)->bool)`]
     RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    ASM_SIMP_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `trivial_extension_ring (tensor_ring (r,s,r') (h:A->B,k:A->C))
                             (M:D group#(((B#C->A)->bool)->D->D))` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST];
    ALL_TAC] THEN
  EXISTS_TAC `SND o (q:((B#C->A)->bool)->((B#C->A)->bool)#D)` THEN
  ASM_SIMP_TAC[o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
  ASM_SIMP_TAC[o_THM]);;

let DERIVATIONS_EQ_FROM_TENSOR_RING = prove
 (`!r s r' (h:A->B) (k:A->C) (M:D group#(((B#C->A)->bool)->D->D)) D D'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,r') k /\
        module (tensor_ring (r,s,r') (h,k)) M /\
        derivation (r',tensor_ring (r,s,r') (h,k))
                   (tensor_ring_inr (r,s,r') (h,k)) M D /\
        derivation (r',tensor_ring (r,s,r') (h,k))
                   (tensor_ring_inr (r,s,r') (h,k)) M D' /\
        (!x. x IN ring_carrier s
             ==> D(tensor_ring_inl (r,s,r') (h,k) x) =
                 D'(tensor_ring_inl (r,s,r') (h,k) x))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,r') (h,k)) ==> D z = D' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`tensor_ring (r,s,r') (h:A->B,k:A->C)`;
    `{z | z IN ring_carrier(tensor_ring (r,s,r') (h:A->B,k:A->C)) /\
          (D:((B#C->A)->bool)->D) z = D' z}`;
    `IMAGE (tensor_ring_inl (r,s,r') (h:A->B,k:A->C)) (ring_carrier s) UNION
     IMAGE (tensor_ring_inr (r,s,r') (h:A->B,k:A->C)) (ring_carrier r')`]
   SUBRING_GENERATED_MINIMAL) THEN
  ASM_SIMP_TAC[TENSOR_RING_SUBRING_GENERATED] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[SUBSET; IN_ELIM_THM]] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_ALGEBRA_MAP)) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`r':C ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
      `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`;
      `M:D group#(((B#C->A)->bool)->D->D)`; `D:((B#C->A)->bool)->D`;
      `D':((B#C->A)->bool)->D`] SUBRING_OF_DERIVATION_EQUALITIES) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of power series and polynomials. powser_pderiv r v    *)
(* (Library/ringtheory.ml) is an r-derivation of the power series ring       *)
(* r[[X_s]] into itself and of the polynomial ring r[X_s] into itself; on    *)
(* r[X_s] it is the r-derivation with X_v |-> 1 and X_w |-> 0 for w <> v,    *)
(* and the only one (POLY_RING_DERIVATION_EQ_PDERIV).                        *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_POWSER_PDERIV = prove
 (`!(r:A ring) (s:V->bool) v.
        derivation (r,powser_ring r s) (poly_const r)
                   (ring_module(powser_ring r s)) (powser_pderiv r v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DERIVATION_RING_MODULE; POWSER_PDERIV_IN_CARRIER] THEN
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; POWSER_PDERIV_CONST] THEN
  SIMP_TAC[POWSER_PDERIV_ADD; POWSER_PDERIV_MUL] THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_ADD_SYM o lhand o snd) THEN
  ASM_SIMP_TAC[RING_POWERSERIES_MUL; RING_POWERSERIES_POWSER_PDERIV] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_MUL_SYM THEN
  ASM_SIMP_TAC[RING_POWERSERIES_POWSER_PDERIV]);;

let DERIVATION_POLY_PDERIV = prove
 (`!(r:A ring) (s:V->bool) v.
        derivation (r,poly_ring r s) (poly_const r)
                   (ring_module(poly_ring r s)) (powser_pderiv r v)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `v:V`] DERIVATION_POWSER_PDERIV) THEN
  REWRITE_TAC[DERIVATION_RING_MODULE; POWSER_PDERIV_IN_CARRIER;
              POLY_PDERIV_IN_CARRIER] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING; CONJUNCT2 POLY_RING] THEN
  SIMP_TAC[POLY_IN_POWSER_RING]);;

let POLY_RING_DERIVATION_EQ_PDERIV = prove
 (`!(r:A ring) (s:V->bool) v D p.
        derivation (r,poly_ring r s) (poly_const r)
                   (ring_module(poly_ring r s)) D /\
        (!u. u IN s
             ==> D(poly_var r u) = if u = v then poly_1 r else poly_0 r) /\
        p IN ring_carrier(poly_ring r s)
        ==> D p = powser_pderiv r v p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:V->bool`; `ring_module(poly_ring (r:A ring) (s:V->bool))`;
    `D:((V->num)->A)->(V->num)->A`; `powser_pderiv (r:A ring) (v:V)`]
   DERIVATIONS_EQ_FROM_POLY_RING) THEN
  ASM_SIMP_TAC[DERIVATION_POLY_PDERIV; POWSER_PDERIV_VAR]);;

(* The gradient. For a ring homomorphism f from r[X_s] to t, the map         *)
(* p |-> (f(partial p/partial X_v))_v is an r-derivation of r[X_s] into the  *)
(* free t-module on s, a module over r[X_s] through f, and it takes X_v to   *)
(* the basis vector e_v. The family has finite support, since p involves     *)
(* finitely many variables.                                                  *)
let DERIVATION_POLY_PARTIALS = prove
 (`!r (s:V->bool) t (f:((V->num)->A)->B).
        ring_homomorphism(poly_ring r s,t) f
        ==> derivation (r,poly_ring r s) (poly_const r)
             (restrict_scalars f (free_module t s))
             (\p. free_module_map s f (\v. powser_pderiv r v p)) /\
            !v. free_module_map s f (\w. powser_pderiv r w (poly_var r v)) =
                free_module_basis t s v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[free_module_map; o_DEF] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[POLY_RING] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION;
                POWSER_PDERIV_VAR] THEN
    MAP_EVERY X_GEN_TAC [`v:V`; `w:V`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `w:V = v` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] DERIVATION_POLY_PDERIV) THEN
  REWRITE_TAC[DERIVATION_RING_MODULE; FORALL_AND_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[derivation; RESTRICT_SCALARS; FREE_MODULE_ALT; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
      `poly_vars r (p:(V->num)->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_POLY_VARS THEN EXISTS_TAC `s:V->bool` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION]] THEN
    X_GEN_TAC `v:V` THEN ASM_CASES_TAC `(v:V) IN s` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    ASM_SIMP_TAC[POWSER_PDERIV_NOT_IN_VARS];
    SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
    SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[]]);;

(* So the r-derivations of r[X_s] into a module take any given values on the *)
(* variables: the gradient into the free module on s, followed by the linear *)
(* map that sends e_v to m v.                                                *)
let POLY_RING_DERIVATION_EXISTS = prove
 (`!r (s:V->bool) (M:C group#(((V->num)->A)->C->C)) (m:V->C).
        module (poly_ring r s) M /\
        (!v. v IN s ==> m v IN group_carrier(FST M))
        ==> ?D. derivation (r,poly_ring r s) (poly_const r) M D /\
                !v. v IN s ==> D(poly_var r v) = m v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
    `M:C group#(((V->num)->A)->C->C)`; `m:V->C`]
   (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(V->(V->num)->A)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `poly_ring (r:A ring) (s:V->bool)`;
                 `I:((V->num)->A)->((V->num)->A)`]
    DERIVATION_POLY_PARTIALS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; RESTRICT_SCALARS_ID] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(L:(V->(V->num)->A)->C) o
    (\p. free_module_map s I (\v. powser_pderiv (r:A ring) v p))` THEN
  ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
  EXISTS_TAC `free_module (poly_ring (r:A ring) (s:V->bool)) s` THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule. For a derivation D into any module and a polynomial p     *)
(* over r in the variables t, D(p(x)) is the sum over v IN t of              *)
(* (partial p/partial X_v)(x) D(x_v); the set t need not be finite, since    *)
(* only the variables of p contribute. The derivation p |-> D(p(x)) of       *)
(* r[X_t] is the gradient of DERIVATION_POLY_PARTIALS followed by the linear *)
(* map of the free module on t that sends e_v to D(x_v), since the two agree *)
(* on the variables. For a polynomial p in one variable, D(p(x)) = p'(x) Dx. *)
(* ------------------------------------------------------------------------- *)

let DERIVATION_POLY_EXTEND = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D (x:V->B) t p.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D /\
        (!v. v IN t ==> x v IN ring_carrier s) /\
        p IN ring_carrier(poly_ring r t)
        ==> D(poly_extend (r,s) h x p) =
            group_sum (FST M) t
             (\v. SND M (poly_extend (r,s) h x (powser_pderiv r v p))
                        (D(x v)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f = poly_extend (r,s) (h:A->B) (x:V->B)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (t:V->bool),s) (f:((V->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
  MP_TAC(ISPECL [`s:B ring`; `t:V->bool`; `M:C group#(B->C->C)`;
                 `\v. (D:B->C)((x:V->B) v)`]
    (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(V->B)->C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:V->bool`; `s:B ring`; `f:((V->num)->A)->B`]
    DERIVATION_POLY_PARTIALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "grad") ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:V->bool`;
    `restrict_scalars (f:((V->num)->A)->B) (M:C group#(B->C->C))`;
    `(D:B->C) o (f:((V->num)->A)->B)`;
    `(L:(V->B)->C) o
     (\p. free_module_map t (f:((V->num)->A)->B)
                          (\v. powser_pderiv r v p))`]
   DERIVATIONS_EQ_FROM_POLY_RING) THEN
  ASM_SIMP_TAC[o_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DERIVATION_RESTRICT THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] DERIVATION_BASE_SUBSET) THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN EXPAND_TAC "f" THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; FUN_IN_IMAGE];
      MATCH_MP_TAC DERIVATION_COMPOSE THEN
      EXISTS_TAC `restrict_scalars (f:((V->num)->A)->B)
                                   (free_module (s:B ring) (t:V->bool))` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN;
        MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN] THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[MODULE_FREE_MODULE];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN EXPAND_TAC "f" THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR]];
    DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `t:V->bool`; `M:C group#(B->C->C)`; `L:(V->B)->C`;
    `free_module_map t (f:((V->num)->A)->B) (\v. powser_pderiv r v p)`]
   (MODULE_VAR_RULE MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REMOVE_THEN "grad" (MP_TAC o SPEC `p:(V->num)->A` o
      MATCH_MP DERIVATION_IN_CARRIER) THEN
    ASM_REWRITE_TAC[RESTRICT_SCALARS];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[free_module_map; RESTRICTION; o_THM]);;

let DERIVATION_POLY_EXTEND_UNIVARIATE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D x p.
        ring_homomorphism(r,s) h /\ module s M /\ derivation (r,s) h M D /\
        x IN ring_carrier s /\ p IN ring_carrier(poly_ring r (:1))
        ==> D(poly_extend (r,s) h (\v. x) p) =
            SND M (poly_extend (r,s) h (\v. x) (poly_deriv r p)) (D x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`; `\v:1. (x:B)`; `(:1)`; `p:(1->num)->A`]
    DERIVATION_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[UNIV_1; GROUP_SUM_SING; POWSER_PDERIV_UNIVARIATE] THEN
  DISCH_THEN SUBST1_TAC THEN
  DERIVATION_ASM_SIMP_TAC[POLY_EXTEND; POLY_DERIV_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The derivation relations of a map u from s into an s-module M: the        *)
(* elements whose vanishing says that u is an r-derivation. Quotienting by   *)
(* their span makes u a derivation, and every homomorphism f such that       *)
(* f o u is a derivation kills that span.                                    *)
(* ------------------------------------------------------------------------- *)

let derivation_relations = new_definition
 `derivation_relations (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C))
                       (u:B->C) =
        {group_div (FST M) (u(ring_add s x y))
                   (group_mul (FST M) (u x) (u y)) |
         x,y | x IN ring_carrier s /\ y IN ring_carrier s} UNION
        {group_div (FST M) (u(ring_mul s x y))
                   (group_mul (FST M) (SND M x (u y)) (SND M y (u x))) |
         x,y | x IN ring_carrier s /\ y IN ring_carrier s} UNION
        {u(h a) | a IN ring_carrier r}`;;

let DERIVATION_RELATIONS = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        module s M /\ (!x. x IN ring_carrier s ==> u x IN group_carrier(FST M))
        ==> (derivation (r,s) h M u <=>
             derivation_relations (r,s) h M u SUBSET {group_id(FST M)})`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[derivation; derivation_relations; UNION_SUBSET;
                  FST; SND] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_MUL; RING_ADD; RING_MUL]);;

let DERIVATION_RELATIONS_SUBSET = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        module s M /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier(FST M)) /\
        (!a. a IN ring_carrier r ==> u(h a) IN group_carrier(FST M))
        ==> derivation_relations (r,s) h M u SUBSET group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[derivation_relations; UNION_SUBSET; FST; SND] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; RING_ADD; RING_MUL]);;

let DERIVATION_RELATIONS_INC = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) u.
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> group_div (FST M) (u(ring_add s x y))
                             (group_mul (FST M) (u x) (u y)) IN
                   derivation_relations (r,s) h M u) /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s
               ==> group_div (FST M) (u(ring_mul s x y))
                    (group_mul (FST M) (SND M x (u y)) (SND M y (u x))) IN
                   derivation_relations (r,s) h M u) /\
        (!a. a IN ring_carrier r
             ==> u(h a) IN derivation_relations (r,s) h M u)`,
  REWRITE_TAC[derivation_relations; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let DERIVATION_QUOTIENT_RELATIONS = prove
 (`!r s (h:A->B) W (w:B->C->C) u.
        module s (W,w) /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier W) /\
        (!a. a IN ring_carrier r ==> u(h a) IN group_carrier W)
        ==> derivation (r,s) h
             (quotient_module (W,w)
               (module_span s (W,w) (derivation_relations (r,s) h (W,w) u)))
             (\x. right_coset W
                   (module_span s (W,w) (derivation_relations (r,s) h (W,w) u))
                   (u x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(W:C group,w:B->C->C)`;
                 `u:B->C`] DERIVATION_RELATIONS_INC) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `W:C group`; `w:B->C->C`;
    `derivation_relations (r,s) (h:A->B) (W:C group,w:B->C->C) u`]
   MODULE_SPAN_SUPERSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(W:C group,w:B->C->C)`;
                 `u:B->C`] DERIVATION_RELATIONS_SUBSET) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `W:C group`; `w:B->C->C`;
    `module_span s (W:C group,w:B->C->C)
                 (derivation_relations (r,s) (h:A->B) (W,w) u)`]
   QUOTIENT_MODULE_CLAUSES) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ABBREV_TAC
   `n = module_span s (W:C group,w:B->C->C)
                    (derivation_relations (r,s) (h:A->B) (W,w) u)` THEN
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[derivation; FST; SND] THEN
  MODULE_DEEP_ASM_SIMP_TAC[RING_ADD; RING_MUL; GROUP_MUL; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let DERIVATION_RELATIONS_KERNEL = prove
 (`!r s (h:A->B) W (w:B->C->C) P (g:B->D->D) u f.
        module s (W,w) /\ module s (P,g) /\
        (!x. x IN ring_carrier s ==> u x IN group_carrier W) /\
        module_homomorphism s ((W,w),(P,g)) f /\
        derivation (r,s) h (P,g) (\x. f(u x))
        ==> module_span s (W,w) (derivation_relations (r,s) h (W,w) u)
            SUBSET group_kernel (W,P) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; derivation_relations; IN_UNION; IN_ELIM_THM;
              group_kernel; FST; SND] THEN
  X_GEN_TAC `z:C` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
                       ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DERIVATION_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_DIV_REFL; RING_ADD;
                      RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The module of Kahler differentials Omega_{s/r} of an r-algebra h: r -> s: *)
(* the free s-module on the elements of s modulo the span of the derivation  *)
(* relations of the basis vectors, with the universal derivation             *)
(* kahler_d (r,s) h, which sends x to the coset of the basis vector e_x and  *)
(* an x outside the carrier of s to 0 (KAHLER_D_NOT_IN_CARRIER). The dx span *)
(* Omega, so two homomorphisms from Omega that agree on them are equal.      *)
(* ------------------------------------------------------------------------- *)

let kahler_relations = new_definition
 `kahler_relations (r:A ring,s:B ring) (h:A->B) =
        module_span s (free_module s (ring_carrier s))
         (derivation_relations (r,s) h (free_module s (ring_carrier s))
                               (free_module_basis s (ring_carrier s)))`;;

let kahler_module = new_definition
 `kahler_module (r:A ring,s:B ring) (h:A->B) =
        quotient_module (free_module s (ring_carrier s))
                        (kahler_relations (r,s) h)`;;

let kahler_d = new_definition
 `kahler_d (r:A ring,s:B ring) (h:A->B) (x:B) =
        right_coset (FST(free_module s (ring_carrier s)))
                    (kahler_relations (r,s) h)
                    (free_module_basis s (ring_carrier s) x)`;;

let SUBMODULE_KAHLER_RELATIONS = prove
 (`!r s (h:A->B).
        submodule s (free_module s (ring_carrier s))
                  (kahler_relations (r,s) h)`,
  REWRITE_TAC[kahler_relations] THEN
  SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_FREE_MODULE]);;

let MODULE_KAHLER_MODULE = prove
 (`!r s (h:A->B). module s (kahler_module (r,s) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kahler_module] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS]);;

let NORMAL_SUBGROUP_KAHLER_RELATIONS = prove
 (`!r s (h:A->B).
        kahler_relations (r,s) h normal_subgroup_of
        FST(free_module s (ring_carrier s))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_IMP_NORMAL_SUBGROUP) THEN
  EXISTS_TAC `s:B ring` THEN
  REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS]);;

let CARRIER_KAHLER_MODULE = prove
 (`!r s (h:A->B).
        group_carrier(FST(kahler_module (r,s) h)) =
        IMAGE (right_coset (FST(free_module s (ring_carrier s)))
                           (kahler_relations (r,s) h))
              (group_carrier(FST(free_module s (ring_carrier s))))`,
  REWRITE_TAC[kahler_module; quotient_module] THEN
  SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_KAHLER_RELATIONS; SIMPLE_IMAGE;
           ETA_AX]);;

let DERIVATION_KAHLER_D = prove
 (`!r s (h:A->B).
        derivation (r,s) h (kahler_module (r,s) h) (kahler_d (r,s) h)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `free_module s (ring_carrier s:B->bool)`;
                 `free_module_basis s (ring_carrier s:B->bool)`]
    (MODULE_VAR_RULE DERIVATION_QUOTIENT_RELATIONS)) THEN
  REWRITE_TAC[GSYM kahler_relations; GSYM kahler_module] THEN
  REWRITE_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; kahler_d]);;

(* The values of d lie in Omega.                                             *)
let KAHLER_D_IN_CARRIER = prove
 (`!r s (h:A->B) x.
        kahler_d (r,s) h x IN group_carrier(FST(kahler_module (r,s) h))`,
  SIMP_TAC[CARRIER_KAHLER_MODULE; kahler_d; FUN_IN_IMAGE;
           FREE_MODULE_BASIS_IN_FREE_MODULE]);;

let KAHLER_D_NOT_IN_CARRIER = prove
 (`!r s (h:A->B) x.
        ~(x IN ring_carrier s)
        ==> kahler_d (r,s) h x = group_id(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `free_module_basis s (ring_carrier s) (x:B) =
    group_id(FST(free_module s (ring_carrier s)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[free_module_basis; FREE_MODULE;
                RESTRICTION_EXTENSION] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[kahler_d; kahler_module; quotient_module; FST] THEN
  SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_KAHLER_RELATIONS] THEN
  MATCH_MP_TAC RIGHT_COSET_ID THEN
  MESON_TAC[NORMAL_SUBGROUP_KAHLER_RELATIONS; normal_subgroup_of;
            subgroup_of]);;

let MODULE_SPAN_KAHLER_D = prove
 (`!r s (h:A->B).
        module_span s (kahler_module (r,s) h)
         {kahler_d (r,s) h x | x | x IN ring_carrier s} =
        group_carrier(FST(kahler_module (r,s) h))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{kahler_d (r,s) (h:A->B) x | x | x IN ring_carrier s} =
    IMAGE (right_coset (FST(free_module s (ring_carrier s)))
                       (kahler_relations (r,s) h))
          (IMAGE (free_module_basis s (ring_carrier s)) (ring_carrier s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; kahler_d];
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_KAHLER_MODULE] THEN REWRITE_TAC[kahler_module] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `free_module s (ring_carrier s:B->bool)`;
    `kahler_relations (r,s) (h:A->B)`;
    `IMAGE (free_module_basis s (ring_carrier s:B->bool)) (ring_carrier s)`]
   (MODULE_VAR_RULE MODULE_SPAN_QUOTIENT_MODULE)) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS] THEN
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  REWRITE_TAC[MODULE_SPAN_FREE_MODULE_BASIS]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_KAHLER_MODULE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f f'.
        module_homomorphism s (kahler_module (r,s) h,M) f /\
        module_homomorphism s (kahler_module (r,s) h,M) f' /\
        (!x. x IN ring_carrier s
             ==> f(kahler_d (r,s) h x) = f'(kahler_d (r,s) h x))
        ==> !z. z IN group_carrier(FST(kahler_module (r,s) h)) ==> f z = f' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
   [GSYM MODULE_SPAN_KAHLER_D] THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  EXISTS_TAC `M:C group#(B->C->C)` THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; IMP_CONJ; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: every r-derivation D: s -> M factors uniquely as  *)
(* f o kahler_d with f s-linear, and kahler_lift (r,s) h M D is that f, cut  *)
(* down to the carrier of Omega by RESTRICTION. Conversely f o kahler_d is a *)
(* derivation for every s-linear f, and kahler_lift recovers f on Omega. So  *)
(* the r-derivations of s into M correspond to the s-linear maps from        *)
(* Omega_{s/r} to M. All this holds for every map h: it need not be a ring   *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_UNIVERSAL = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> ?f. module_homomorphism s (kahler_module (r,s) h,M) f /\
                (!x. x IN ring_carrier s ==> f(kahler_d (r,s) h x) = D x) /\
                (!f'. module_homomorphism s (kahler_module (r,s) h,M) f' /\
                      (!x. x IN ring_carrier s
                           ==> f'(kahler_d (r,s) h x) = D x)
                      ==> !z. z IN group_carrier(FST(kahler_module (r,s) h))
                              ==> f' z = f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_carrier s:B->bool`; `M:C group#(B->C->C)`;
                 `D:B->C`] (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DERIVATION_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `k:(B->B)->C`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))]
  THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `free_module s (ring_carrier s:B->bool)`;
    `M:C group#(B->C->C)`; `free_module_basis s (ring_carrier s:B->bool)`;
    `k:(B->B)->C`] (MODULE_VAR_RULE DERIVATION_RELATIONS_KERNEL)) THEN
  REWRITE_TAC[GSYM kahler_relations] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [derivation]) THEN
    REWRITE_TAC[derivation] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(h:A->B) a IN ring_carrier s` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `free_module_basis s (ring_carrier s) ((h:A->B) a) =
      group_id(FST(free_module s (ring_carrier s)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[free_module_basis; FREE_MODULE_ALT; FST; SUM_GROUP_CLAUSES;
                  RING_ADDITIVE_GROUP; RESTRICTION_EXTENSION] THEN
      ASM_MESON_TAC[];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `free_module s (ring_carrier s:B->bool)`;
    `kahler_relations (r,s) (h:A->B)`; `M:C group#(B->C->C)`;
    `k:(B->B)->C`] (MODULE_VAR_RULE QUOTIENT_MODULE_UNIVERSAL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_KAHLER_RELATIONS;
                  GSYM kahler_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:((B->B)->bool)->C` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> f(kahler_d (r,s) (h:A->B) x) = (D:B->C) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[kahler_d] THEN ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `f':((B->B)->bool)->C` THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_KAHLER_MODULE THEN
  EXISTS_TAC `M:C group#(B->C->C)` THEN ASM_SIMP_TAC[]);;

let kahler_lift = new_definition
 `kahler_lift (r:A ring,s:B ring) (h:A->B) (M:C group#(B->C->C)) (D:B->C) =
        RESTRICTION (group_carrier(FST(kahler_module (r,s) h)))
         (@f. module_homomorphism s (kahler_module (r,s) h,M) f /\
              !x. x IN ring_carrier s ==> f(kahler_d (r,s) h x) = D x)`;;

let KAHLER_LIFT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D.
        module s M /\ derivation (r,s) h M D
        ==> module_homomorphism s (kahler_module (r,s) h,M)
                                (kahler_lift (r,s) h M D) /\
            (!x. x IN ring_carrier s
                 ==> kahler_lift (r,s) h M D (kahler_d (r,s) h x) = D x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`] KAHLER_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:((B->B)->bool)->C` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[kahler_lift] THEN
  W(fun (asl,w) -> let t = find_term is_select w in
                   ABBREV_TAC(mk_eq(mk_var("k",type_of t),t))) THEN
  SUBGOAL_THEN
   `module_homomorphism s (kahler_module (r,s) (h:A->B),M:C group#(B->C->C))
      k /\
    !x. x IN ring_carrier s ==> k(kahler_d (r,s) h x) = (D:B->C) x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f0:((B->B)->bool)->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[RESTRICTION; KAHLER_D_IN_CARRIER] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_GEN THEN
  EXISTS_TAC `k:((B->B)->bool)->C` THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN SIMP_TAC[RESTRICTION]);;

let DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        module_homomorphism s (kahler_module (r,s) h,M) f
        ==> derivation (r,s) h M (f o kahler_d (r,s) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
  EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D]);;

let KAHLER_LIFT_COMPOSE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) f.
        module s M /\ module_homomorphism s (kahler_module (r,s) h,M) f
        ==> !z. z IN group_carrier(FST(kahler_module (r,s) h))
                ==> kahler_lift (r,s) h M (f o kahler_d (r,s) h) z = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `kahler_lift (r,s) (h:A->B) (M:C group#(B->C->C))
                  ((f:((B->B)->bool)->C) o kahler_d (r,s) h)`;
                 `f:((B->B)->bool)->C`]
    MODULE_HOMOMORPHISMS_EQ_FROM_KAHLER_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `(f:((B->B)->bool)->C) o kahler_d (r,s) (h:A->B)`]
                   KAHLER_LIFT) THEN
  ASM_SIMP_TAC[DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D; o_THM]);;

(* Recognizing Omega: a module N with a derivation d whose values span it,   *)
(* and with a homomorphism g to Omega that takes each d x to dx, is Omega;   *)
(* the lift of d and g are inverse isomorphisms.                             *)
let KAHLER_MODULE_UNIQUE = prove
 (`!r s (h:A->B) (N:C group#(B->C->C)) d g.
        module s N /\ derivation (r,s) h N d /\
        module_homomorphism s (N,kahler_module (r,s) h) g /\
        (!x. x IN ring_carrier s ==> g(d x) = kahler_d (r,s) h x) /\
        module_span s N {d x | x | x IN ring_carrier s} = group_carrier(FST N)
        ==> module_isomorphisms s (kahler_module (r,s) h,N)
                                  (kahler_lift (r,s) h N d,g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:C group#(B->C->C)`;
                 `d:B->C`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = kahler_lift (r,s) (h:A->B) (N:C group#(B->C->C)) d` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[module_isomorphisms] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `kahler_module (r,s) (h:A->B)`;
      `(g:C->(B->B)->bool) o (f:((B->B)->bool)->C)`;
      `\z:(B->B)->bool. z`] MODULE_HOMOMORPHISMS_EQ_FROM_KAHLER_MODULE) THEN
    REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `N:C group#(B->C->C)` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`s:B ring`; `FST(N:C group#(B->C->C))`; `SND(N:C group#(B->C->C))`;
      `FST(N:C group#(B->C->C))`; `SND(N:C group#(B->C->C))`;
      `(f:((B->B)->bool)->C) o (g:C->(B->B)->bool)`; `\y:C. y`;
      `{(d:B->C) x | x | x IN ring_carrier s}`]
     MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]]]);;

let KAHLER_MODULE_UNIQUE_ALT = prove
 (`!r s (h:A->B) (N:C group#(B->C->C)) d g.
        module s N /\ derivation (r,s) h N d /\
        module_homomorphism s (N,kahler_module (r,s) h) g /\
        (!x. x IN ring_carrier s ==> g(d x) = kahler_d (r,s) h x) /\
        module_span s N {d x | x | x IN ring_carrier s} = group_carrier(FST N)
        ==> module_isomorphism s (N,kahler_module (r,s) h) g`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP KAHLER_MODULE_UNIQUE) THEN
  REWRITE_TAC[MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT]);;

(* The map Omega -> N that a derivation D induces is onto if the D x span N. *)
(* Its kernel is the span of a set b that it kills, as soon as the           *)
(* derivation x |-> dx + span b of s into Omega/span b factors through D by  *)
(* an s-linear map k from N.                                                 *)
let KAHLER_LIFT_EPIMORPHISM = prove
 (`!r s (h:A->B) (N:C group#(B->C->C)) D.
        module s N /\ derivation (r,s) h N D /\
        module_span s N {D x | x | x IN ring_carrier s} =
        group_carrier(FST N)
        ==> module_epimorphism s (kahler_module (r,s) h,N)
                                 (kahler_lift (r,s) h N D)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:C group#(B->C->C)`;
                 `D:B->C`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM MODULE_SPAN_KAHLER_D] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN o
    lhand o snd) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[o_THM]);;

let KAHLER_LIFT_KERNEL_SPAN = prove
 (`!r s (h:A->B) (N:C group#(B->C->C)) D b k.
        module s N /\ derivation (r,s) h N D /\
        (!z. z IN b /\ z IN group_carrier(FST(kahler_module (r,s) h))
             ==> kahler_lift (r,s) h N D z = group_id(FST N)) /\
        module_homomorphism s
         (N,quotient_module (kahler_module (r,s) h)
                            (module_span s (kahler_module (r,s) h) b)) k /\
        (!x. x IN ring_carrier s
             ==> k(D x) =
                 right_coset (FST(kahler_module (r,s) h))
                             (module_span s (kahler_module (r,s) h) b)
                             (kahler_d (r,s) h x))
        ==> group_kernel (FST(kahler_module (r,s) h),FST N)
                         (kahler_lift (r,s) h N D) =
            module_span s (kahler_module (r,s) h) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "k")
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:C group#(B->C->C)`;
                 `D:B->C`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`;
      `quotient_module (kahler_module (r,s) (h:A->B))
                       (module_span s (kahler_module (r,s) h) b)`;
      `(k:C->((B->B)->bool)->bool) o
       kahler_lift (r,s) (h:A->B) (N:C group#(B->C->C)) D`;
      `right_coset (FST(kahler_module (r,s) (h:A->B)))
                   (module_span s (kahler_module (r,s) h) b)`]
     MODULE_HOMOMORPHISMS_EQ_FROM_KAHLER_MODULE) THEN
    MP_TAC(ISPECL
     [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
      `module_span s (kahler_module (r,s) (h:A->B)) b`]
     (MODULE_VAR_RULE QUOTIENT_MODULE_CLAUSES)) THEN
    USE_THEN "k" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[o_THM; MODULE_KAHLER_MODULE; SUBMODULE_MODULE_SPAN;
                 MODULE_EPIMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_VAR_RULE MODULE_EPIMORPHISM_RIGHT_COSET] THEN
    DISCH_TAC THEN STRIP_TAC THEN ANTS_TAC THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE]; DISCH_TAC] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_KERNEL_GEN; MODULE_KAHLER_MODULE] THEN
    ASM_SIMP_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Finite generation. If s is generated as a ring by the image of r and a    *)
(* set b, then Omega_{s/r} is spanned by the dx, x IN b, since the y with dy *)
(* in that span form a subring of s. So Omega_{s/r} is a finitely generated  *)
(* s-module when s is a finite-type r-algebra.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_KAHLER_D_GENERATORS = prove
 (`!r s (h:A->B) b.
        subring_generated s (IMAGE h (ring_carrier r) UNION b) = s
        ==> module_span s (kahler_module (r,s) h)
             {kahler_d (r,s) h x | x | x IN b} =
            group_carrier(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`;
                 `module_span s (kahler_module (r,s) (h:A->B))
                  {kahler_d (r,s) h x | x | x IN b}`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[PAIR; MODULE_KAHLER_MODULE; SUBMODULE_MODULE_SPAN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                 `SND(kahler_module (r,s) (h:A->B))`;
                 `{kahler_d (r,s) (h:A->B) x | x | x IN b}`]
    MODULE_SPAN_SUPERSET) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; CARRIER_KAHLER_MODULE; kahler_d] THEN
    SIMP_TAC[FUN_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier s /\ kahler_d (r,s) (h:A->B) y IN module_span s
     (kahler_module (r,s) (h:A->B)) {kahler_d (r,s) h x | x | x IN b}}
    subring_of s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `kahler_module (r,s) (h:A->B)`;
                   `kahler_d (r,s) (h:A->B)`] DERIVATION_1) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    DERIVATION_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `{y | y IN ring_carrier s /\ kahler_d (r,s) (h:A->B) y IN
                  module_span s (kahler_module (r,s) (h:A->B))
                  {kahler_d (r,s) h x | x | x IN b}}`;
    `ring_carrier s INTER (IMAGE (h:A->B) (ring_carrier r) UNION b)`]
   SUBRING_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[GSYM SUBRING_GENERATED_RESTRICT] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN DERIVATION_ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
                   `SND(kahler_module (r,s) (h:A->B))`;
                   `{kahler_d (r,s) (h:A->B) x | x | x IN b}`]
      MODULE_SPAN_SUBSET) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`s:B ring`; `FST(kahler_module (r,s) (h:A->B))`;
      `SND(kahler_module (r,s) (h:A->B))`] MODULE_SPAN_MINIMAL)) THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; SUBMODULE_MODULE_SPAN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let FINITELY_GENERATED_KAHLER_MODULE = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h
        ==> finitely_generated_module s (kahler_module (r,s) h)`,
  REWRITE_TAC[finite_type_algebra] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `{kahler_d (r,s) (h:A->B) x | x | x IN b}` THEN REPEAT
    CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN DERIVATION_ASM_SIMP_TAC[];
    MATCH_MP_TAC MODULE_SPAN_KAHLER_D_GENERATORS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trivial modules of differentials. Omega_{s/r} is trivial as soon as the   *)
(* dx vanish, which span it (and only then), and then every r-derivation of  *)
(* s into an s-module vanishes, by the universal property. So Omega_{s/r} is *)
(* trivial when r -> s is onto, when s is the trivial ring, and, by the      *)
(* chain rule, when every element of s is a root of a polynomial p over r    *)
(* with p'(x) a unit.                                                        *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_KAHLER_MODULE_KAHLER_D = prove
 (`!r s (h:A->B).
        (!x. x IN ring_carrier s
             ==> kahler_d (r,s) h x = group_id(FST(kahler_module (r,s) h)))
        ==> trivial_group(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SING_SUBSET; GROUP_ID] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
  SIMP_TAC[MODULE_VAR_RULE SUBMODULE_TRIVIAL; MODULE_KAHLER_MODULE] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[]);;

let TRIVIAL_KAHLER_MODULE_KAHLER_D_EQ = prove
 (`!r s (h:A->B).
        trivial_group(FST(kahler_module (r,s) h)) <=>
        !x. x IN ring_carrier s
            ==> kahler_d (r,s) h x = group_id(FST(kahler_module (r,s) h))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  REWRITE_TAC[TRIVIAL_KAHLER_MODULE_KAHLER_D] THEN
  REWRITE_TAC[trivial_group] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] KAHLER_D_IN_CARRIER) THEN
  SET_TAC[]);;

let DERIVATION_TRIVIAL_KAHLER_MODULE = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) D x.
        module s M /\ derivation (r,s) h M D /\
        trivial_group(FST(kahler_module (r,s) h)) /\ x IN ring_carrier s
        ==> D x = group_id(FST M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `M:C group#(B->C->C)`;
                 `D:B->C`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (MP_TAC o SPEC `x:B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[KAHLER_D_IN_CARRIER; trivial_group; IN_SING]);;

let TRIVIAL_KAHLER_MODULE_EPIMORPHISM = prove
 (`!r s (h:A->B).
        ring_epimorphism(r,s) h ==> trivial_group(FST(kahler_module (r,s) h))`,
  REWRITE_TAC[ring_epimorphism] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_KAHLER_D THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  MESON_TAC[DERIVATION_KAHLER_D; DERIVATION_ALGEBRA_MAP]);;

let TRIVIAL_KAHLER_MODULE_TRIVIAL_RING = prove
 (`!r s (h:A->B).
        trivial_ring s ==> trivial_group(FST(kahler_module (r,s) h))`,
  MESON_TAC[MODULE_TRIVIAL_RING_CARRIER; MODULE_KAHLER_MODULE]);;

let TRIVIAL_KAHLER_MODULE_SIMPLE_ROOTS = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h /\
        (!x. x IN ring_carrier s
             ==> ?p. p IN ring_carrier(poly_ring r (:1)) /\
                     poly_extend (r,s) h (\v. x) p = ring_0 s /\
                     ring_unit s
                      (poly_extend (r,s) h (\v. x) (poly_deriv r p)))
        ==> trivial_group(FST(kahler_module (r,s) h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_KAHLER_D THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `kahler_module (r,s) (h:A->B)`; `kahler_d (r,s) (h:A->B)`;
                 `x:B`; `p:(1->num)->A`]
    DERIVATION_POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DERIVATION_0 th]) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL [`s:B ring`; `kahler_module (r,s) (h:A->B)`;
                 `poly_extend (r,s) (h:A->B) (\v:1. x) (poly_deriv r p)`;
                 `kahler_d (r,s) (h:A->B) x`] MODULE_SMUL_UNIT_EQ_ID) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; MATCH_MP DERIVATION_IN_CARRIER th]));;

(* ------------------------------------------------------------------------- *)
(* Change of base and transport. Omega_{s/r} and its d depend on the base    *)
(* only through the image of r in s; if Omega is trivial over a base, it is  *)
(* trivial over every base with a larger image. A ring homomorphism          *)
(* g: s -> t that takes the image of r into the image of r' induces the      *)
(* s-linear map from Omega_{s/r} to Omega_{t/r'} with dx |-> d(g x), the     *)
(* lift of d o g (KAHLER_LIFT_RING_HOMOMORPHISM). A ring isomorphism         *)
(* f: s -> s' carries Omega_{s/r} to Omega_{s'/r}, an s-module through f,    *)
(* sending dx to d(f x).                                                     *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_BASE_IMAGE = prove
 (`!r r' s (h:A->B) (h':R->B).
        IMAGE h (ring_carrier r) = IMAGE h' (ring_carrier r')
        ==> kahler_module (r,s) h = kahler_module (r',s) h' /\
            kahler_d (r,s) h = kahler_d (r',s) h'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `kahler_relations (r,s) (h:A->B) = kahler_relations (r',s) (h':R->B)`
   (fun th -> REWRITE_TAC[kahler_module; th] THEN
              REWRITE_TAC[FUN_EQ_THM; kahler_d; th]) THEN
  REWRITE_TAC[kahler_relations; derivation_relations] THEN
  ASM_REWRITE_TAC[SET_RULE
   `{(f:B->C)((h:A->B) a) | a IN s} = IMAGE f (IMAGE h s)`]);;

let TRIVIAL_KAHLER_MODULE_BASE_SUBSET = prove
 (`!r r' s (h:A->B) (h':R->B).
        IMAGE h (ring_carrier r) SUBSET IMAGE h' (ring_carrier r') /\
        trivial_group(FST(kahler_module (r,s) h))
        ==> trivial_group(FST(kahler_module (r',s) h'))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_KAHLER_D THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC DERIVATION_TRIVIAL_KAHLER_MODULE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  MATCH_MP_TAC DERIVATION_BASE_SUBSET THEN
  MAP_EVERY EXISTS_TAC [`r':R ring`; `h':R->B`] THEN
  ASM_REWRITE_TAC[DERIVATION_KAHLER_D]);;

(* The map of differentials that a commutative square of rings induces. Let  *)
(* g: s -> t take the image of r in s into the image of r' in t. Then        *)
(* Omega_{t/r'} is an s-module through g, d o g is an r-derivation of s into *)
(* it, and its lift is the s-linear map from Omega_{s/r} to Omega_{t/r'}     *)
(* that sends dx to d(g x).                                                  *)
let KAHLER_LIFT_RING_HOMOMORPHISM = prove
 (`!r s r' t (h:A->B) (k:R->C) (g:B->C).
        ring_homomorphism (s,t) g /\
        IMAGE (g o h) (ring_carrier r) SUBSET IMAGE k (ring_carrier r')
        ==> module s (restrict_scalars g (kahler_module (r',t) k)) /\
            derivation (r,s) h (restrict_scalars g (kahler_module (r',t) k))
                       (kahler_d (r',t) k o g) /\
            module_homomorphism s
             (kahler_module (r,s) h,
              restrict_scalars g (kahler_module (r',t) k))
             (kahler_lift (r,s) h
               (restrict_scalars g (kahler_module (r',t) k))
               (kahler_d (r',t) k o g)) /\
            (!x. x IN ring_carrier s
                 ==> kahler_lift (r,s) h
                      (restrict_scalars g (kahler_module (r',t) k))
                      (kahler_d (r',t) k o g) (kahler_d (r,s) h x) =
                     kahler_d (r',t) k (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP KAHLER_LIFT) THEN REWRITE_TAC[o_THM]] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN; MODULE_KAHLER_MODULE];
    MATCH_MP_TAC DERIVATION_RESTRICT THEN EXISTS_TAC `t:C ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DERIVATION_BASE_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`r':R ring`; `k:R->C`] THEN
    ASM_REWRITE_TAC[DERIVATION_KAHLER_D]]);;

let KAHLER_MODULE_RING_ISOMORPHISM = prove
 (`!r s s' (h:A->B) (f:B->C).
        ring_homomorphism(r,s) h /\ ring_isomorphism(s,s') f
        ==> ?g. module_isomorphism s
                 (kahler_module (r,s) h,
                  restrict_scalars f (kahler_module (r,s') (f o h))) g /\
                !x. x IN ring_carrier s
                    ==> g(kahler_d (r,s) h x) = kahler_d (r,s') (f o h) (f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f':C->B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->C) x IN ring_carrier s') /\
    (!y. y IN ring_carrier s' ==> (f':C->B) y IN ring_carrier s) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `r:A ring`; `s:B ring`;
                 `(f:B->C) o (h:A->B)`; `h:A->B`; `f':C->B`]
    KAHLER_LIFT_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `s':C ring`;
                 `h:A->B`; `(f:B->C) o (h:A->B)`; `f:B->C`]
    KAHLER_LIFT_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "v") ASSUME_TAC)))] THEN
  EXISTS_TAC
   `kahler_lift (r,s) (h:A->B)
     (restrict_scalars f (kahler_module (r,s') ((f:B->C) o h)))
     (kahler_d (r,s') (f o h) o f)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `kahler_lift (r,s') ((f:B->C) o (h:A->B))
     (restrict_scalars (f':C->B) (kahler_module (r,s) h))
     (kahler_d (r,s) h o f')` THEN
  MATCH_MP_TAC KAHLER_MODULE_UNIQUE THEN ASM_SIMP_TAC[o_THM] THEN
  CONJ_TAC THENL
   [USE_THEN "v" (MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
    REWRITE_TAC[module_homomorphism; RESTRICT_SCALARS] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RESTRICT_SCALARS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    TRANS_TAC EQ_TRANS
     `module_span s' (kahler_module (r,s') ((f:B->C) o (h:A->B)))
       {kahler_d (r,s') (f o h) (f x) | x | x IN ring_carrier s}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_RESTRICT_SCALARS THEN
      REWRITE_TAC[ring_epimorphism]; AP_TERM_TAC] THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A criterion for Omega_{s/r} to be free on the dx_i: some derivation into  *)
(* the free module sends x_i to e_i, and derivations into Omega are          *)
(* determined by their values on the x_i.                                    *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_FREE_BASIS = prove
 (`!r s (h:A->B) (k:K->bool) (x:K->B).
        (!i. i IN k ==> x i IN ring_carrier s) /\
        (?D. derivation (r,s) h (free_module s k) D /\
             !i. i IN k ==> D(x i) = free_module_basis s k i) /\
        (!D D'. derivation (r,s) h (kahler_module (r,s) h) D /\
                derivation (r,s) h (kahler_module (r,s) h) D' /\
                (!i. i IN k ==> D(x i) = D'(x i))
                ==> !y. y IN ring_carrier s ==> D y = D' y)
        ==> ?f. module_isomorphism s
                 (kahler_module (r,s) h,free_module s k) f /\
                !i. i IN k
                    ==> f(kahler_d (r,s) h (x i)) = free_module_basis s k i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `D:B->(K->B)` STRIP_ASSUME_TAC)
    (fun uniq ->
  MP_TAC(ISPECL
   [`s:B ring`; `k:K->bool`; `kahler_module (r,s) (h:A->B)`;
    `\i:K. kahler_d (r,s) (h:A->B) (x i)`]
   (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; KAHLER_D_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(K->B)->((B->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  EXISTS_TAC `kahler_lift (r,s) (h:A->B) (free_module s (k:K->bool)) D` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `free_module (s:B ring) (k:K->bool)`; `D:B->(K->B)`]
    KAHLER_LIFT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `g:(K->B)->((B->B)->bool)` THEN
  MATCH_MP_TAC KAHLER_MODULE_UNIQUE THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`(g:(K->B)->((B->B)->bool)) o (D:B->(K->B))`;
      `kahler_d (r,s) (h:A->B)`] uniq) THEN
    ASM_SIMP_TAC[o_THM; DERIVATION_KAHLER_D] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `free_module (s:B ring) (k:K->bool)` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[MODULE_SPAN_SUBSET_GEN] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_FREE_MODULE_BASIS] THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    EXISTS_TAC `(x:K->B) i` THEN ASM_SIMP_TAC[]]))));;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings. Omega of r[X_v | v IN s] is free on the dX_v, by the    *)
(* criterion: the r-derivations into a module take any values on the         *)
(* variables and are determined by them. The coordinates of dp in the basis  *)
(* dX_v are the partial derivatives of p: dp is the sum of the               *)
(* (partial p/partial X_v) dX_v.                                             *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        ?f. module_isomorphism (poly_ring r s)
             (kahler_module (r,poly_ring r s) (poly_const r),
              free_module (poly_ring r s) s) f /\
            !v. v IN s
                ==> f(kahler_d (r,poly_ring r s) (poly_const r)
                               (poly_var r v)) =
                    free_module_basis (poly_ring r s) s v`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC KAHLER_MODULE_FREE_BASIS THEN
  SIMP_TAC[POLY_VAR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLY_RING_DERIVATION_EXISTS THEN
    REWRITE_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE];
    MATCH_ACCEPT_TAC DERIVATIONS_EQ_FROM_POLY_RING]);;

let ISOMORPHIC_KAHLER_MODULE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        isomorphic_module (poly_ring r s)
         (kahler_module (r,poly_ring r s) (poly_const r),
          free_module (poly_ring r s) s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  MESON_TAC[KAHLER_MODULE_POLY_RING]);;

let KAHLER_MODULE_POLY_RING_PARTIAL = prove
 (`!(r:A ring) (s:V->bool).
        ?f. module_isomorphism (poly_ring r s)
             (kahler_module (r,poly_ring r s) (poly_const r),
              free_module (poly_ring r s) s) f /\
            !p. p IN ring_carrier(poly_ring r s)
                ==> f(kahler_d (r,poly_ring r s) (poly_const r) p) =
                    RESTRICTION s (\v. powser_pderiv r v p)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] KAHLER_MODULE_POLY_RING) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:V->bool`;
    `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
    `(f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)) o
     kahler_d (r,poly_ring r s) (poly_const r)`;
    `\p. RESTRICTION (s:V->bool) (\v. powser_pderiv (r:A ring) v p)`]
   DERIVATIONS_EQ_FROM_POLY_RING) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `poly_ring (r:A ring) (s:V->bool)`;
                 `I:((V->num)->A)->((V->num)->A)`]
                   DERIVATION_POLY_PARTIALS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; RESTRICT_SCALARS_ID; free_module_map;
              I_O_ID] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC DERIVATION_MODULE_HOMOMORPHISM_KAHLER_D THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
               MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* The criterion also applies to the localizations of a polynomial ring, and *)
(* so to its fraction ring (for a field k the rational function field        *)
(* k(X_s)): Omega is free on the d(X_v/1).                                   *)
let KAHLER_MODULE_LOCALIZATION_POLY_RING = prove
 (`!(k:A ring) (s:V->bool) S.
        ring_multsys (poly_ring k s) S
        ==> ?f. module_isomorphism (ring_localization (poly_ring k s) S)
                 (kahler_module (k,ring_localization (poly_ring k s) S)
                                (ring_fractionate (poly_ring k s) S o
                                 poly_const k),
                  free_module (ring_localization (poly_ring k s) S) s) f /\
                !v. v IN s
                    ==> f(kahler_d (k,ring_localization (poly_ring k s) S)
                                   (ring_fractionate (poly_ring k s) S o
                                    poly_const k)
                                   (ring_fractionate (poly_ring k s) S
                                                     (poly_var k v))) =
                        free_module_basis (ring_localization (poly_ring k s) S)
                                          s v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KAHLER_MODULE_FREE_BASIS THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; POLY_VAR];
    SUBGOAL_THEN
     `?D. derivation (k,poly_ring k s) (poly_const k)
           (restrict_scalars (ring_fractionate (poly_ring k s) S)
             (free_module (ring_localization (poly_ring k s) S) s)) D /\
          !v. v IN s
              ==> D(poly_var k v) =
                  free_module_basis
                   (ring_localization (poly_ring (k:A ring) (s:V->bool)) S)
                   s v`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_RING_DERIVATION_EXISTS THEN
      SIMP_TAC[RESTRICT_SCALARS; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
      EXISTS_TAC `ring_localization (poly_ring (k:A ring) (s:V->bool)) S` THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      RING_LOCALIZATION_DERIVATION_EXISTS)) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; RING_HOMOMORPHISM_POLY_CONST] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_VAR];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC DERIVATIONS_EQ_FROM_RING_LOCALIZATION THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_fractionate (poly_ring (k:A ring) (s:V->bool)) S o poly_const k`;
      `kahler_module (k,ring_localization (poly_ring (k:A ring) (s:V->bool)) S)
                     (ring_fractionate (poly_ring k s) S o poly_const k)`] THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    MATCH_MP_TAC DERIVATIONS_EQ_FROM_POLY_RING THEN
    EXISTS_TAC
     `restrict_scalars (ring_fractionate (poly_ring k s) S)
       (kahler_module
         (k,ring_localization (poly_ring (k:A ring) (s:V->bool)) S)
         (ring_fractionate (poly_ring k s) S o poly_const k))` THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `ring_localization (poly_ring (k:A ring) (s:V->bool)) S` THEN
    ASM_REWRITE_TAC[]]);;

let KAHLER_MODULE_FRACTION_RING_POLY_RING = prove
 (`!(k:A ring) (s:V->bool).
        ?f. module_isomorphism (fraction_ring(poly_ring k s))
             (kahler_module (k,fraction_ring(poly_ring k s))
               (ring_fractionate (poly_ring k s)
                  {a | ring_regular (poly_ring k s) a} o poly_const k),
              free_module (fraction_ring(poly_ring k s)) s) f /\
            !v. v IN s
                ==> f(kahler_d (k,fraction_ring(poly_ring k s))
                       (ring_fractionate (poly_ring k s)
                          {a | ring_regular (poly_ring k s) a} o poly_const k)
                       (ring_fractionate (poly_ring k s)
                          {a | ring_regular (poly_ring k s) a}
                          (poly_var k v))) =
                    free_module_basis (fraction_ring(poly_ring k s)) s v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fraction_ring] THEN
  MATCH_MP_TAC KAHLER_MODULE_LOCALIZATION_POLY_RING THEN
  REWRITE_TAC[RING_MULTSYS_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* The first fundamental exact sequence, in span form: for r -> s -> t, the  *)
(* t-linear map Omega_{t/r} -> Omega_{t/s} with d x |-> d x is onto, and its *)
(* kernel is the span of the d(g y) for y IN s, that is, the image of        *)
(* t (x) Omega_{s/r}.                                                        *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_FIRST_FUNDAMENTAL = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) g
        ==> module_epimorphism t
             (kahler_module (r,t) (g o h),kahler_module (s,t) g)
             (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                          (kahler_d (s,t) g)) /\
            group_kernel
             (FST(kahler_module (r,t) (g o h)),FST(kahler_module (s,t) g))
             (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                          (kahler_d (s,t) g)) =
            module_span t (kahler_module (r,t) (g o h))
             {kahler_d (r,t) (g o h) (g y) | y | y IN ring_carrier s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[ring_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier s ==> (g:B->C) y IN ring_carrier t`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`] DERIVATION_KAHLER_D) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DERIVATION_ALGEBRA_TOWER th]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
                 `kahler_module (s,t) (g:B->C)`; `kahler_d (s,t) (g:B->C)`]
    KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN CONJ_TAC THENL
   [MATCH_MP_TAC KAHLER_LIFT_EPIMORPHISM THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; MODULE_SPAN_KAHLER_D];
    ALL_TAC] THEN
  MATCH_MP_TAC KAHLER_LIFT_KERNEL_SPAN THEN
  ABBREV_TAC
   `n = module_span t (kahler_module (r,t) ((g:B->C) o (h:A->B)))
         {kahler_d (r,t) (g o h) (g y) | y | y IN ring_carrier s}` THEN
  EXISTS_TAC
   `kahler_lift (s,t) (g:B->C)
     (quotient_module (kahler_module (r,t) (g o (h:A->B))) n)
     (right_coset (FST(kahler_module (r,t) (g o h))) n o
      kahler_d (r,t) (g o h))` THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; IMP_CONJ; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule t (kahler_module (r,t) ((g:B->C) o (h:A->B))) n /\
    !y. y IN ring_carrier s ==> kahler_d (r,t) (g o h) (g y) IN n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_KAHLER_MODULE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) KAHLER_LIFT o lhand o snd) THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC(TAUT `a ==> (a ==> b) ==> b`) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_KAHLER_MODULE] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DERIVATION_ALGEBRA_TOWER th]) THEN
  MP_TAC(ISPECL
   [`t:C ring`; `kahler_module (r,t) ((g:B->C) o (h:A->B))`;
    `n:((C->C)->bool)->bool`] (MODULE_VAR_RULE QUOTIENT_MODULE_CLAUSES)) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `kahler_module (r,t) ((g:B->C) o (h:A->B))` THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D;
                 MODULE_EPIMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_VAR_RULE MODULE_EPIMORPHISM_RIGHT_COSET];
    ASM_SIMP_TAC[o_THM; KAHLER_D_IN_CARRIER]]);;

(* The universal property of Omega_{(s/j)/r} over s: an r-derivation E of s  *)
(* that kills j, into an s-module that j kills, is x |-> k(d(x + j)) for an  *)
(* s-linear map k from Omega_{(s/j)/r}. The module is a module over s/j by   *)
(* MODULE_QUOTIENT_RING_ACTION of Algebra/modules.ml, and E descends to s/j  *)
(* by DERIVATION_QUOTIENT_DESCENT.                                           *)
let KAHLER_MODULE_QUOTIENT_RING_UNIVERSAL = prove
 (`!r s (h:A->B) j (M:C group#(B->C->C)) E.
        ring_homomorphism(r,s) h /\ ring_ideal s j /\ module s M /\
        (!a x. a IN j /\ x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M)) /\
        derivation (r,s) h M E /\ (!x. x IN j ==> E x = group_id(FST M))
        ==> ?k. module_homomorphism s
                 (restrict_scalars (ring_coset s j)
                   (kahler_module (r,quotient_ring s j) (ring_coset s j o h)),
                  M) k /\
                !x. x IN ring_carrier s
                    ==> k(kahler_d (r,quotient_ring s j) (ring_coset s j o h)
                                   (ring_coset s j x)) = E x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`; `G:C group`; `e:B->C->C`;
    `E:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier s /\ x IN group_carrier G
          ==> quotient_ring_action (e:B->C->C) (ring_coset s j a) x = e a x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
    EXISTS_TAC `G:C group` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`;
                 `(G:C group,quotient_ring_action (e:B->C->C))`; `E:B->C`]
    DERIVATION_QUOTIENT_DESCENT) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [REWRITE_TAC[restrict_scalars; FST; SND] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
      `\a. quotient_ring_action (e:B->C->C) (ring_coset s j a)`; `E:B->C`]
     DERIVATION_ACTION_EQ) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring s (j:B->bool)`; `ring_coset s j o (h:A->B)`;
    `(G:C group,quotient_ring_action (e:B->C->C))`;
    `ring_quotient_lift s j (E:B->C)`] KAHLER_LIFT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_ACTION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k") ASSUME_TAC) THEN
  USE_THEN "k" (ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_coset s j x IN ring_carrier(quotient_ring s (j:B->bool))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC
   `kahler_lift (r,quotient_ring s j) (ring_coset s j o (h:A->B))
     (G:C group,quotient_ring_action (e:B->C->C))
     (ring_quotient_lift s j (E:B->C))` THEN
  REMOVE_THEN "k" MP_TAC THEN
  REWRITE_TAC[module_homomorphism; RESTRICT_SCALARS; FST; SND] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The second fundamental exact sequence, in span form: for an ideal j of s  *)
(* and t = s/j, the s-linear map Omega_{s/r} -> Omega_{t/r},                 *)
(* d x |-> d(x + j), is onto, and its kernel is the span of j Omega_{s/r}    *)
(* and the d x for x IN j. So Omega_{t/r} = Omega_{s/r}/(j Omega + s dj),    *)
(* the cokernel of j/j^2 -> t (x) Omega_{s/r}.                               *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_SECOND_FUNDAMENTAL = prove
 (`!r s (h:A->B) j.
        ring_homomorphism(r,s) h /\ ring_ideal s j
        ==> module_epimorphism s
             (kahler_module (r,s) h,
              restrict_scalars (ring_coset s j)
               (kahler_module (r,quotient_ring s j) (ring_coset s j o h)))
             (kahler_lift (r,s) h
               (restrict_scalars (ring_coset s j)
                 (kahler_module (r,quotient_ring s j) (ring_coset s j o h)))
               (kahler_d (r,quotient_ring s j) (ring_coset s j o h) o
                ring_coset s j)) /\
            group_kernel
             (FST(kahler_module (r,s) h),
              FST(kahler_module (r,quotient_ring s j) (ring_coset s j o h)))
             (kahler_lift (r,s) h
               (restrict_scalars (ring_coset s j)
                 (kahler_module (r,quotient_ring s j) (ring_coset s j o h)))
               (kahler_d (r,quotient_ring s j) (ring_coset s j o h) o
                ring_coset s j)) =
            module_span s (kahler_module (r,s) h)
             ({SND(kahler_module (r,s) h) a z | a,z |
               a IN j /\ z IN group_carrier(FST(kahler_module (r,s) h))} UNION
              {kahler_d (r,s) h x | x | x IN j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN j ==> ring_coset s j x = ring_0(quotient_ring s (j:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r:A ring`; `quotient_ring s (j:B->bool)`;
    `h:A->B`; `ring_coset s j o (h:A->B)`; `ring_coset s (j:B->bool)`]
   KAHLER_LIFT_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "psi") ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC KAHLER_LIFT_EPIMORPHISM THEN
    ASM_SIMP_TAC[MODULE_SPAN_RESTRICT_SCALARS; RESTRICT_SCALARS; o_THM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    AP_TERM_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(ISPECL
   [`ring_coset s (j:B->bool)`;
    `kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))`]
   RESTRICT_SCALARS))] THEN
  MATCH_MP_TAC KAHLER_LIFT_KERNEL_SPAN THEN
  ASM_REWRITE_TAC[RIGHT_EXISTS_AND_THM; o_THM] THEN
  CONJ_TAC THENL
   [USE_THEN "psi" (ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    USE_THEN "psi" (ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
     [MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS]) THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_UNION; FORALL_IN_GSPEC;
                RESTRICT_SCALARS] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_0_SMUL_GEN; MODULE_KAHLER_MODULE;
                 MATCH_MP DERIVATION_0 (SPEC_ALL DERIVATION_KAHLER_D)];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = module_span s (kahler_module (r,s) (h:A->B))
         ({SND(kahler_module (r,s) h) a z | a,z |
           a IN j /\ z IN group_carrier(FST(kahler_module (r,s) h))} UNION
          {kahler_d (r,s) h x | x | x IN j})` THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    MODULE_KAHLER_MODULE) THEN
  SUBGOAL_THEN
   `submodule s (kahler_module (r,s) (h:A->B)) n /\
    (!a z. a IN j /\ z IN group_carrier(FST(kahler_module (r,s) h))
           ==> SND(kahler_module (r,s) h) a z IN n) /\
    (!x. x IN j ==> kahler_d (r,s) h x IN n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_KAHLER_MODULE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    MODULE_ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC KAHLER_MODULE_QUOTIENT_RING_UNIVERSAL THEN
  MP_TAC(ISPECL
   [`s:B ring`; `kahler_module (r,s) (h:A->B)`; `n:((B->B)->bool)->bool`]
   (MODULE_VAR_RULE QUOTIENT_MODULE_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; KAHLER_D_IN_CARRIER] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
    ASM_SIMP_TAC[DERIVATION_KAHLER_D; MODULE_EPIMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_VAR_RULE MODULE_EPIMORPHISM_RIGHT_COSET]]);;

(* In particular Omega_{(s/j)/r} is trivial when Omega_{s/r} is.             *)
let TRIVIAL_KAHLER_MODULE_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        ring_ideal s j /\ trivial_group(FST(kahler_module (r,s) h))
        ==> trivial_group(FST(kahler_module (r,quotient_ring s j)
                                            (ring_coset s j o h)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_KAHLER_D THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `restrict_scalars (ring_coset s (j:B->bool))
      (kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B)))`;
    `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
     ring_coset s j`; `x:B`] DERIVATION_TRIVIAL_KAHLER_MODULE) THEN
  ASM_REWRITE_TAC[o_THM; RESTRICT_SCALARS] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `quotient_ring s (j:B->bool)` THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE];
    MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `quotient_ring s (j:B->bool)` THEN
    ASM_REWRITE_TAC[DERIVATION_KAHLER_D]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental exact sequences in tensor form. For r -> s -> t, the      *)
(* t-linear map t (x)_s Omega_{s/r} -> Omega_{t/r}, 1 (x) dy |-> d(g y), has *)
(* image the kernel of Omega_{t/r} -> Omega_{t/s}, which is onto: the        *)
(* sequence t (x)_s Omega_{s/r} -> Omega_{t/r} -> Omega_{t/s} -> 0 is exact. *)
(* The map comes from the universal property of t (x)_s Omega_{s/r}          *)
(* (BASE_CHANGE_KAHLER_MODULE_UNIVERSAL, by BASE_CHANGE_MODULE_UNIVERSAL of  *)
(* Algebra/tensor.ml), which also gives its image, the span of the d(g y);   *)
(* that is the kernel by the span form.                                      *)
(* ------------------------------------------------------------------------- *)

(* The universal property of t (x)_s Omega_{s/r} for a ring homomorphism     *)
(* g: s -> t: it is spanned by the 1 (x) dx, and an r-derivation D of s into *)
(* a t-module N is x |-> f(1 (x) dx) for a t-linear map f from               *)
(* t (x)_s Omega_{s/r} to N, whose image is the span of the D x.             *)
let MODULE_SPAN_BASE_CHANGE_KAHLER_D = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(s,t) g
        ==> module_span t (base_change_module (s,t) g (kahler_module (r,s) h))
             {pure_tensor s (algebra_module (s,t) g,kahler_module (r,s) h)
                          (ring_1 t) (kahler_d (r,s) h x) |
              x | x IN ring_carrier s} =
            group_carrier
             (FST(base_change_module (s,t) g (kahler_module (r,s) h)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[MODULE_SPAN_SUBSET_GEN] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`;
                 `kahler_module (r,s) (h:A->B)`]
    (MODULE_VAR_RULE BASE_CHANGE_MODULE_SPAN_UNIT)) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_BASE_CHANGE_MODULE;
               MODULE_KAHLER_MODULE] THEN
  MATCH_MP_TAC(SET_RULE `(t:A->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM MODULE_SPAN_KAHLER_D] THEN
  REWRITE_TAC[SET_RULE
   `{(f:B->C)((d:A->B) x) | x | x IN s} = IMAGE f {d x | x | x IN s}`] THEN
  MATCH_MP_TAC MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET THEN
  EXISTS_TAC `g:B->C` THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT]);;

let BASE_CHANGE_KAHLER_MODULE_UNIVERSAL = prove
 (`!r s t (h:A->B) (g:B->C) (N:D group#(C->D->D)) D.
        ring_homomorphism(s,t) g /\ module t N /\
        derivation (r,s) h (restrict_scalars g N) D
        ==> ?f. module_homomorphism t
                 (base_change_module (s,t) g (kahler_module (r,s) h),N) f /\
                (!w. w IN group_carrier(FST(kahler_module (r,s) h))
                     ==> f(pure_tensor s
                            (algebra_module (s,t) g,kahler_module (r,s) h)
                            (ring_1 t) w) =
                         kahler_lift (r,s) h (restrict_scalars g N) D w) /\
                (!x. x IN ring_carrier s
                     ==> f(pure_tensor s
                            (algebra_module (s,t) g,kahler_module (r,s) h)
                            (ring_1 t) (kahler_d (r,s) h x)) =
                         D x) /\
                group_image
                 (FST(base_change_module (s,t) g (kahler_module (r,s) h)),
                  FST N) f =
                module_span t N {D x | x | x IN ring_carrier s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `restrict_scalars (g:B->C) (N:D group#(C->D->D))`; `D:B->D`]
    KAHLER_LIFT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `t:C ring`; `g:B->C`; `kahler_module (r,s) (h:A->B)`;
    `N:D group#(C->D->D)`;
    `kahler_lift (r,s) (h:A->B) (restrict_scalars (g:B->C) N) (D:B->D)`]
   (MODULE_VAR_RULE BASE_CHANGE_MODULE_UNIVERSAL)) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; GSYM restrict_scalars; ETA_AX] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f") (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER; group_image;
               GSYM MODULE_SPAN_BASE_CHANGE_KAHLER_D] THEN
  USE_THEN "f" (fun th -> ASM_SIMP_TAC
   [MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `p /\ q /\ r ==> s <=> q ==> p /\ r ==> s`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) th;
    MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE; SUBSET; FORALL_IN_GSPEC;
    BASE_CHANGE_UNIT_IN_CARRIER; KAHLER_D_IN_CARRIER]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[o_THM; KAHLER_D_IN_CARRIER]);;

let KAHLER_MODULE_FIRST_FUNDAMENTAL_TENSOR = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) g
        ==> ?f. module_exactness t
                 (base_change_module (s,t) g (kahler_module (r,s) h),
                  kahler_module (r,t) (g o h),
                  kahler_module (s,t) g)
                 (f,kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                                (kahler_d (s,t) g)) /\
                module_epimorphism t
                 (kahler_module (r,t) (g o h),kahler_module (s,t) g)
                 (kahler_lift (r,t) (g o h) (kahler_module (s,t) g)
                              (kahler_d (s,t) g)) /\
                (!y. y IN ring_carrier s
                     ==> f(pure_tensor s
                            (algebra_module (s,t) g,kahler_module (r,s) h)
                            (ring_1 t) (kahler_d (r,s) h y)) =
                         kahler_d (r,t) (g o h) (g y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`]
    KAHLER_MODULE_FIRST_FUNDAMENTAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:B->C`;
    `kahler_module (r,t) ((g:B->C) o (h:A->B))`;
    `kahler_d (r,t) ((g:B->C) o (h:A->B)) o (g:B->C)`]
   BASE_CHANGE_KAHLER_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN EXISTS_TAC `t:C ring` THEN
    ASM_REWRITE_TAC[DERIVATION_KAHLER_D];
    REWRITE_TAC[o_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[module_exactness; MODULE_EPIMORPHISM_IMP_HOMOMORPHISM]);;

(* For t = s/j the map t (x)_s Omega_{s/r} -> Omega_{t/r} is onto, with      *)
(* kernel spanned by the 1 (x) dx, x IN j, the image of j/j^2. Since s -> t  *)
(* is onto, every element of t (x)_s M is 1 (x) x                            *)
(* (BASE_CHANGE_MODULE_RING_EPIMORPHISM of Algebra/tensor.ml), and the span  *)
(* form gives the kernel.                                                    *)
let KAHLER_MODULE_SECOND_FUNDAMENTAL_TENSOR = prove
 (`!r s (h:A->B) j.
        ring_homomorphism(r,s) h /\ ring_ideal s j
        ==> ?f. module_epimorphism (quotient_ring s j)
                 (base_change_module (s,quotient_ring s j) (ring_coset s j)
                                     (kahler_module (r,s) h),
                  kahler_module (r,quotient_ring s j) (ring_coset s j o h))
                 f /\
                (!x. x IN ring_carrier s
                     ==> f(pure_tensor s
                            (algebra_module (s,quotient_ring s j)
                                            (ring_coset s j),
                             kahler_module (r,s) h)
                            (ring_1(quotient_ring s j)) (kahler_d (r,s) h x)) =
                         kahler_d (r,quotient_ring s j) (ring_coset s j o h)
                                  (ring_coset s j x)) /\
                group_kernel
                 (FST(base_change_module (s,quotient_ring s j) (ring_coset s j)
                                         (kahler_module (r,s) h)),
                  FST(kahler_module (r,quotient_ring s j)
                                    (ring_coset s j o h))) f =
                module_span (quotient_ring s j)
                 (base_change_module (s,quotient_ring s j) (ring_coset s j)
                                     (kahler_module (r,s) h))
                 {pure_tensor s
                   (algebra_module (s,quotient_ring s j) (ring_coset s j),
                    kahler_module (r,s) h)
                   (ring_1(quotient_ring s j)) (kahler_d (r,s) h x) |
                  x | x IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN j ==> ring_coset s j x = ring_0(quotient_ring s (j:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    ASM_MESON_TAC[RING_COSET_EQ_IDEAL; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`]
    KAHLER_MODULE_SECOND_FUNDAMENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ker" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s (j:B->bool)`; `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_THEN(LABEL_TAC "u") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `quotient_ring s (j:B->bool)`; `h:A->B`;
    `ring_coset s (j:B->bool)`;
    `kahler_module (r,quotient_ring s j) (ring_coset s j o (h:A->B))`;
    `kahler_d (r,quotient_ring s j) (ring_coset s j o (h:A->B)) o
     ring_coset s j`]
   BASE_CHANGE_KAHLER_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `quotient_ring s (j:B->bool)` THEN
    ASM_REWRITE_TAC[DERIVATION_KAHLER_D];
    REWRITE_TAC[o_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f") (CONJUNCTS_THEN2
   (LABEL_TAC "lift") STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM MODULE_SPAN_KAHLER_D] THEN
    AP_TERM_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `p /\ q /\ r ==> s <=> r ==> p /\ q ==> s`]
     (MODULE_VAR_RULE BASE_CHANGE_MODULE_RING_EPIMORPHISM))) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(B->B)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC `w:(B->B)->bool` o MATCH_MP (SET_RULE
     `s = t ==> !x:(B->B)->bool. x IN s ==> x IN t`)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `IMAGE (f:A->B) s SUBSET t ==> x IN s ==> f x IN t`) THEN
    REWRITE_TAC[ETA_AX] THEN
    USE_THEN "u" (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `p /\ q /\ r ==> s <=> r ==> p /\ q ==> s`]
     MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET)) THEN
    DISCH_THEN(MP_TAC o SPEC `quotient_ring s (j:B->bool)`) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) (SPEC_ALL th))) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_BASE_CHANGE_MODULE;
                 MODULE_KAHLER_MODULE] THEN
    MATCH_MP_TAC(SET_RULE `(t:A->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_UNION; FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:B`; `z:(B->B)->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "u" (fun th -> ASM_SIMP_TAC[CONJUNCT2(GEN_REWRITE_RULE I
       [MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] th)]) THEN
      ASM_SIMP_TAC[MODULE_0_SMUL_GEN; MODULE_BASE_CHANGE_MODULE;
                   MODULE_KAHLER_MODULE; BASE_CHANGE_UNIT_IN_CARRIER;
                   MODULE_VAR_RULE MODULE_SPAN_CLOSED];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[BASE_CHANGE_UNIT_IN_CARRIER; MODULE_KAHLER_MODULE;
                   KAHLER_D_IN_CARRIER] THEN
      ASM SET_TAC[]];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN
      ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE];
      REWRITE_TAC[SET_RULE
       `s INTER t SUBSET u <=> !x:A. x IN t ==> x IN s ==> x IN u`] THEN
      REWRITE_TAC[FORALL_IN_GSPEC; group_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP DERIVATION_0 (SPEC_ALL DERIVATION_KAHLER_D)]]]);;

(* ------------------------------------------------------------------------- *)
(* Localization: S^-1 Omega_{s/r} = Omega_{S^-1 s/r} as S^-1 s-modules,      *)
(* with (dx)/1 |-> d(x/1). The map comes from the universal property of      *)
(* module_localization; its inverse from the derivation of S^-1 s extending  *)
(* x |-> (dx)/1.                                                             *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_LOCALIZATION = prove
 (`!r s (h:A->B) S.
        ring_homomorphism(r,s) h /\ ring_multsys s S
        ==> ?f. module_isomorphism (ring_localization s S)
                 (module_localization s S (kahler_module (r,s) h),
                  kahler_module (r,ring_localization s S)
                                (ring_fractionate s S o h)) f /\
                !x. x IN ring_carrier s
                    ==> f(module_fractionate s S (kahler_module (r,s) h)
                                             (kahler_d (r,s) h x)) =
                        kahler_d (r,ring_localization s S)
                                 (ring_fractionate s S o h)
                                 (ring_fractionate s S x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `kahler_module (r,s) (h:A->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(LABEL_TAC "mf") THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r:A ring`; `ring_localization s (S:B->bool)`;
    `h:A->B`; `ring_fractionate s S o (h:A->B)`;
    `ring_fractionate s (S:B->bool)`] KAHLER_LIFT_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `p /\ q /\ r /\ s ==> t <=> s ==> p /\ q /\ r ==> t`]
   MODULE_LOCALIZATION_UNIVERSAL)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `S:B->bool`;
    `module_localization s S (kahler_module (r,s) (h:A->B))`;
    `module_fractionate s S (kahler_module (r,s) (h:A->B)) o
     kahler_d (r,s) h`] RING_LOCALIZATION_DERIVATION_EXISTS) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D];
    DISCH_THEN(X_CHOOSE_THEN `D:(B#B->bool)->(((B->B)->bool)#B->bool)`
      STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC KAHLER_MODULE_UNIQUE_ALT THEN
  EXISTS_TAC `D:(B#B->bool)->(((B->B)->bool)#B->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DERIVATIONS_EQ_FROM_RING_LOCALIZATION THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `ring_fractionate s (S:B->bool) o (h:A->B)`;
      `kahler_module (r,ring_localization s S)
                     (ring_fractionate s S o (h:A->B))`] THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D;
                 KAHLER_D_IN_CARRIER] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC DERIVATION_COMPOSE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET_GEN] THEN
  ASM_SIMP_TAC[SUBSET; MODULE_LOCALIZATION_ELEMENT; MODULE_KAHLER_MODULE;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:((B->B)->bool)#B->bool`; `x:(B->B)->bool`; `a:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT; MODULE_KAHLER_MODULE] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
    MATCH_MP (MODULE_VAR_RULE MODULE_SPAN_CLOSED)) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [GSYM MODULE_SPAN_KAHLER_D]) THEN
  MATCH_MP_TAC(SET_RULE
   `IMAGE (f:A->B) s SUBSET t ==> x IN s ==> f x IN t`) THEN
  REWRITE_TAC[ETA_AX] THEN
  USE_THEN "mf" (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `p /\ q /\ r ==> s <=> r ==> p /\ q ==> s`]
   MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET)) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_localization s (S:B->bool)`) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
    (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) (SPEC_ALL th))) THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `ring_fractionate s (S:B->bool) y` THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Base change. For r-algebras s and r', and s' = s (x)_r r' as an           *)
(* r'-algebra, Omega_{s'/r'} = s' (x)_s Omega_{s/r}, with                    *)
(* 1 (x) dx |-> d(x (x) 1). The inverse comes from the r'-derivation of s'   *)
(* into s' (x)_s Omega_{s/r} that extends x |-> 1 (x) dx                     *)
(* (TENSOR_RING_DERIVATION_EXISTS).                                          *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_BASE_CHANGE = prove
 (`!r s r' (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,r') k
        ==> ?f. module_isomorphism (tensor_ring (r,s,r') (h,k))
                 (base_change_module (s,tensor_ring (r,s,r') (h,k))
                    (tensor_ring_inl (r,s,r') (h,k)) (kahler_module (r,s) h),
                  kahler_module (r',tensor_ring (r,s,r') (h,k))
                    (tensor_ring_inr (r,s,r') (h,k))) f /\
                !x. x IN ring_carrier s
                    ==> f(pure_tensor s
                           (algebra_module (s,tensor_ring (r,s,r') (h,k))
                              (tensor_ring_inl (r,s,r') (h,k)),
                            kahler_module (r,s) h)
                           (ring_1(tensor_ring (r,s,r') (h,k)))
                           (kahler_d (r,s) h x)) =
                        kahler_d (r',tensor_ring (r,s,r') (h,k))
                          (tensor_ring_inr (r,s,r') (h,k))
                          (tensor_ring_inl (r,s,r') (h,k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `tensor_ring (r,s,r') (h:A->B,k:A->C)`;
    `h:A->B`; `tensor_ring_inl (r,s,r') (h:A->B,k:A->C)`;
    `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                   (tensor_ring_inr (r,s,r') (h,k))`;
    `kahler_d (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
              (tensor_ring_inr (r,s,r') (h,k)) o
     tensor_ring_inl (r,s,r') (h,k)`]
   BASE_CHANGE_KAHLER_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DERIVATION_RESTRICT THEN
    EXISTS_TAC `tensor_ring (r,s,r') (h:A->B,k:A->C)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:C`,`:R`; `:D`,`:C`] DERIVATION_BASE_SUBSET) THEN
    MAP_EVERY EXISTS_TAC
     [`r':C ring`; `tensor_ring_inr (r,s,r') (h:A->B,k:A->C)`] THEN
    REWRITE_TAC[DERIVATION_KAHLER_D; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[TENSOR_RING_INL_INR] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[o_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o CONJUNCT1))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `r':C ring`; `h:A->B`; `k:A->C`;
    `base_change_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
       (tensor_ring_inl (r,s,r') (h,k)) (kahler_module (r,s) h)`;
    `pure_tensor s
       (algebra_module (s,tensor_ring (r,s,r') (h:A->B,k:A->C))
                       (tensor_ring_inl (r,s,r') (h,k)),
        kahler_module (r,s) h)
       (ring_1(tensor_ring (r,s,r') (h,k))) o
     kahler_d (r,s) h`]
   TENSOR_RING_DERIVATION_EXISTS) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE; o_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DERIVATION_COMPOSE THEN
    EXISTS_TAC `kahler_module (r,s) (h:A->B)` THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D;
                 MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT];
    DISCH_THEN(X_CHOOSE_THEN
     `D:((B#C->A)->bool)->((((B#C->A)->bool)#((B->B)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC KAHLER_MODULE_UNIQUE_ALT THEN EXISTS_TAC
   `D:((B#C->A)->bool)->((((B#C->A)->bool)#((B->B)->bool)->B)->bool)` THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DERIVATIONS_EQ_FROM_TENSOR_RING THEN
    EXISTS_TAC `kahler_module (r',tensor_ring (r,s,r') (h:A->B,k:A->C))
                              (tensor_ring_inr (r,s,r') (h,k))` THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[MODULE_KAHLER_MODULE; DERIVATION_KAHLER_D] THEN
    REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC DERIVATION_COMPOSE THEN
    ASM_MESON_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE];
    MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET_GEN] THEN
    W(MP_TAC o PART_MATCH (rand o rand) MODULE_SPAN_BASE_CHANGE_KAHLER_D o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `tensor_ring_inl (r,s,r') (h:A->B,k:A->C) x` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobian presentation. For a ring homomorphism q: r[X_s] -> t, the    *)
(* base change t (x) Omega_{r[X_s]/r} is free on the 1 (x) dX_v, with        *)
(* 1 (x) dp |-> (q(partial p/partial X_v))_v: the isomorphism is the base    *)
(* change of that of KAHLER_MODULE_POLY_RING_PARTIAL, followed by            *)
(* t (x) r[X_s]^(s) = t^(s) (BASE_CHANGE_FREE_MODULE_MAP).                   *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_KAHLER_MODULE_POLY_RING = prove
 (`!r (s:V->bool) t (q:((V->num)->A)->T).
        ring_homomorphism(poly_ring r s,t) q
        ==> ?c. module_isomorphism t
                 (base_change_module (poly_ring r s,t) q
                   (kahler_module (r,poly_ring r s) (poly_const r)),
                  free_module t s) c /\
                !p. p IN ring_carrier(poly_ring r s)
                    ==> c(pure_tensor (poly_ring r s)
                           (algebra_module (poly_ring r s,t) q,
                            kahler_module (r,poly_ring r s) (poly_const r))
                           (ring_1 t)
                           (kahler_d (r,poly_ring r s) (poly_const r) p)) =
                        free_module_map s q (\v. powser_pderiv r v p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] KAHLER_MODULE_POLY_RING_PARTIAL) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`;
                 `q:((V->num)->A)->T`; `s:V->bool`]
    BASE_CHANGE_FREE_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ps:((T#(V->(V->num)->A)->(V->num)->A)->bool)->V->T` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`; `q:((V->num)->A)->T`;
    `kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))`;
    `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
    `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)`]
   MODULE_ISOMORPHISM_BASE_CHANGE_MAP) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`; `t:T ring`; `q:((V->num)->A)->T`;
    `kahler_module (r,poly_ring r (s:V->bool)) (poly_const (r:A ring))`;
    `free_module (poly_ring (r:A ring) (s:V->bool)) s`;
    `f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A)`]
   (MODULE_VAR_RULE BASE_CHANGE_MAP)) THEN
  ASM_SIMP_TAC[MODULE_KAHLER_MODULE; MODULE_FREE_MODULE;
               MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(ps:((T#(V->(V->num)->A)->(V->num)->A)->bool)->V->T) o
    base_change_map (poly_ring (r:A ring) (s:V->bool),t) (q:((V->num)->A)->T)
     (kahler_module (r,poly_ring r s) (poly_const r),
      free_module (poly_ring r s) s)
     (f:((((V->num)->A)->((V->num)->A))->bool)->(V->(V->num)->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (poly_ring (r:A ring) (s:V->bool),t)
                 (q:((V->num)->A)->T) (free_module (poly_ring r s) s)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `kahler_d (r,poly_ring r (s:V->bool)) (poly_const r) (p:(V->num)->A) IN
    group_carrier(FST(kahler_module (r,poly_ring r s) (poly_const r)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[DERIVATION_KAHLER_D; DERIVATION_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (s:V->bool) (\v. powser_pderiv (r:A ring) v (p:(V->num)->A)) IN
    group_carrier(FST(free_module (poly_ring r s) s))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER;
                  MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_module_map s (q:((V->num)->A)->T)
     (RESTRICTION (s:V->bool) (\v. powser_pderiv (r:A ring) v (p:(V->num)->A)))
    IN group_carrier(FST(free_module t s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_MODULE_MAP_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (s:V->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; GEN_ALL(MATCH_MP MODULE_1_SMUL_GEN
                                (SPEC_ALL MODULE_FREE_MODULE))] THEN
  REWRITE_TAC[free_module_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  MESON_TAC[]);;

(* With the tensor form of the second fundamental sequence this presents     *)
(* Omega_{t/r} for t = r[X_s]/j: the quotient of the free t-module on the    *)
(* dX_v by the span of the reduced gradients of the p IN j. The map is the   *)
(* epimorphism of that sequence carried along the isomorphism above          *)
(* (MODULE_EPIMORPHISM_ISOMORPHISM_FACTOR).                                  *)
let KAHLER_MODULE_JACOBIAN = prove
 (`!(r:A ring) (s:V->bool) j.
        ring_ideal (poly_ring r s) j
        ==> ?f. module_epimorphism (quotient_ring (poly_ring r s) j)
                 (free_module (quotient_ring (poly_ring r s) j) s,
                  kahler_module (r,quotient_ring (poly_ring r s) j)
                                (ring_coset (poly_ring r s) j o poly_const r))
                 f /\
                (!v. v IN s
                     ==> f(free_module_basis (quotient_ring (poly_ring r s) j)
                                             s v) =
                         kahler_d (r,quotient_ring (poly_ring r s) j)
                                  (ring_coset (poly_ring r s) j o poly_const r)
                                  (ring_coset (poly_ring r s) j
                                              (poly_var r v))) /\
                group_kernel
                 (FST(free_module (quotient_ring (poly_ring r s) j) s),
                  FST(kahler_module (r,quotient_ring (poly_ring r s) j)
                        (ring_coset (poly_ring r s) j o poly_const r))) f =
                module_span (quotient_ring (poly_ring r s) j)
                 (free_module (quotient_ring (poly_ring r s) j) s)
                 {free_module_map s (ring_coset (poly_ring r s) j)
                                    (\v. powser_pderiv r v p) |
                  p | p IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `j:((V->num)->A)->bool`]
    KAHLER_MODULE_SECOND_FUNDAMENTAL_TENSOR) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                             (j:((V->num)->A)->bool)`]
    BASE_CHANGE_KAHLER_MODULE_POLY_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
                 `quotient_ring (poly_ring (r:A ring) (s:V->bool))
                                (j:((V->num)->A)->bool)`;
                 `ring_coset (poly_ring (r:A ring) (s:V->bool))
                             (j:((V->num)->A)->bool)`]
    DERIVATION_POLY_PARTIALS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; LEFT_IMP_EXISTS_THM] THEN
  DISCH_THEN(LABEL_TAC "e" o CONJUNCT2) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "cv")) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g")
   (CONJUNCTS_THEN2 (LABEL_TAC "gv") (LABEL_TAC "ker"))) THEN
  USE_THEN "g" (fun g -> USE_THEN "c" (fun c ->
    MP_TAC(MATCH_MP MODULE_EPIMORPHISM_ISOMORPHISM_FACTOR (CONJ c g)))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    REMOVE_THEN "cv" (MP_TAC o SPEC `poly_var r (v:V):(V->num)->A`) THEN
    ASM_REWRITE_TAC[POLY_VAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[POLY_VAR; BASE_CHANGE_UNIT_IN_CARRIER; MODULE_KAHLER_MODULE;
                 KAHLER_D_IN_CARRIER];
    USE_THEN "c" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP (ONCE_REWRITE_RULE
       [TAUT `p /\ q /\ r ==> s <=> q ==> p /\ r ==> s`]
       MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN)
       (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)) o lhand o snd)) THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_KAHLER_MODULE; SUBSET;
                 FORALL_IN_GSPEC; BASE_CHANGE_UNIT_IN_CARRIER;
                 KAHLER_D_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM]]);;

(* The same presentation from generators of the ideal: for any set ps of     *)
(* polynomials, Omega of r[X_s]/(ps) over r is the quotient of the free      *)
(* module on the dX_v by the span of the reduced gradients of the members of *)
(* ps (for finite s and ps, the rows of the Jacobian matrix). The gradients  *)
(* of the ideal and of its generators have the same span                     *)
(* (MODULE_SPAN_DERIVATION_IDEAL_GENERATED).                                 *)
let KAHLER_MODULE_POLY_QUOTIENT = prove
 (`!(r:A ring) (s:V->bool) ps.
        ?f. module_epimorphism (poly_quotient r s ps)
             (free_module (poly_quotient r s ps) s,
              kahler_module (r,poly_quotient r s ps)
                            (poly_quotient_const r s ps)) f /\
            (!v. v IN s
                 ==> f(free_module_basis (poly_quotient r s ps) s v) =
                     kahler_d (r,poly_quotient r s ps)
                              (poly_quotient_const r s ps)
                              (poly_quotient_var r s ps v)) /\
            group_kernel
             (FST(free_module (poly_quotient r s ps) s),
              FST(kahler_module (r,poly_quotient r s ps)
                                (poly_quotient_const r s ps))) f =
            module_span (poly_quotient r s ps)
             (free_module (poly_quotient r s ps) s)
             {free_module_map s
               (ring_coset (poly_ring r s)
                           (ideal_generated (poly_ring r s) ps))
               (\v. powser_pderiv r v p) |
              p | p IN ps /\ p IN ring_carrier(poly_ring r s)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var] THEN
  ABBREV_TAC `j = ideal_generated (poly_ring (r:A ring) (s:V->bool)) ps` THEN
  SUBGOAL_THEN `ring_ideal (poly_ring (r:A ring) (s:V->bool)) j`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `j:((V->num)->A)->bool`]
    KAHLER_MODULE_JACOBIAN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP MODULE_SPAN_RESTRICT_SCALARS th)]) THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (s:V->bool)`;
    `poly_const (r:A ring):A->(V->num)->A`;
    `restrict_scalars (ring_coset (poly_ring (r:A ring) (s:V->bool)) j)
       (free_module (quotient_ring (poly_ring r s) j) s)`;
    `\p. free_module_map s (ring_coset (poly_ring (r:A ring) (s:V->bool)) j)
                           (\v. powser_pderiv r v p)`;
    `ps:((V->num)->A)->bool`]
    MODULE_SPAN_DERIVATION_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[DERIVATION_POLY_PARTIALS] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `quotient_ring (poly_ring (r:A ring) (s:V->bool)) j` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    REWRITE_TAC[RESTRICT_SCALARS] THEN X_GEN_TAC `a:(V->num)->A` THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_coset (poly_ring (r:A ring) (s:V->bool)) j a =
                  ring_0 (quotient_ring (poly_ring r s) j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
      ASM_MESON_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
        MODULE_0_SMUL_GEN) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE]]]);;

(* ------------------------------------------------------------------------- *)
(* Field extensions. For a separable algebraic field extension l/k the       *)
(* module Omega_{l/k} is trivial: the minimal polynomial p of an element x   *)
(* has p'(x) nonzero (POLY_SEPARABLE_ROOT_DERIV of Library/fieldtheory.ml).  *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION = prove
 (`!k l (h:A->B).
        separable_extension (k,l) h
        ==> trivial_group(FST(kahler_module (k,l) h))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[separable_extension; separable_element; algebraic_extension] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_SIMPLE_ROOTS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  EXISTS_TAC `minimal_polynomial (k,l) (h:A->B) x` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `minimal_polynomial (k,l) (h:A->B) x`; `x:B`]
    POLY_SEPARABLE_ROOT_DERIV) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[poly_eval; GSYM(MATCH_MP POLY_EXTEND_EVALUATE th)]) THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_VANISHES;
               FIELD_UNIT; POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* A finite field extension l/k is separable if and only if Omega_{l/k} is   *)
(* trivial. One direction is TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION. For  *)
(* the other, let K be the separable closure of k in l. If K is not l, then  *)
(* l is M(z) for a subfield M containing K and some z not in M               *)
(* (SUBFIELD_GENERATED_FINITE_SIMPLE_STEP of Library/fieldtheory.ml). Some   *)
(* power z^(p^n) is separable over k, so it lies in K and hence in M; as z   *)
(* is not in M, it is not separable over M, and its minimal polynomial f     *)
(* over M has f' = 0. Then p |-> p'(z) is a derivation of M[t] over M, into  *)
(* l through the evaluation at z, that kills the multiples of f, the kernel  *)
(* of the evaluation; so it descends to a derivation of l = M[z] over M with *)
(* value 1 at z (DERIVATION_EPIMORPHISM_DESCENT; lemma1 of the proof). So    *)
(* Omega_{l/M} is not trivial, and neither is Omega_{l/k}                    *)
(* (TRIVIAL_KAHLER_MODULE_BASE_SUBSET).                                      *)
(* ------------------------------------------------------------------------- *)

let SEPARABLE_EXTENSION_EQ_TRIVIAL_KAHLER_MODULE = prove
 (`!k (l:B ring) (h:A->B).
        finite_extension (k,l) h
        ==> (separable_extension (k,l) h <=>
             trivial_group(FST(kahler_module (k,l) h)))`,
  let lemma1 = prove
   (`!(k:B ring) l z.
          field_extension (k,l) I /\ z IN ring_carrier l /\
          algebraic_over (k,l) I z /\
          subring_generated l (z INSERT ring_carrier k) = l /\
          poly_deriv k (minimal_polynomial (k,l) I z) = poly_0 k
          ==> ~trivial_group(FST(kahler_module (k,l) I))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ABBREV_TAC `ev = poly_extend (k,l) I (\v:1. (z:B))` THEN
    SUBGOAL_THEN
     `ring_epimorphism (poly_ring k (:1),l) (ev:((1->num)->B)->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_epimorphism] THEN EXPAND_TAC "ev" THEN
      ASM_SIMP_TAC[IMAGE_POLY_EXTEND; RING_HOMOMORPHISM_POLY_EXTEND;
                   IMAGE_I] THEN
      ASM_REWRITE_TAC[SET_RULE
       `IMAGE (\v:1. (z:B)) (:1) UNION s = z INSERT s`];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `derivation (k,poly_ring k (:1)) (poly_const k)
        (restrict_scalars (ev:((1->num)->B)->B) (ring_module l))
        (ev o powser_pderiv k one)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DERIVATION_COMPOSE THEN
      EXISTS_TAC `ring_module(poly_ring (k:B ring) (:1))` THEN
      REWRITE_TAC[MODULE_RING_MODULE; DERIVATION_POLY_PDERIV] THEN
      REWRITE_TAC[module_homomorphism; RESTRICT_SCALARS; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                   RING_ADDITIVE_GROUP] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `poly_ring (k:B ring) (:1)`; `l:B ring`;
      `poly_const k:B->(1->num)->B`; `ev:((1->num)->B)->B`; `I:B->B`;
      `ring_module (l:B ring)`;
      `(ev:((1->num)->B)->B) o powser_pderiv k one`]
     DERIVATION_EPIMORPHISM_DESCENT) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; NOT_IMP] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN ASM_SIMP_TAC[POLY_EXTEND_CONST; I_THM];
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `p:(1->num)->B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `z:B`; `p:(1->num)->B`]
        MINIMAL_POLYNOMIAL_DIVIDES) THEN
      ASM_REWRITE_TAC[ring_divides; RIGHT_AND_EXISTS_THM;
                      LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `q:(1->num)->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_MUL) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`minimal_polynomial (k,l) I (z:B)`; `q:(1->num)->B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[RESTRICT_SCALARS; RING_MODULE; RING_ADDITIVE_GROUP;
                      o_THM; POWSER_PDERIV_UNIVARIATE] THEN
      SUBGOAL_THEN
       `(ev:((1->num)->B)->B) (minimal_polynomial (k,l) I (z:B)) =
        ring_0 l /\
        ev(poly_0 k) = ring_0 l`
       (fun th -> REWRITE_TAC[th])
      THENL
       [EXPAND_TAC "ev" THEN
        ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_VANISHES; POLY_EXTEND_0];
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_mul r (ring_0 r) a) (ring_mul r b (ring_0 r)) =
        ring_0(r:B ring)`) THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_DERIV_IN_CARRIER];
      DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:B ring`; `l:B ring`; `I:B->B`; `ring_module(l:B ring)`;
                     `D:B->B`; `z:B`] DERIVATION_TRIVIAL_KAHLER_MODULE) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE;
                      RING_ADDITIVE_GROUP] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `poly_var k one:(1->num)->B`) THEN
      REWRITE_TAC[POLY_VAR; IN_UNIV; o_THM; POWSER_PDERIV_VAR] THEN
      EXPAND_TAC "ev" THEN ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_1] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL]]) in
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
  ASM_SIMP_TAC[SEPARABLE_EXTENSION_EQ_SEPARABLE_CLOSURE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_carrier l:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_REFL; SUBSET_REFL] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `separable_closure (k,l) (h:A->B)`; `b:B->bool`]
    SUBFIELD_GENERATED_FINITE_SIMPLE_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool`
     (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `m = subfield_generated l (t:B->bool)` THEN
  SUBGOAL_THEN
   `field_extension (m,l) (I:B->B) /\ field m /\ ring_carrier m = t /\
    ring_char m = ring_char(l:B ring) /\ algebraic_over (m,l) I z`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
      ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension]] THEN
    EXPAND_TAC "m" THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~separable_element (m,l) I (z:B)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `l:B ring` INTEGRAL_DOMAIN_CHAR) THEN
    SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)`
    SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SEPARABLE_EXTENSION_CHAR0;
                    SEPARABLE_EXTENSION_EQ_SEPARABLE_CLOSURE];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`]
      SEPARABLE_ELEMENT_POW_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[algebraic_extension];
      DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
    MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `z:B`; `n:num`]
      SEPARABLE_ELEMENT_POW_IN_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    ASM_MESON_TAC[SUBSET; IN_SEPARABLE_CLOSURE; RING_POW];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `z:B`] lemma1) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `z:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED];
    MP_TAC(ISPECL [`I:B->B`; `m:B ring`; `l:B ring`; `z:B`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_MESON_TAC[POLY_SEPARABLE_EQ_DERIV_NONZERO; separable_element];
    MATCH_MP_TAC TRIVIAL_KAHLER_MODULE_BASE_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Purely transcendental extensions. A field generated by the image of a     *)
(* ring monomorphism f: r -> l is the fraction field of r                    *)
(* (FRACTION_RING_SUBFIELD_GENERATED of Library/fieldtheory.ml). So if l =   *)
(* k(s) with s algebraically independent over k, l is the fraction field of  *)
(* k[X_s], and Omega_{l/k} is free on the dx, x IN s.                        *)
(* ------------------------------------------------------------------------- *)

let KAHLER_MODULE_PURELY_TRANSCENDENTAL = prove
 (`!k l (h:A->B) s.
        field_extension (k,l) h /\ algebraically_independent (k,l) h s /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l
        ==> ?f. module_isomorphism l
                 (kahler_module (k,l) h,free_module l s) f /\
                !x. x IN s
                    ==> f(kahler_d (k,l) h x) = free_module_basis l s x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(!x. x IN s ==> x IN ring_carrier l) /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `s:B->bool`; `h:A->B`]
    RING_MONOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (s:B->bool)`; `l:B ring`;
                 `poly_extend (k,l) (h:A->B) (\x. x)`]
    FRACTION_RING_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`;
                   `\x:B. x`] IMAGE_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IMAGE_ID] THEN ONCE_REWRITE_TAC[UNION_COMM] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC SUBFIELDS_GENERATED_EQ THEN X_GEN_TAC `t:B->bool` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SUBGOAL_THEN
     `ring_carrier l INTER
      ring_carrier(subring_generated l
                    (IMAGE (h:A->B) (ring_carrier k) UNION s)) =
      ring_carrier(subring_generated l (IMAGE h (ring_carrier k) UNION s))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SET_RULE `t INTER s = s <=> (s:B->bool) SUBSET t`;
                  RING_CARRIER_SUBRING_GENERATED_SUBSET];
      ASM_SIMP_TAC[SUBRING_GENERATED_MINIMAL_EQ]];
    ALL_TAC] THEN
  REWRITE_TAC[fraction_ring; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((((B->num)->A)#((B->num)->A))->bool)->B`
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `g':B->((((B->num)->A)#((B->num)->A))->bool)`
       STRIP_ASSUME_TAC)
     (LABEL_TAC "g"))) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> (g':B->((((B->num)->A)#((B->num)->A))->bool)) ((h:A->B) c) =
             ring_fractionate (poly_ring k s)
               {a | ring_regular (poly_ring k s) a} (poly_const k c)) /\
    (!x. x IN s
         ==> g' x =
             ring_fractionate (poly_ring (k:A ring) s)
               {a | ring_regular (poly_ring k s) a} (poly_var k x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [X_GEN_TAC `c:A`; X_GEN_TAC `x:B`] THEN DISCH_TAC THENL
     [REMOVE_THEN "g" (MP_TAC o SPEC `poly_const k (c:A):(B->num)->A`);
      REMOVE_THEN "g" (MP_TAC o SPEC `poly_var k (x:B):(B->num)->A`)] THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR; POLY_EXTEND_CONST; POLY_EXTEND_VAR] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR;
                 POLY_CONST; POLY_VAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->bool`; `\x:B. x`]
    KAHLER_MODULE_FREE_BASIS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`D:B->((B->B)->bool)`; `D':B->((B->B)->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `kahler_module (k,l) (h:A->B)`; `D:B->((B->B)->bool)`;
                   `D':B->((B->B)->bool)`]
                     SUBFIELD_OF_DERIVATION_EQUALITIES) THEN
    ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `{x | x IN ring_carrier l /\
                         (D:B->((B->B)->bool)) x = D' x}`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION s`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      DERIVATION_ASM_SIMP_TAC[];
      SET_TAC[]]] THEN
  SUBGOAL_THEN
   `module (ring_localization (poly_ring (k:A ring) (s:B->bool))
                              {a | ring_regular (poly_ring k s) a})
           (restrict_scalars g (free_module (l:B ring) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?D. derivation (k,poly_ring k s) (poly_const k)
         (restrict_scalars
           (ring_fractionate (poly_ring k s)
             {a | ring_regular (poly_ring k s) a})
           (restrict_scalars g (free_module l s))) D /\
        !x:B. x IN s
              ==> D(poly_var (k:A ring) x) = free_module_basis (l:B ring) s x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_DERIVATION_EXISTS THEN
    SIMP_TAC[RESTRICT_SCALARS; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC
     `ring_localization (poly_ring (k:A ring) (s:B->bool))
                        {a | ring_regular (poly_ring k s) a}` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    RING_LOCALIZATION_DERIVATION_EXISTS)) THEN
  ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(D1:((((B->num)->A)#((B->num)->A))->bool)->(B->B)) o
    (g':B->((((B->num)->A)#((B->num)->A))->bool))` THEN
  ASM_SIMP_TAC[o_THM; POLY_VAR] THEN REWRITE_TAC[derivation; o_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  DERIVATION_ASM_SIMP_TAC[POLY_CONST]);;
