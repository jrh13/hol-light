(* ========================================================================= *)
(* Integral dependence with modules and algebras (Atiyah-Macdonald,          *)
(* Introduction to Commutative Algebra): finite algebras, integrality over   *)
(* an ideal, going down.                                                     *)
(*                                                                           *)
(* The file continues ANT/integral.ml, which has integral_element,           *)
(* integral_extension and integrally_closed with their theory in terms of    *)
(* rings alone (lying over and going up are in ANT/integral_primes.ml, which *)
(* this file does not need). One notion is defined here:                     *)
(*                                                                           *)
(*   integral_over_ideal (r,s) h j x   <=> x is a root of a monic polynomial *)
(*                                         over r, mapped into s by h, whose *)
(*                                         coefficients below the leading    *)
(*                                         one lie in j                      *)
(*                                                                           *)
(* Main results: the determinant trick for a faithful module, by the         *)
(* Cayley-Hamilton theorem for modules (INTEGRAL_EXTENSION_FAITHFUL_MODULE), *)
(* so that a finite algebra is an integral extension; the finiteness         *)
(* conditions for integral elements, and an algebra is finite iff it is      *)
(* integral and of finite type (FINITE_ALGEBRA_EQ_INTEGRAL_FINITE_TYPE); for *)
(* an integral extension the elements integral over an ideal j are those of  *)
(* the radical of the extension of j (INTEGRAL_OVER_IDEAL_EQ_RADICAL), and   *)
(* for any homomorphism those of the radical of the extension of j to the    *)
(* integral closure (INTEGRAL_OVER_IDEAL_EQ_RADICAL_INTEGRAL_CLOSURE); the   *)
(* minimal polynomial over an integrally closed domain; going down           *)
(* (INTEGRAL_EXTENSION_GOING_DOWN).                                          *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/field_modules.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Algebra/algebras.ml";;

(* ------------------------------------------------------------------------- *)
(* The determinant trick, in a general form: if an s-module M is faithful    *)
(* and finitely generated as an r-module, by restriction of scalars along h, *)
(* then every element of s is integral over r. Cayley-Hamilton for the       *)
(* action of x on M (MODULE_CAYLEY_HAMILTON of Algebra/linear_algebra.ml)    *)
(* gives a monic polynomial over r whose value at x annihilates M. With      *)
(* M = s: a finite r-algebra is integral over r.                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) G (e:B->C->C).
        ring_homomorphism(r,s) h /\ module s (G,e) /\
        module_annihilator s (G,e) = {ring_0 s} /\
        finitely_generated_module r (G,\a. e (h a))
        ==> integral_extension (r,s) h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[integral_extension] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [FINITELY_GENERATED_MODULE_PAIR]) THEN
  SUBGOAL_THEN `module r (G:C group,(\a:A. (e:B->C->C) (h a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a:A. (e:B->C->C) ((h:A->B) a)`;
                 `(e:B->C->C) x`; `b:C->bool`] MODULE_CAYLEY_HAMILTON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC)] THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT] THEN
  MAP_EVERY EXISTS_TAC [`CARD(b:C->bool)`; `c:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum s (0..CARD(b:C->bool))
     (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s x i)) IN
    module_annihilator s (G:C group,e)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM; RING_SUM] THEN
  X_GEN_TAC `m:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`; `0..CARD(b:C->bool)`;
                 `\i. ring_mul s ((h:A->B)((c:num->A) i)) (ring_pow s x i)`;
                 `m:C`] MODULE_RING_SUM_SMUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`; `x:B`; `m:C`]
    MODULE_ITER_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_POW; MATCH_MP MODULE_MUL_SMUL
   (ASSUME `module s (G:C group,e:B->C->C)`)]);;

let FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B). finite_algebra (r,s) h ==> integral_extension (r,s) h`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_additive_group s:B group`; `ring_mul s:B->B->B`]
    INTEGRAL_EXTENSION_FAITHFUL_MODULE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
              REWRITE_RULE[ring_module] MODULE_ANNIHILATOR_RING_MODULE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module; ETA_AX]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras and integral elements. Integral elements x_1, ..., x_n    *)
(* generate, with the image of r, a subring t that is a finite r-algebra:    *)
(* INTEGRAL_SPAN_FINITE_SET of ANT/integral.ml, applied inside t, gives a    *)
(* finite span in t that contains 1 and is stable under the x_i, so it is    *)
(* stable under t and is all of t. Hence adjoining to a subring that is a    *)
(* finite r-algebra an element integral over it gives a finite r-algebra     *)
(* again, by transitivity. And s is finite over r iff it is integral over r  *)
(* and of finite type.                                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL = prove
 (`!r s (h:A->B) k.
        ring_homomorphism(r,s) h /\ FINITE k /\
        (!x. x IN k ==> integral_element (r,s) h x)
        ==> finite_algebra
             (r,subring_generated s (k UNION IMAGE h (ring_carrier r))) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `k UNION IMAGE (h:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated s (k UNION IMAGE h (ring_carrier r)))`
  MP_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SUBSET] THEN
    ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    REWRITE_TAC[UNION_SUBSET] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subring_generated s (k UNION IMAGE (h:A->B) (ring_carrier r))`;
    `h:A->B`; `k:B->bool`] INTEGRAL_SPAN_FINITE_SET) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
     `ring_carrier(subring_generated s
                    (k UNION IMAGE (h:A->B) (ring_carrier r)))`;
     `x:B`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                    SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `k UNION IMAGE (h:A->B) (ring_carrier r)`; `g:B->bool`]
    RING_SPAN_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `g:B->bool`; `k:B->bool`]
    RING_SPAN_MUL_SUBRING_GENERATED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  EXISTS_TAC `g:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `r:A ring`;
     `subring_generated s (k UNION IMAGE (h:A->B) (ring_carrier r))`;
     `g:B->bool`] RING_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN ring_carrier s /\ x = ring_mul s x (ring_1 s:B)`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THENL
     [ASM_MESON_TAC[RING_MUL_RID; REWRITE_RULE[SUBSET]
                     RING_CARRIER_SUBRING_GENERATED_SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let FINITE_ALGEBRA_ADJOIN_INTEGRAL = prove
 (`!r s (h:A->B) t x.
        finite_algebra (r,subring_generated s t) h /\
        integral_element (subring_generated s t,s) I x
        ==> finite_algebra (r,subring_generated s (x INSERT t)) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated s t:B ring`; `s:B ring`; `I:B->B`;
                 `{x:B}`] FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               FINITE_SING; IN_SING; IMAGE_I; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[SET_RULE `{x:B} UNION s = x INSERT s`;
              SUBRING_GENERATED_INSERT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`;
                 `subring_generated s (x INSERT t):B ring`; `h:A->B`; `I:B->B`]
    FINITE_ALGEBRA_TRANS) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

let FINITE_ALGEBRA_EQ_INTEGRAL_FINITE_TYPE = prove
 (`!r s (h:A->B).
        finite_algebra (r,s) h <=>
        integral_extension (r,s) h /\ finite_type_algebra (r,s) h`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
             FINITE_IMP_FINITE_TYPE_ALGEBRA];
    REWRITE_TAC[finite_type_algebra] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:B->bool` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `k:B->bool`]
      FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
    ONCE_REWRITE_TAC[UNION_COMM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[integral_extension]) THEN
    ASM_MESON_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* For a monic polynomial f of degree n the quotient r[x]/(f) is a finite    *)
(* r-algebra: the classes of 1, x, ..., x^(n-1) are a basis of it            *)
(* (MODULE_BASIS_POLY_QUOTIENT_MONIC of Algebra/algebras.ml).                *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_POLY_QUOTIENT_MONIC = prove
 (`!(r:A ring) f.
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f
        ==> finite_algebra(r,poly_quotient r (:1) {f})
              (poly_quotient_const r (:1) {f})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`]
    MODULE_BASIS_POLY_QUOTIENT_MONIC) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  REWRITE_TAC[finite_algebra; POLY_QUOTIENT; finitely_generated_module] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element of a subring that is a finite r-algebra is integral over r;    *)
(* and so is x if the subring generated by x and the image of r has a        *)
(* faithful module that is finitely generated as an r-module, for a module   *)
(* of any type.                                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING = prove
 (`!r s (h:A->B) t x.
        finite_algebra (r,subring_generated s t) h /\
        x IN ring_carrier(subring_generated s t)
        ==> integral_element (r,s) h x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ALGEBRA_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_carrier(subring_generated s t):B->bool`; `x:B`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`]
    FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  ASM_SIMP_TAC[integral_extension; finite_algebra]);;

let INTEGRAL_ELEMENT_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) x G (e:B->C->C).
        ring_homomorphism(r,s) h /\ x IN ring_carrier s /\
        module (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
               (G,e) /\
        module_annihilator
          (subring_generated s (x INSERT IMAGE h (ring_carrier r))) (G,e) =
        {ring_0 s} /\
        finitely_generated_module r (G,\a. e (h a))
        ==> integral_element (r,s) h x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = (x:B) INSERT IMAGE (h:A->B) (ring_carrier r)` THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier(subring_generated s t) /\
    IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier(subring_generated s t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INSERT_SUBSET] THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_carrier(subring_generated s t):B->bool`; `x:B`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`;
                 `G:C group`; `e:B->C->C`]
    INTEGRAL_EXTENSION_FAITHFUL_MODULE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; integral_extension] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The equivalent conditions for x to be integral over r, with r[x] the      *)
(* subring generated by x and the image of r: r[x] is a finite r-algebra; x  *)
(* lies in a subring that is a finite r-algebra; there is a faithful         *)
(* r[x]-module finitely generated as an r-module.                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h /\ x IN ring_carrier s
        ==> (integral_element (r,s) h x <=>
             finite_algebra
              (r,subring_generated s (x INSERT IMAGE h (ring_carrier r))) h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `{x:B}`]
      FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[SET_RULE `{x:B} UNION t = x INSERT t`];
    MATCH_MP_TAC INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING THEN
    EXISTS_TAC `(x:B) INSERT IMAGE (h:A->B) (ring_carrier r)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN
    ASM_SMT_TAC[ring_homomorphism]]);;

let INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA_SUBRING = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h
        ==> (integral_element (r,s) h x <=>
             ?t. t subring_of s /\ x IN t /\
                 finite_algebra (r,subring_generated s t) h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    EXISTS_TAC
     `ring_carrier(subring_generated s
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r)))` THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA;
                  SUBRING_GENERATED_INC; INSERT_SUBSET; ring_homomorphism;
                  IN_INSERT];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `t:B->bool` THEN
    STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING THEN
    EXISTS_TAC `t:B->bool` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

let INTEGRAL_ELEMENT_EQ_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h /\ x IN ring_carrier s
        ==> (integral_element (r,s) h x <=>
             ?G (e:B->B->B).
                module
                  (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
                  (G,e) /\
                module_annihilator
                  (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
                  (G,e) = {ring_0 s} /\
                finitely_generated_module r (G,\a. e (h a)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA; finite_algebra] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group
        (subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r)))`;
      `ring_mul s:B->B->B`] THEN
    MP_TAC(ISPEC
     `subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r))`
     MODULE_RING_MODULE) THEN
    MP_TAC(ISPEC
     `subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r))`
     MODULE_ANNIHILATOR_RING_MODULE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [algebra_module; ETA_AX; CONJUNCT2 SUBRING_GENERATED]) THEN
    REWRITE_TAC[ring_module; CONJUNCT2 SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`G:B group`; `e:B->B->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:C`] INTEGRAL_ELEMENT_FAITHFUL_MODULE) THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `e:B->B->B`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality over an ideal: x is integral over j if it is a root of a      *)
(* monic polynomial whose other coefficients lie in j. Such an x is          *)
(* integral, the notion is monotone in j, and over the whole ring it is      *)
(* integrality (INTEGRAL_OVER_IDEAL_CARRIER).                                *)
(*                                                                           *)
(* This is the notion of the going-down theorem: every lower coefficient     *)
(* lies in j itself. It is not the integral closure of the ideal j, which    *)
(* asks the coefficient of degree n - i of an equation of degree n to lie in *)
(* the i-th power of j. Over the integers 2 is integral over the ideal of    *)
(* the multiples of 4 in the sense here, by T^2 - 4, and is not in the       *)
(* integral closure of that ideal, which is the ideal itself.                *)
(* ------------------------------------------------------------------------- *)

let integral_over_ideal = new_definition
 `integral_over_ideal (r:A ring,s:B ring) (h:A->B) j x <=>
        x IN ring_carrier s /\
        ?p. p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
            (!i. i < poly_deg r p ==> coeff i p IN j) /\
            poly_extend (r,s) h (\v:1. x) p = ring_0 s`;;

let INTEGRAL_OVER_IDEAL_IMP_INTEGRAL_ELEMENT = prove
 (`!r s (h:A->B) j x.
        integral_over_ideal (r,s) h j x ==> integral_element (r,s) h x`,
  REWRITE_TAC[integral_over_ideal; integral_element] THEN MESON_TAC[]);;

let INTEGRAL_OVER_IDEAL_MONO = prove
 (`!r s (h:A->B) j j' x.
        j SUBSET j' /\ integral_over_ideal (r,s) h j x
        ==> integral_over_ideal (r,s) h j' x`,
  REWRITE_TAC[integral_over_ideal; SUBSET] THEN MESON_TAC[]);;

let INTEGRAL_OVER_IDEAL_CARRIER = prove
 (`!r s (h:A->B) x.
        integral_over_ideal (r,s) h (ring_carrier r) x <=>
        integral_element (r,s) h x`,
  REWRITE_TAC[integral_over_ideal; integral_element] THEN
  MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]);;

(* The explicit form, as INTEGRAL_ELEMENT_EXPLICIT of ANT/integral.ml: x is  *)
(* integral over j iff x^n + h(c (n-1)) x^(n-1) + ... + h(c 0) = 0 for some  *)
(* n and some c 0, ..., c (n-1) in j. The set j need not be an ideal.        *)
let INTEGRAL_OVER_IDEAL_EXPLICIT = prove
 (`!r s (h:A->B) j x.
        ring_homomorphism(r,s) h
        ==> (integral_over_ideal (r,s) h j x <=>
             x IN ring_carrier s /\
             ?n c. (!i. i < n ==> c i IN ring_carrier r /\ c i IN j) /\
                   ring_add s (ring_pow s x n)
                     (ring_sum s {i | i < n}
                        (\i. ring_mul s (h(c i)) (ring_pow s x i))) =
                   ring_0 s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_over_ideal] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (SUBST1_TAC o SYM))))) THEN
    MAP_EVERY EXISTS_TAC
     [`poly_deg r (p:(1->num)->A)`; `\i. coeff i (p:(1->num)->A)`] THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EXTEND_MONIC_UNIVARIATE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))))] THEN
  ASM_CASES_TAC `trivial_ring (r:A ring)` THENL
   [EXISTS_TAC `poly_1 r:(1->num)->A` THEN
    SUBGOAL_THEN `poly_1 r IN ring_carrier(poly_ring (r:A ring) (:1))`
    ASSUME_TAC THENL
     [MESON_TAC[POLY_RING_CLAUSES; RING_1]; ASM_REWRITE_TAC[MONIC_POLY_1]] THEN
    REWRITE_TAC[POLY_DEG_1; LT] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `poly_1 r:(1->num)->A`;
                   `\v:1. (x:B)`] POLY_EXTEND) THEN
    ASM_MESON_TAC[TRIVIAL_RING_HOMOMORPHIC_IMAGE; trivial_ring; IN_SING];
    ALL_TAC] THEN
  ABBREV_TAC
   `p = \m:1->num. if m one = n then ring_1 r
                   else if m one < n then (c:num->A) (m one)
                   else ring_0 r` THEN
  SUBGOAL_THEN
   `!i. coeff i (p:(1->num)->A) =
        if i = n then ring_1 r else if i < n then c i else ring_0 r`
  ASSUME_TAC THENL [EXPAND_TAC "p" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL_COEFF] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_0; RING_1]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i <= n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[LE_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg r (p:(1->num)->A) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; GSYM TRIVIAL_RING_10] THEN
    MESON_TAC[LE_LT];
    ALL_TAC] THEN
  EXISTS_TAC `p:(1->num)->A` THEN
  SUBGOAL_THEN `monic r (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[monic]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; LT_IMP_NE] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`; `p:(1->num)->A`]
    POLY_EXTEND_MONIC_UNIVARIATE) THEN
  ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[IN_ELIM_THM; LT_IMP_NE]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial over an integrally closed domain: for r integrally *)
(* closed, s a domain containing r and x in s integral over r, some monic    *)
(* polynomial f over r divides in r[t] every polynomial over r vanishing at  *)
(* x (INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES in ANT/integral.ml). If x *)
(* is integral over an ideal j, the coefficients of f below the leading one  *)
(* lie in the radical of j.                                                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OVER_IDEAL_MINIMAL_POLYNOMIAL = prove
 (`!r s (h:A->B) j x.
        integrally_closed r /\ integral_domain s /\
        ring_monomorphism(r,s) h /\ ring_ideal r j /\
        integral_over_ideal (r,s) h j x
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                poly_extend (r,s) h (\v. x) f = ring_0 s /\
                (!g. g IN ring_carrier(poly_ring r (:1)) /\
                     poly_extend (r,s) h (\v. x) g = ring_0 s
                     ==> ring_divides (poly_ring r (:1)) f g) /\
                !i. i < poly_deg r f ==> coeff i f IN radical r j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_over_ideal]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`]
    INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[integral_element] THEN
    EXISTS_TAC `P:(1->num)->A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:(1->num)->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[POLY_RING_CLAUSES] o SYM))))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_RADICAL_PRIME_IDEALS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `f:(1->num)->A`; `u:(1->num)->A`]
    MONIC_FACTOR_COEFFS_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `monic r (P:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `ring_1 r:A`]
        RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(j:A->bool) SUBSET p` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If s is integral over r, the elements of s that are integral over an      *)
(* ideal j of r are those of the radical of the extension of j to s          *)
(* (INTEGRAL_OVER_IDEAL_EQ_RADICAL). First, every element of the extension   *)
(* of j is integral over j (INTEGRAL_OVER_IDEAL_GENERATED; this is the half  *)
(* that going down needs). The determinant trick with entries in j gives a   *)
(* characteristic polynomial whose lower coefficients lie in j               *)
(* (RING_CHARPOLY_COEFF_IDEAL of Library/ring_det.ml), and an element of the *)
(* extension is a finite sum of products h(a) * c with a in j and c in s,    *)
(* which is integral over j when the c are integral over r                   *)
(* (INTEGRAL_OVER_IDEAL_COMBINATION).                                        *)
(* ------------------------------------------------------------------------- *)

(* The determinant trick over an ideal, as INTEGRAL_ELEMENT_FINITE_MODULE of *)
(* ANT/integral.ml: if 1 is a combination of finitely many e i, and x times  *)
(* each of them a combination with coefficients in j, then x is integral     *)
(* over j.                                                                   *)
let INTEGRAL_OVER_IDEAL_FINITE_MODULE = prove
 (`!r:A ring r':B ring h j x (t:K->bool) (e:K->B).
        ring_homomorphism(r,r') h /\ ring_ideal r j /\ FINITE t /\
        x IN ring_carrier r' /\
        (!i. i IN t ==> e i IN ring_carrier r') /\
        (?c. (!i. i IN t ==> c i IN ring_carrier r) /\
             ring_1 r' = ring_sum r' t (\i. ring_mul r' (h(c i)) (e i))) /\
        (!l. l IN t
             ==> ?c. (!i. i IN t ==> c i IN j) /\
                     ring_mul r' x (e l) =
                     ring_sum r' t (\i. ring_mul r' (h(c i)) (e i)))
        ==> integral_over_ideal (r,r') h j x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:K->K->A` THEN DISCH_THEN(LABEL_TAC "m") THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:K->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(!y z. y IN t /\ z IN t ==> (m:K->K->A) y z IN j) /\
    (!y z. y IN t /\ z IN t ==> (m:K->K->A) y z IN ring_carrier r) /\
    (!y z. y IN t /\ z IN t ==> (h:A->B)(m y z) IN ring_carrier r') /\
    (!i. i IN t ==> h((c:K->A) i) IN ring_carrier r')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[integral_over_ideal] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_charpoly r t (m:K->K->A)` THEN
  ASM_SIMP_TAC[RING_CHARPOLY; RING_CHARPOLY_MONIC; RING_CHARPOLY_EXTEND] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_CHARPOLY_COEFF_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:K->bool`; `m:K->K->A`]
      RING_CHARPOLY_DEG_COEFF) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `d = ring_det r' (t:K->bool)
          (\i j. ring_sub r' (if i = j then x else ring_0 r')
                             ((h:A->B)(m i j)))` THEN
  SUBGOAL_THEN `!i. i IN t ==> ring_mul r' ((e:K->B) i) d = ring_0 r'`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    MATCH_MP_TAC RING_DET_DEPENDENT_COLUMNS_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_0];
      X_GEN_TAC `l:K` THEN DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sub r' (ring_sum r' t (\k:K. if k = l then ring_mul r' x (e l)
                                      else ring_0 r'))
                  (ring_sum r' t (\k. ring_mul r' ((h:A->B)((m:K->K->A) l k))
                                                  ((e:K->B) k)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `k:K = l` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL_LZERO; RING_0];
      REMOVE_THEN "m" (MP_TAC o SPEC `l:K`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_SUB_REFL; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul r' (d:B) (ring_1 r')` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r' ((h:A->B)((c:K->A) i)) (ring_mul r' ((e:K->B) i) d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r d (ring_mul r a b) = ring_mul r a (ring_mul r b (d:B))`) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

(* A finite sum of products h(a i) * c i with the a i in an ideal j and the  *)
(* c i integral over r is integral over j. The c i lie in a finite span g    *)
(* that contains 1 and is stable under them (INTEGRAL_SPAN_FINITE_SET of     *)
(* ANT/integral.ml), and the sum times an element of g is a combination of   *)
(* g with coefficients in j (RING_SPAN_IDEAL_COMBINATION).                   *)
let INTEGRAL_OVER_IDEAL_COMBINATION = prove
 (`!r s (h:A->B) j (k:K->bool) a c.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\ FINITE k /\
        (!i. i IN k ==> a i IN j /\ integral_element (r,s) h (c i))
        ==> integral_over_ideal (r,s) h j
             (ring_sum s k (\i. ring_mul s (h(a i)) (c i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `IMAGE (c:K->B) k`]
    INTEGRAL_SPAN_FINITE_SET) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!e. e IN g ==> (e:B) IN ring_carrier s) /\
    (!i. i IN k ==> (h:A->B) (a i) IN ring_carrier s) /\
    (!i. i IN k ==> (c:K->B) i IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_IDEAL_IMP_SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
                  INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:K`] INTEGRAL_OVER_IDEAL_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`g:B->bool`; `\e:B. e`] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_1 s IN ring_span (r,s) (h:A->B) g` THEN
    ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN MESON_TAC[];
    X_GEN_TAC `e:B` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `g:B->bool`;
                 `k:K->bool`; `a:K->A`; `\i:K. ring_mul s (c i) (e:B)`]
    RING_SPAN_IDEAL_COMBINATION) THEN
  ASM_SIMP_TAC[RING_SPAN_INC] THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_ASSOC]);;

let INTEGRAL_OVER_IDEAL_0 = prove
 (`!r s (h:A->B) j.
        ring_homomorphism (r,s) h /\ ring_ideal r j
        ==> integral_over_ideal (r,s) h j (ring_0 s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `{}:B->bool`]
    INTEGRAL_OVER_IDEAL_COMBINATION) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_SUM_CLAUSES]);;

let INTEGRAL_OVER_IDEAL_GENERATED = prove
 (`!r s (h:A->B) j y.
        integral_extension (r,s) h /\ ring_ideal r j /\
        y IN ideal_generated s (IMAGE h j)
        ==> integral_over_ideal (r,s) h j y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_extension; IDEAL_GENERATED_EXPLICIT; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:B->bool`; `c:B->B`] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?a:B->A. !z. z IN k ==> a z IN j /\ (h:A->B)(a z) = z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`; `k:B->bool`;
                 `a:B->A`; `c:B->B`] INTEGRAL_OVER_IDEAL_COMBINATION) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_MESON_TAC[RING_MUL_SYM; SUBSET]);;

(* The other inclusion, for any ring homomorphism: an element integral over  *)
(* j lies in the radical of the extension of j.                              *)
let INTEGRAL_OVER_IDEAL_IN_RADICAL = prove
 (`!r s (h:A->B) j x.
        ring_homomorphism(r,s) h /\ integral_over_ideal (r,s) h j x
        ==> x IN radical s (ideal_generated s (IMAGE h j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_OVER_IDEAL_EXPLICIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[radical; IN_ELIM_THM] THEN
  EXISTS_TAC `SUC n` THEN REWRITE_TAC[NOT_SUC; ring_pow] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN
   `ring_pow s (x:B) n =
    ring_neg s (ring_sum s {i | i < n}
                 (\i. ring_mul s (h((c:num->A) i)) (ring_pow s x i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_add s a b = ring_0 s ==> a = ring_neg s (b:B)`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_POW] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; FUN_IN_IMAGE]]);;

(* A root of an element that is integral over j is integral over j: if       *)
(* p(x^n) = 0 for a monic p whose lower coefficients lie in j, then x is a   *)
(* root of p(t^n).                                                           *)
let INTEGRAL_OVER_IDEAL_ROOT = prove
 (`!r s (h:A->B) j x n.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\
        x IN ring_carrier s /\ ~(n = 0) /\
        integral_over_ideal (r,s) h j (ring_pow s x n)
        ==> integral_over_ideal (r,s) h j x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM MP_TAC THEN ASM_SIMP_TAC[INTEGRAL_OVER_IDEAL_EXPLICIT] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN DISCH_THEN(K ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `c:num->A`] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY EXISTS_TAC
   [`n * m:num`;
    `\d. if n divides d then (c:num->A)(d DIV n) else ring_0 r`] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RDIV_LT_EQ; IN_RING_IDEAL_0; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s (IMAGE (\i. n * i) {i | i < m})
      (\d. ring_mul s
            (h(if n divides d then (c:num->A)(d DIV n) else ring_0 r))
            (ring_pow s (x:B) d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LT_MULT_LCANCEL] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(n divides (d:num))` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[divides] THEN ASM_MESON_TAC[LT_MULT_LCANCEL];
      ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_POW]];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ASM_SIMP_TAC[EQ_MULT_LCANCEL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[o_THM; DIV_MULT; NUMBER_RULE `n divides (n * i:num)`]]);;

let INTEGRAL_OVER_IDEAL_EQ_RADICAL = prove
 (`!r s (h:A->B) j x.
        integral_extension (r,s) h /\ ring_ideal r j
        ==> (integral_over_ideal (r,s) h j x <=>
             x IN radical s (ideal_generated s (IMAGE h j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  EQ_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_OVER_IDEAL_IN_RADICAL]; ALL_TAC] THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC INTEGRAL_OVER_IDEAL_ROOT THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_OVER_IDEAL_GENERATED THEN ASM_REWRITE_TAC[]);;

(* The elements integral over the zero ideal are the nilpotent ones (as the  *)
(* radical of the zero ideal, RADICAL_0 of Library/ringtheory.ml).           *)
let INTEGRAL_OVER_ZERO_IDEAL = prove
 (`!r s (h:A->B) x.
        ring_homomorphism (r,s) h
        ==> (integral_over_ideal (r,s) h {ring_0 r} x <=> ring_nilpotent s x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `{ring_0 r:A}`; `x:B`]
      INTEGRAL_OVER_IDEAL_IN_RADICAL) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[IDEAL_GENERATED_0; RADICAL_0; IN_ELIM_THM];
    REWRITE_TAC[ring_nilpotent] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC INTEGRAL_OVER_IDEAL_ROOT THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_IDEAL_0; INTEGRAL_OVER_IDEAL_0]]);;

(* ------------------------------------------------------------------------- *)
(* The same for every ring homomorphism h: r -> s (Atiyah-Macdonald, Lemma   *)
(* 5.14): the elements of s that are integral over an ideal j of r are those *)
(* of the radical of the extension of j to the integral closure of r in s    *)
(* (INTEGRAL_OVER_IDEAL_EQ_RADICAL_INTEGRAL_CLOSURE). Being integral over j  *)
(* does not depend on the ring in which the element is taken, and the        *)
(* elements integral over j are closed under addition and under              *)
(* multiplication by integral elements.                                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OVER_IDEAL_SUBRING_GENERATED = prove
 (`!r s (h:A->B) t j x.
        ring_homomorphism (r,subring_generated s t) h
        ==> (integral_over_ideal (r,subring_generated s t) h j x <=>
             integral_over_ideal (r,s) h j x /\
             x IN ring_carrier(subring_generated s t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_over_ideal] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier(subring_generated s t)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC(TAUT
   `(p ==> (q <=> q')) ==> (p /\ r /\ s /\ q <=> p /\ r /\ s /\ q')`) THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
  EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[]);;

let INTEGRAL_OVER_IDEAL_EQ_RADICAL_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B) j x.
        ring_homomorphism (r,s) h /\ ring_ideal r j
        ==> (integral_over_ideal (r,s) h j x <=>
             x IN radical
                   (subring_generated s {y | integral_element (r,s) h y})
                   (ideal_generated
                     (subring_generated s {y | integral_element (r,s) h y})
                     (IMAGE h j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_OVER_IDEAL_EQ_RADICAL;
               INTEGRAL_EXTENSION_INTEGRAL_CLOSURE;
               INTEGRAL_OVER_IDEAL_SUBRING_GENERATED;
               INTEGRAL_EXTENSION_IMP_HOMOMORPHISM;
               CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
               IN_ELIM_THM] THEN
  MESON_TAC[INTEGRAL_OVER_IDEAL_IMP_INTEGRAL_ELEMENT]);;

let INTEGRAL_OVER_IDEAL_ADD = prove
 (`!r s (h:A->B) j x y.
        ring_homomorphism (r,s) h /\ ring_ideal r j /\
        integral_over_ideal (r,s) h j x /\ integral_over_ideal (r,s) h j y
        ==> integral_over_ideal (r,s) h j (ring_add s x y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[INTEGRAL_OVER_IDEAL_EQ_RADICAL_INTEGRAL_CLOSURE] THEN
  STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
   (ISPEC `subring_generated s {y | integral_element (r,s) (h:A->B) y}`
          IN_RING_IDEAL_ADD)) THEN
  ASM_SIMP_TAC[RING_IDEAL_RADICAL; RING_IDEAL_IDEAL_GENERATED]);;

let INTEGRAL_OVER_IDEAL_LMUL = prove
 (`!r s (h:A->B) j x y.
        ring_homomorphism (r,s) h /\ ring_ideal r j /\
        integral_element (r,s) h x /\ integral_over_ideal (r,s) h j y
        ==> integral_over_ideal (r,s) h j (ring_mul s x y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[INTEGRAL_OVER_IDEAL_EQ_RADICAL_INTEGRAL_CLOSURE] THEN
  STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
   (ISPEC `subring_generated s {y | integral_element (r,s) (h:A->B) y}`
          IN_RING_IDEAL_LMUL)) THEN
  ASM_SIMP_TAC[RING_IDEAL_RADICAL; RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM;
               CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* Going down for an integral extension s of an integrally closed domain r,  *)
(* s a domain. The key lemma: if h a * b is integral over a prime p with a   *)
(* not in p, the lower coefficients of the minimal polynomial f of b lie in  *)
(* p (G(t) = P(a t) vanishes at b, so f divides G, and                       *)
(* MONIC_FACTOR_COEFFS_PRIME_IDEAL of Library/ringtheory.ml applies). Going  *)
(* down itself avoids localization: the extension J of p' misses the         *)
(* multiplicative set {h a * b | a not in p', b not in q}, since otherwise   *)
(* some power of b would lie in J, which is inside q, so a prime ideal       *)
(* containing J and missing that set lies in q over p'                       *)
(* (PRIME_SUPERIDEAL_EXCLUDING_EXISTS).                                      *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_POLYNOMIAL_COEFFS_PRIME_IDEAL = prove
 (`!r s (h:A->B) p a b f.
        ring_homomorphism(r,s) h /\ prime_ideal r p /\
        a IN ring_carrier r /\ ~(a IN p) /\ b IN ring_carrier s /\
        integral_over_ideal (r,s) h p (ring_mul s (h a) b) /\ monic r f /\
        (!g. g IN ring_carrier(poly_ring r (:1)) /\
             poly_extend (r,s) h (\v. b) g = ring_0 s
             ==> ring_divides (poly_ring r (:1)) f g)
        ==> !i. i < poly_deg r f ==> coeff i f IN p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_over_ideal]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(ring_pow r (a:A) n IN p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (P:(1->num)->A) IN ring_carrier r` ASSUME_TAC
  THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \m:1->num. ring_mul r ((P:(1->num)->A) m) (ring_pow r (a:A) (m one))`
  THEN
  SUBGOAL_THEN
   `!i. coeff i (G:(1->num)->A) =
        ring_mul r (coeff i (P:(1->num)->A)) (ring_pow r (a:A) i)`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:(1->num)->A) IN ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d | ~(coeff d (P:(1->num)->A) = ring_0 r)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(P:(1->num)->A) IN ring_carrier(poly_ring r (:1))` THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff (poly_deg r P) (G:(1->num)->A) =
    ring_pow r (a:A) (poly_deg r (P:(1->num)->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `monic r (P:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg r (G:(1->num)->A) = poly_deg r (P:(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[IN_RING_IDEAL_0]] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[GSYM NOT_LT; CONTRAPOS_THM] THEN
    ASM_SIMP_TAC[COEFF_ABOVE_DEG; RING_POLYNOMIAL; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (r,s) (h:A->B) (\v:1. b) G = ring_0 s`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `poly_extend (r,s) (h:A->B) (\v:1. ring_mul s (h a) b) P = ring_0 s`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; RING_MUL] THEN
    MATCH_MP_TAC(ISPEC `s:B ring` RING_SUM_EQ) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul s (ring_mul s x y) z = ring_mul s x (ring_mul s y (z:B))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (poly_ring r (:1)) (f:(1->num)->A) G`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[POLY_RING_CLAUSES] o SYM))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `f:(1->num)->A`; `u:(1->num)->A`]
    MONIC_FACTOR_COEFFS_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_POW]);;

let INTEGRAL_EXTENSION_GOING_DOWN = prove
 (`!r s (h:A->B) q p'.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        integrally_closed r /\ integral_domain s /\
        prime_ideal s q /\ prime_ideal r p' /\
        p' SUBSET {a | a IN ring_carrier r /\ h a IN q}
        ==> ?q'. prime_ideal s q' /\ q' SUBSET q /\
                 {a | a IN ring_carrier r /\ h a IN q'} = p'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN p' ==> x IN ring_carrier r) /\ ~(ring_1 r IN p') /\
    (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
           ring_mul r x y IN p' ==> x IN p' \/ y IN p') /\
    (!x:B. x IN q ==> x IN ring_carrier s) /\ ~(ring_1 s IN q) /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\
           ring_mul s x y IN q ==> x IN q \/ y IN q) /\
    ring_ideal r p' /\ ring_ideal s q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; RING_UNIT_1];
      ASM_SMT_TAC[prime_ideal];
      ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; RING_UNIT_1];
      ASM_SMT_TAC[prime_ideal];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:A->B) p')` THEN
  SUBGOAL_THEN
   `ring_ideal s (J:B->bool) /\ (!a. a IN p' ==> (h:A->B) a IN J) /\
    J SUBSET q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p' SUBSET {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {ring_mul s ((h:A->B) a) b | a,b |
         a IN ring_carrier r /\ ~(a IN p') /\
         b IN ring_carrier s /\ ~(b IN q)}` THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ ~(a IN p') /\
          b IN ring_carrier s /\ ~(b IN q)
          ==> ring_mul s ((h:A->B) a) b IN S`
  (LABEL_TAC "inS") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys s (S:B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_multsys] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RING_MUL];
      SUBGOAL_THEN `ring_1 s = ring_mul s ((h:A->B)(ring_1 r)) (ring_1 s)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                     RING_MUL_LID; RING_1];
        USE_THEN "inS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1]];
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:B` STRIP_ASSUME_TAC))
        (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:B` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul s (ring_mul s ((h:A->B) a1) b1) (ring_mul s (h a2) b2) =
        ring_mul s (h(ring_mul r a1 a2)) (ring_mul s b1 b2)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul s (ring_mul s x u) (ring_mul s y v) =
          ring_mul s (ring_mul s x y) (ring_mul s u (v:B))`) THEN
        ASM_SIMP_TAC[];
        MAP_EVERY EXISTS_TAC [`ring_mul r a1 (a2:A)`; `ring_mul s b1 (b2:B)`]
        THEN ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (J:B->bool) S` ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `DISJOINT (j:B->bool) s <=> !x. x IN s ==> ~(x IN j)`] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:B`] THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p':A->bool`;
                   `ring_mul s ((h:A->B) a) b`]
      INTEGRAL_OVER_IDEAL_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B`]
      INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `integral_extension (r,s) (h:A->B)` THEN
      REWRITE_TAC[integral_extension] THEN ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p':A->bool`;
                   `a:A`; `b:B`; `f:(1->num)->A`]
      MINIMAL_POLYNOMIAL_COEFFS_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p':A->bool`; `b:B`]
      INTEGRAL_OVER_IDEAL_IN_RADICAL) THEN
    ASM_SIMP_TAC[integral_over_ideal; IN_RADICAL_PRIME_IDEALS; NOT_IMP] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `f:(1->num)->A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `J:B->bool`]
    PRIME_SUPERIDEAL_EXCLUDING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `q':B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  UNDISCH_TAC `DISJOINT (q':B->bool) S` THEN
  REWRITE_TAC[SET_RULE
    `DISJOINT (j:B->bool) s <=> !x. x IN s ==> ~(x IN j)`] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN S` MP_TAC THENL
     [SUBGOAL_THEN `x = ring_mul s ((h:A->B)(ring_1 r)) x` SUBST1_TAC THENL
       [ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                     RING_MUL_LID];
        USE_THEN "inS" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul s ((h:A->B) a) (ring_1 s) IN S` MP_TAC THENL
     [USE_THEN "inS" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
      ASM_SIMP_TAC[RING_MUL_RID] THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(J:B->bool) SUBSET q'` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;
