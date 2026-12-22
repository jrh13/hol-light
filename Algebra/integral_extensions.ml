(* ========================================================================= *)
(* Integral dependence with modules and algebras (Atiyah-Macdonald,          *)
(* Introduction to Commutative Algebra): finite algebras, integrality over   *)
(* an ideal, going down.                                                     *)
(*                                                                           *)
(* The file continues ANT/integral.ml and ANT/integral_primes.ml, which have *)
(* integral_element, integral_extension and integrally_closed with their     *)
(* theory in terms of rings alone, up to lying over and going up. One notion *)
(* is defined here:                                                          *)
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
(* the radical of the extension of j (INTEGRAL_OVER_IDEAL_EQ_RADICAL); the   *)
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
(* Finite algebras and integral elements. Adjoining to a subring that is a   *)
(* finite r-algebra an element integral over it gives a finite r-algebra     *)
(* again; so integral elements x_1, ..., x_n generate, with the image of r,  *)
(* a subring that is a finite r-algebra. And s is finite over r iff it is    *)
(* integral over r and of finite type. The span computation behind the first *)
(* of these (the lemma): if the span S of a set b is a subring of s and x is *)
(* a root of a monic polynomial of degree n with coefficients c i in S, then *)
(* the products u * x^i with u in b and i < n span the subring generated by  *)
(* x and S. (INTEGRAL_SPAN_ADJOIN in ANT/integral.ml gives a finite span     *)
(* stable under x, not the subring itself.)                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_ADJOIN_INTEGRAL = prove
 (`!r s (h:A->B) t x.
        finite_algebra (r,subring_generated s t) h /\
        integral_element (subring_generated s t,s) I x
        ==> finite_algebra (r,subring_generated s (x INSERT t)) h`,
  let lemma = prove
   (`!r s (h:A->B) b x c n.
          ring_homomorphism(r,s) h /\ b SUBSET ring_carrier s /\
          x IN ring_carrier s /\ ring_1 s IN ring_span (r,s) h b /\
          (!y z. y IN ring_span (r,s) h b /\ z IN ring_span (r,s) h b
                 ==> ring_mul s y z IN ring_span (r,s) h b) /\
          (!i. c i IN ring_span (r,s) h b) /\ c n = ring_1 s /\
          ring_sum s (0..n) (\i. ring_mul s (c i) (ring_pow s x i)) = ring_0 s
          ==> ring_span (r,s) h
               {ring_mul s u (ring_pow s x i) | u IN b /\ i < n} =
              ring_carrier
               (subring_generated s (x INSERT ring_span (r,s) h b))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `b' = {ring_mul s u (ring_pow s x i) | (u:B) IN b /\ i < n}` THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b:B->bool`]
      RING_SPAN_SUBSET) THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b':B->bool`]
      RING_SPAN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!u. u IN b ==> u IN ring_span (r,s) (h:A->B) b`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_SPAN_SUPERSET; SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `trivial_ring(s:B ring)` MP_TAC THENL
       [REWRITE_TAC[TRIVIAL_RING_10] THEN UNDISCH_TAC
         `ring_sum (s:B ring) (0..0) (\i. ring_mul s (c i) (ring_pow s x i)) =
          ring_0 s` THEN
        ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; ring_pow;
                     RING_MUL_LID; RING_1];
        REWRITE_TAC[trivial_ring] THEN DISCH_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN
      MP_TAC(ISPECL [`s:B ring`; `x INSERT ring_span (r,s) (h:A->B) b`]
        RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
      MP_TAC(ISPECL [`s:B ring`; `x INSERT ring_span (r,s) (h:A->B) b`]
        RING_0_IN_SUBRING_GENERATED) THEN
      MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b':B->bool`]
        RING_SPAN_0) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (s:B ring) x n =
      ring_neg s
       (ring_sum s (0..n-1) (\i. ring_mul s (c i) (ring_pow s x i)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_sum (s:B ring) (0..n) (\i. ring_mul s (c i) (ring_pow s x i)) =
        ring_0 s` THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT; LE_0; LE_1; RING_MUL; RING_POW;
                   RING_MUL_LID] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add (s:B ring) a b = ring_0 s ==> b = ring_neg s a`) THEN
      ASM_SIMP_TAC[RING_SUM; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z i. z IN ring_span (r,s) h b /\ i < n
            ==> ring_mul s z (ring_pow s x i) IN ring_span (r,s) (h:A->B) b'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`;
                     `b':B->bool`; `ring_pow s x i:B`] INTEGRAL_SPAN_LMUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW] THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_SYM; RING_POW] THEN
        MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
        ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_span (r,s) h b'
          ==> ring_mul s x y IN ring_span (r,s) (h:A->B) b'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_SPAN_LMUL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `v:B` THEN DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
       ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul s (x:B) (ring_mul s u (ring_pow s x i)) =
        ring_mul s u (ring_pow s x (SUC i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC(RING_RULE
         `ring_mul (s:B ring) x (ring_mul s u y) =
          ring_mul s u (ring_mul s x y)`) THEN
        ASM_SIMP_TAC[RING_POW];
        ALL_TAC] THEN
      ASM_CASES_TAC `SUC i < n` THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        SUBGOAL_THEN `SUC i = n` SUBST1_TAC THENL
         [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]] THEN
      ASM_SIMP_TAC[RING_MUL_RNEG; RING_SUM; GSYM RING_SUM_LMUL; RING_MUL;
                   RING_POW; FINITE_NUMSEG] THEN
      MATCH_MP_TAC RING_SPAN_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
        check (can (find_term ((=) `b':B->bool`)) o concl)) THEN
      ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z y. z IN ring_span (r,s) h b /\ y IN ring_span (r,s) h b'
            ==> ring_mul s z y IN ring_span (r,s) (h:A->B) b'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b':B->bool`;
                     `b':B->bool`; `z:B`] INTEGRAL_SPAN_LMUL) THEN
      ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `v:B` THEN DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
       ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 s IN ring_span (r,s) (h:A->B) b'` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 s:B`; `0`] o
        check (can (find_term ((=) `ring_pow s x i:B`)) o concl)) THEN
      ASM_SIMP_TAC[ring_pow; RING_MUL_LID; RING_1; LE_1];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(subring_generated s
          (IMAGE (h:A->B) (ring_carrier r) UNION b'))` THEN
      REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN
      SUBGOAL_THEN
       `!y. y IN ring_span (r,s) h b
            ==> y IN ring_carrier
                  (subring_generated s (x INSERT ring_span (r,s) (h:A->B) b))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN ASM_REWRITE_TAC[SUBSET];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        SUBGOAL_THEN `(h:A->B) a = ring_mul s (h a) (ring_1 s)` SUBST1_TAC
        THENL
         [ASM_SIMP_TAC[RING_MUL_RID];
          MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[]];
        EXPAND_TAC "b'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_IN_SUBRING_GENERATED THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_POW_IN_SUBRING_GENERATED THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN
        ASM_REWRITE_TAC[SUBSET]];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b':B->bool`;
                     `x INSERT ring_span (r,s) (h:A->B) b`]
        RING_SPAN_MUL_SUBRING_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[];
        DISCH_THEN(MP_TAC o SPECL [`z:B`; `ring_1 s:B`])] THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
         `(z:B) IN t ==> t SUBSET u ==> z IN u`)) THEN
        MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
        FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
          RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
        SIMP_TAC[RING_MUL_RID]]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ALGEBRA_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated s (x INSERT t))`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS `ring_carrier(subring_generated s t):B->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `t:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x INSERT t:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated s t:B ring`; `s:B ring`; `I:B->B`; `x:B`]
    INTEGRAL_ELEMENT_ALT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               I_THM; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `{ring_mul s u (ring_pow s x i) | (u:B) IN b /\ i < n}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u i. ring_mul s u (ring_pow s x i):B`; `b:B->bool`;
                   `\u:B. {i:num | i < n}`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[SUBSET];
    SUBGOAL_THEN
     `subring_generated s ((x:B) INSERT t) =
      subring_generated s (x INSERT ring_span (r,s) (h:A->B) b)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUBRING_GENERATED_INSERT];
      MATCH_MP_TAC lemma THEN EXISTS_TAC `c:num->B` THEN
      ASM_REWRITE_TAC[RING_1_IN_SUBRING_GENERATED;
                      RING_MUL_IN_SUBRING_GENERATED]]]);;

let FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL = prove
 (`!r s (h:A->B) k.
        ring_homomorphism(r,s) h /\ FINITE k /\
        (!x. x IN k ==> integral_element (r,s) h x)
        ==> finite_algebra
             (r,subring_generated s (k UNION IMAGE h (ring_carrier r))) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  DISCH_TAC THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_EMPTY; FINITE_ALGEBRA_SUBRING_GENERATED] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `IMAGE (h:A->B) (ring_carrier r)`]
      FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_SUBSET_CARRIER_SUBSET] THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `{ring_1 s:B}` THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; RING_SPAN_SING] THEN
    SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) subring_of s`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[RING_MUL_RID];
    MAP_EVERY X_GEN_TAC [`x:B`; `k:B->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[SET_RULE
     `((x:B) INSERT k) UNION t = x INSERT (k UNION t)`] THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier r) SUBSET
      ring_carrier(subring_generated s (k UNION IMAGE h (ring_carrier r)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_ALGEBRA_ADJOIN_INTEGRAL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[]]);;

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
(* For a monic polynomial f the quotient r[x]/(f) is a finite r-algebra: it  *)
(* is generated by the class of x, which is integral over r.                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_POLY_QUOTIENT_MONIC = prove
 (`!(r:A ring) f.
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f
        ==> finite_algebra(r,poly_quotient r (:1) {f})
              (poly_quotient_const r (:1) {f})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_quotient r (:1) {f:(1->num)->A}`;
                 `poly_quotient_const r (:1) {f:(1->num)->A}`;
                 `{poly_quotient_var r (:1) {f:(1->num)->A} one}`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  REWRITE_TAC[POLY_QUOTIENT; FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[integral_element] THEN
    ASM_SIMP_TAC[POLY_QUOTIENT; IN_UNIV] THEN
    EXISTS_TAC `f:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\v:1. poly_quotient_var r (:1) {f:(1->num)->A} one) =
      poly_quotient_var r (:1) {f}`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_QUOTIENT_RELATION THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (poly_quotient r (:1) {f:(1->num)->A})
     ({poly_quotient_var r (:1) {f} one} UNION
      IMAGE (poly_quotient_const r (:1) {f}) (ring_carrier r)) =
    poly_quotient r (:1) {f}`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{f:(1->num)->A}`] POLY_QUOTIENT) THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[UNIV_1; IMAGE_CLAUSES] THEN SET_TAC[]);;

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
(* (RING_CHARPOLY_COEFF_IDEAL of Library/ring_det.ml), and the elements of   *)
(* the extension act on a finite r-algebra spanned by finitely many elements *)
(* of s.                                                                     *)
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

let INTEGRAL_OVER_IDEAL_GENERATED = prove
 (`!r s (h:A->B) j y.
        integral_extension (r,s) h /\ ring_ideal r j /\
        y IN ideal_generated s (IMAGE h j)
        ==> integral_over_ideal (r,s) h j y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(y:B) IN ideal_generated s (IMAGE (h:A->B) j)` THEN
  REWRITE_TAC[IDEAL_GENERATED_EXPLICIT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool` (X_CHOOSE_THEN `c:B->B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `?a:B->A. !z. z IN k ==> a z IN j /\ (h:A->B)(a z) = z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    UNDISCH_TAC `k SUBSET IMAGE (h:A->B) j` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `IMAGE (c:B->B) k`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `integral_extension (r,s) (h:A->B)` THEN
    REWRITE_TAC[integral_extension] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  ABBREV_TAC
   `T0 = ring_carrier(subring_generated s
           (IMAGE (c:B->B) k UNION IMAGE (h:A->B) (ring_carrier r)))` THEN
  SUBGOAL_THEN
   `T0 subring_of (s:B ring) /\ ring_carrier(subring_generated s T0) = T0 /\
    (!z. z IN k ==> (c:B->B) z IN T0 /\ z IN T0) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN T0) /\
    (!u v. u IN T0 /\ v IN T0 ==> ring_mul s u v IN T0) /\
    (!u. u IN T0 ==> u IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "T0" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
      DISCH_TAC THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]] THEN
    UNDISCH_TAC `T0 subring_of (s:B ring)` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "T0" THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!u:B. u IN b ==> u IN T0` ASSUME_TAC THENL
   [UNDISCH_TAC `b SUBSET ring_carrier(subring_generated s (T0:B->bool))` THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B. w IN T0
          ==> ?d. (!u. u IN b ==> d u IN ring_carrier r) /\
                  w = ring_sum s b (\u. ring_mul s ((h:A->B)(d u)) u)`
  (LABEL_TAC "span") THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `subring_generated s (T0:B->bool)`;
                   `b:B->bool`] RING_SPAN_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B` o
      REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:B->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:K`] INTEGRAL_OVER_IDEAL_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`b:B->bool`; `\u:B. u`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "span" (MP_TAC o SPEC `ring_1 s:B`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. ?d. z IN k
            ==> (!u. u IN b ==> d u IN ring_carrier r) /\
                ring_mul s ((c:B->B) z) l =
                ring_sum s b (\u. ring_mul s ((h:A->B)(d u)) u)`
  MP_TAC THENL
   [X_GEN_TAC `z:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN USE_THEN "span" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `d:B->B->A` THEN DISCH_THEN(LABEL_TAC "d") THEN
  EXISTS_TAC
   `\u. ring_sum r k (\z. ring_mul r ((a:B->A) z) ((d:B->B->A) z u))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:B`,`:K`]
    (ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_SUM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(l:B) IN ring_carrier s /\
    (!z:B. z IN k ==> z IN ring_carrier s /\ (c:B->B) z IN ring_carrier s) /\
    (!u:B. u IN b ==> u IN ring_carrier s) /\
    (!z u. z IN k /\ u IN b ==> (d:B->B->A) z u IN ring_carrier r) /\
    (!z. z IN k ==> (a:B->A) z IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z u. z IN k /\ u IN b
          ==> (h:A->B)((a:B->A) z) IN ring_carrier s /\
              h((d:B->B->A) z u) IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s k (\z. ring_sum s b
      (\u. ring_mul s ((h:A->B)((a:B->A) z))
                      (ring_mul s (h((d:B->B->A) z u)) u)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "d" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    SUBGOAL_THEN `(h:A->B)((a:B->A) z) = z` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r c z) l = ring_mul r z (ring_mul r c (l:B))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; o_DEF] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]);;

(* The other inclusion, for any ring homomorphism: an element integral over  *)
(* j lies in the radical of the extension of j.                              *)
let INTEGRAL_OVER_IDEAL_IN_RADICAL = prove
 (`!r s (h:A->B) j x.
        ring_homomorphism(r,s) h /\ integral_over_ideal (r,s) h j x
        ==> x IN radical s (ideal_generated s (IMAGE h j))`,
  REWRITE_TAC[integral_over_ideal; radical; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `SUC(poly_deg r (p:(1->num)->A))` THEN
  REWRITE_TAC[NOT_SUC; ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`; `p:(1->num)->A`]
    POLY_EXTEND_MONIC_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:A->B) j)` THEN
  SUBGOAL_THEN `ring_ideal s (J:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum s {i | i < poly_deg r p}
      (\i. ring_mul s ((h:A->B)(coeff i p)) (ring_pow s x i)) IN J`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_POW] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_pow s (x:B) (poly_deg r (p:(1->num)->A)) =
    ring_neg s
     (ring_sum s {i | i < poly_deg r p}
        (\i. ring_mul s ((h:A->B)(coeff i p)) (ring_pow s x i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_add s a b = ring_0 s ==> a = ring_neg s (b:B)`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG]]);;

(* A root of an element that is integral over j is integral over j: if       *)
(* p(x^n) = 0 for a monic p whose lower coefficients lie in j, then x is a   *)
(* root of p(t^n).                                                           *)
let INTEGRAL_OVER_IDEAL_ROOT = prove
 (`!r s (h:A->B) j x n.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\
        x IN ring_carrier s /\ ~(n = 0) /\
        integral_over_ideal (r,s) h j (ring_pow s x n)
        ==> integral_over_ideal (r,s) h j x`,
  REWRITE_TAC[integral_over_ideal] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `trivial_ring (r:A ring)` THENL
   [EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `trivial_ring (s:B ring)` MP_TAC THENL
     [ASM_MESON_TAC[TRIVIAL_RING_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[trivial_ring] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p:(1->num)->A`;
                   `\v:1. (x:B)`] POLY_EXTEND) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT]; ALL_TAC] THEN
  ABBREV_TAC `m = poly_deg r (p:(1->num)->A)` THEN
  ABBREV_TAC
   `q = ring_sum (poly_ring r (:1)) {i | i < m}
          (\i. poly_mul r (poly_const r (coeff i (p:(1->num)->A)))
                          (poly_pow r (poly_var r one) (n * i)))` THEN
  SUBGOAL_THEN
   `!i. ring_polynomial r
         (poly_mul r (poly_const r (coeff i (p:(1->num)->A)))
                     (poly_pow r (poly_var r one) (n * i)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (q:(1->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_POLYNOMIAL; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coeff d (q:(1->num)->A) =
        ring_sum r {i | i < m}
          (\i. if d = n * i then coeff i (p:(1->num)->A) else ring_0 r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[COEFF_POLY_SUM; FINITE_NUMSEG_LT] THEN
    ASM_SIMP_TAC[REWRITE_RULE[POLY_RING; GSYM POLY_POW_ALT]
                  COEFF_POLY_CONST_MUL_VAR_POW];
    ALL_TAC] THEN
  EXISTS_TAC
   `poly_add r (poly_pow r (poly_var r one) (n * m)) (q:(1->num)->A)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_pow r (poly_var r one:(1->num)->A) (n * m)`;
    `q:(1->num)->A`] MONIC_POLY_ADD_LOWER) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; MONIC_POLY_POW;
               MONIC_POLY_VAR; POLY_DEG_VAR_POW; GSYM TRIVIAL_RING_10] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN UNDISCH_TAC `n * m <= (d:num)` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN REWRITE_TAC[GSYM NOT_LT] THEN
    SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_ADD;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_VARPOW] THEN
    ASM_SIMP_TAC[LT_IMP_NE; RING_ADD_LZERO; RING_SUM] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `ring_pow s (x:B) n`;
                 `p:(1->num)->A`] POLY_EXTEND_MONIC_UNIVARIATE) THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_ADD; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
               POLY_EXTEND_VARPOW] THEN
  AP_TERM_TAC THEN EXPAND_TAC "q" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `(:1)`; `{i:num | i < m}`;
    `\i. poly_mul r (poly_const r (coeff i (p:(1->num)->A)))
                    (poly_pow r (poly_var r one) (n * i))`;
    `\v:1. (x:B)`] POLY_EXTEND_RING_SUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM RING_POLYNOMIAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST_VARPOW]);;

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
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:(1->num)->A`;
                     `poly_deg r (P:(1->num)->A)`] POLY_DEG_LE_COEFF_EQ) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `d:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `coeff d (P:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `P:(1->num)->A`;
                       `poly_deg r (P:(1->num)->A)`] POLY_DEG_LE_COEFF_EQ) THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL; LE_REFL] THEN
        DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
        ASM_SIMP_TAC[GSYM NOT_LT];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
      MATCH_MP_TAC POLY_DEG_GE_COEFF THEN
      EXISTS_TAC `poly_deg r (P:(1->num)->A)` THEN
      ASM_REWRITE_TAC[LE_REFL; RING_POLYNOMIAL] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `!n. ~(ring_pow r (a:A) n IN p)` THEN
      DISCH_THEN(MP_TAC o SPEC `poly_deg r (P:(1->num)->A)`) THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (r,s) (h:A->B) (\v:1. b) G = ring_0 s`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      is_eq(concl th) && free_in `P:(1->num)->A` (concl th) &&
      rand(concl th) = `ring_0 s:B`) th)]) THEN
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
  FIRST_X_ASSUM(MP_TAC o SPEC `G:(1->num)->A` o check (fun th ->
    is_forall(concl th) &&
    free_in `ring_divides (poly_ring r (:1)) (f:(1->num)->A)` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_divides]] THEN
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
        THEN ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN DISCH_TAC THENL
         [UNDISCH_TAC
           `!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
                  ring_mul r x y IN p' ==> x IN p' \/ y IN (p':A->bool)` THEN
          DISCH_THEN(MP_TAC o SPECL [`a1:A`; `a2:A`]);
          UNDISCH_TAC
           `!x y. x IN ring_carrier s /\ y IN ring_carrier s /\
                  ring_mul s x y IN q ==> x IN q \/ y IN (q:B->bool)` THEN
          DISCH_THEN(MP_TAC o SPECL [`b1:B`; `b2:B`])] THEN
        ASM_REWRITE_TAC[]]];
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
    SUBGOAL_THEN `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) IN (J:B->bool)`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) IN (q:B->bool)`
      MP_TAC
      THENL
       [UNDISCH_TAC `(J:B->bool) SUBSET q` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL]]] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\v:1. (b:B)`;
                   `f:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`s:B ring`;
      `\i. ring_mul s ((h:A->B)(coeff i (f:(1->num)->A))) (ring_pow s b i)`;
      `0..poly_deg r (f:(1->num)->A)`; `poly_deg r (f:(1->num)->A)`]
     RING_SUM_DELETE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; LE_REFL] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `coeff (poly_deg r f) (f:(1->num)->A) = ring_1 r`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[monic]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                 RING_MUL_LID; RING_POW; RING_SUB_LZERO] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) =
      ring_neg s (ring_neg s (ring_pow s b (poly_deg r f)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_NEG; RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DELETE; IN_NUMSEG] THEN
    STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_POW] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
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
