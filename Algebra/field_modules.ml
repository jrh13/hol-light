(* ========================================================================= *)
(* The module of an algebra and the linear algebra of field extensions.      *)
(*                                                                           *)
(* For a ring homomorphism h: k -> l the ring l is a module over k,          *)
(* algebra_module (k,l) h of Algebra/modules.ml. Library/fieldtheory.ml does *)
(* linear algebra in l over k with notions of its own, ring_span,            *)
(* ring_independent, ring_spanning, ring_basis, ring_matroid,                *)
(* finite_extension and extension_degree, and Library/ring_det.ml has the    *)
(* indexed bases free_basis. They are the notions of the module: ring_span   *)
(* is its span (MODULE_SPAN_ALGEBRA_MODULE) and ring_matroid its matroid;    *)
(* over a field k the independent sets and the bases are the same, a field   *)
(* extension is finite exactly when its module is finitely generated, and    *)
(* then extension_degree is the dimension of the module                      *)
(* (MODULE_DIMENSION_ALGEBRA_MODULE); over any ring a finite basis of the    *)
(* module, enumerated, is a free basis (MODULE_BASIS_IMP_FREE_BASIS). So the *)
(* theorems of Algebra/modules.ml and Algebra/vectorspaces.ml apply to field *)
(* extensions and to algebras that are free of finite rank.                  *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Spans, independent sets, bases and the degree. For a ring homomorphism    *)
(* h: k -> l the span ring_span (k,l) h s is the span of s in the module     *)
(* (MODULE_SPAN_ALGEBRA_MODULE); so the algebra is finitely generated as a   *)
(* module exactly when a finite set spans it, and the matroid of the module  *)
(* is ring_matroid (k,l) h. Over a field k the independent sets and the      *)
(* bases of the module are those of Library/fieldtheory.ml, a field          *)
(* extension is finite exactly when its module is finitely generated, and    *)
(* the dimension of a finitely generated algebra module is                   *)
(* extension_degree (k,l) h; where the module is not finitely generated,     *)
(* extension_degree is 0 and module_dimension is not specified.              *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_ALGEBRA_MODULE = prove
 (`!k l (h:A->B) s.
        ring_homomorphism(k,l) h
        ==> module_span k (algebra_module (k,l) h) s = ring_span (k,l) h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP;
                RING_SPAN_SUBSET] THEN
    ASM_SIMP_TAC[RING_SPAN_0; RING_SPAN_ADD; RING_SPAN_NEG; RING_SPAN_MUL] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN MESON_TAC[RING_SPAN_INC];
    MP_TAC(ISPECL [`k:A ring`; `(ring_additive_group(l:B ring),
                    \a x. ring_mul (l:B ring) ((h:A->B) a) x)`;
                   `s:B->bool`]
                  SUBMODULE_MODULE_SPAN) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                   `\a x. ring_mul (l:B ring) ((h:A->B) a) x`; `s:B->bool`]
                  MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
    MATCH_MP_TAC ring_span_INDUCT THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[]]);;

(* A subring of s that contains the image of h, in the form                  *)
(* subring_generated s t, is finitely generated as a module exactly when a   *)
(* finite set spans it; the span is taken in s.                              *)
let FINITELY_GENERATED_SUBRING_RING_SPAN = prove
 (`!r s (h:A->B) t.
        ring_homomorphism(r,s) h /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier(subring_generated s t)
        ==> (finitely_generated_module r
               (algebra_module (r,subring_generated s t) h) <=>
             ?b. FINITE b /\ b SUBSET ring_carrier s /\
                 ring_span (r,s) h b = ring_carrier(subring_generated s t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`]
    MODULE_SPAN_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[algebra_module; finitely_generated_module;
                  RING_ADDITIVE_GROUP] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [TRANS_TAC SUBSET_TRANS `ring_carrier(subring_generated s t):B->bool` THEN
      ASM_REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `t:B->bool`;
                     `b:B->bool`] RING_SPAN_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b:B->bool`]
      RING_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `t:B->bool`;
                   `b:B->bool`] RING_SPAN_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[]]);;

let FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> (finitely_generated_module r (algebra_module (r,s) h) <=>
             ?b. FINITE b /\ b SUBSET ring_carrier s /\
                 ring_span (r,s) h b = ring_carrier s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `ring_carrier s:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[ring_homomorphism]);;

let MODULE_MATROID_ALGEBRA_MODULE = prove
 (`!k l (h:A->B).
        ring_homomorphism(k,l) h
        ==> module_matroid k (algebra_module (k,l) h) = ring_matroid (k,l) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  REWRITE_TAC[algebra_module; module_matroid; ring_matroid;
              RING_ADDITIVE_GROUP] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM]);;

let MODULE_INDEPENDENT_ALGEBRA_MODULE = prove
 (`!k l (h:A->B) s.
        field k /\ ring_homomorphism(k,l) h
        ==> (module_independent k (algebra_module (k,l) h) s <=>
             ring_independent (k,l) h s)`,
  SIMP_TAC[GSYM MODULE_MATROID_INDEPENDENT; MODULE_ALGEBRA_MODULE;
           MODULE_MATROID_ALGEBRA_MODULE; RING_MATROID_INDEPENDENT]);;

let MODULE_BASIS_ALGEBRA_MODULE = prove
 (`!k l (h:A->B) s.
        field k /\ ring_homomorphism(k,l) h
        ==> (module_basis k (algebra_module (k,l) h) s <=>
             ring_basis (k,l) h s)`,
  SIMP_TAC[GSYM MODULE_MATROID_BASIS; MODULE_ALGEBRA_MODULE;
           MODULE_MATROID_ALGEBRA_MODULE; RING_MATROID_BASIS]);;

let FINITE_EXTENSION_EQ_FINITELY_GENERATED_MODULE = prove
 (`!k l (h:A->B).
        finite_extension (k,l) h <=>
        field_extension (k,l) h /\
        finitely_generated_module k (algebra_module (k,l) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_extension] THEN
  ASM_CASES_TAC `field_extension (k,l) (h:A->B)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN]);;

let MODULE_DIMENSION_ALGEBRA_MODULE = prove
 (`!k l (h:A->B).
        field k /\ ring_homomorphism(k,l) h /\
        finitely_generated_module k (algebra_module (k,l) h)
        ==> module_dimension k (algebra_module (k,l) h) =
            extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[extension_degree] THEN
  ASM_SIMP_TAC[GSYM MODULE_MATROID_ALGEBRA_MODULE; MODULE_ALGEBRA_MODULE;
               MODULE_MATROID_FINITE_DIMENSIONAL;
               MODULE_MATROID_DIMENSION]);;

(* Over any ring, a finite basis b of the module of an algebra h: r -> s     *)
(* spans s in the sense of ring_spanning, and a combination of b with        *)
(* ring_sum is 0 only if all its coefficients are.                           *)
let MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT = prove
 (`!r s (h:A->B) b.
        ring_homomorphism(r,s) h /\ FINITE b /\
        module_basis r (algebra_module (r,s) h) b
        ==> ring_spanning (r,s) h b /\
            !c. (!x. x IN b ==> c x IN ring_carrier r) /\
                ring_sum s b (\x. ring_mul s (h(c x)) x) = ring_0 s
                ==> !x. x IN b ==> c x = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[algebra_module; module_basis;
    module_independent] o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "module_basis")) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; ring_spanning] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBSET_REFL; GROUP_SUM_RING_ADDITIVE_GROUP]);;

(* For a subring t of s that contains the image of r, a finite basis of the  *)
(* module of t lies in t and spans it in s.                                  *)
let MODULE_BASIS_SUBRING_GENERATED = prove
 (`!r s (h:A->B) t b.
        ring_homomorphism(r,s) h /\ t subring_of s /\
        IMAGE h (ring_carrier r) SUBSET t /\ FINITE b /\
        module_basis r (algebra_module (r,subring_generated s t) h) b
        ==> b SUBSET t /\ ring_span (r,s) h b = t /\
            ring_spanning (r,subring_generated s t) h b /\
            !a. (!y. y IN b ==> a y IN ring_carrier r) /\
                ring_sum s b (\y. ring_mul s (h(a y)) y) = ring_0 s
                ==> !y. y IN b ==> a y = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated s t) = (t:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`;
                 `b:B->bool`] MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET t` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_spanning]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_spanning]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SPAN_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:B->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN b` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[subring_of; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

(* Over a field, if a finite family y i, i in E, spans the algebra and has   *)
(* only the trivial relation, the dimension of the algebra module is CARD E. *)
let ALGEBRA_FAMILY_BASIS_DIMENSION = prove
 (`!k s (h:A->B) (y:L->B) E.
        field k /\ ring_homomorphism(k,s) h /\ FINITE E /\
        (!i. i IN E ==> y i IN ring_carrier s) /\
        ring_span (k,s) h (IMAGE y E) = ring_carrier s /\
        (!c. (!i. i IN E ==> c i IN ring_carrier k) /\
             ring_sum s E (\i. ring_mul s (h(c i)) (y i)) = ring_0 s
             ==> !i. i IN E ==> c i = ring_0 k)
        ==> module_dimension k (algebra_module (k,s) h) = CARD E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (y:L->B) E` o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!i j. i IN E /\ j IN E /\ (y:L->B) i = y j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:L`; `j:L`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:L = j` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\l:L. if l = j then ring_1 k
            else if l = i then ring_neg k (ring_1 k)
            else ring_0 (k:A ring)`) THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      SIMP_TAC[RING_0; RING_1; RING_NEG];
      W(fun (_,w) -> MP_TAC(ISPECL
        [`s:B ring`; rand(lhand w); `{i:L,j}`; `E:L->bool`]
        RING_SUM_SUPERSET)) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY;
                      DE_MORGAN_THM] THEN
      ANTS_TAC THENL
       [SIMP_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_2; RING_1; RING_NEG; RING_MUL; RING_MUL_LNEG;
                   RING_MUL_LID; RING_ADD_LNEG];
      DISCH_THEN(MP_TAC o SPEC `j:L`) THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`y:L->B`; `E:L->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FINITE_IMAGE; MODULE_BASIS_PAIR;
               RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP GROUP_SUM_RING_ADDITIVE_GROUP th]) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Indexed bases. Three notions of a basis of l over k stand side by side:   *)
(* ring_basis (k,l) h b of Library/fieldtheory.ml, a basis of the matroid    *)
(* ring_matroid (k,l) h, which is the right notion over a field;             *)
(* module_basis k (algebra_module (k,l) h) b, an independent spanning set of *)
(* the module over any ring, which agrees with it over a field               *)
(* (MODULE_BASIS_ALGEBRA_MODULE); and free_basis (k,l) h n w of              *)
(* Library/ring_det.ml, an indexed family w 0, ..., w (n - 1) in which every *)
(* element has unique coefficients. An enumeration of a finite module basis  *)
(* is a free basis (FREE_BASIS_FROM_MODULE_BASIS), and so is an injective    *)
(* family whose image is a module basis (MODULE_BASIS_IMP_FREE_BASIS).       *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_FROM_MODULE_BASIS = prove
 (`!r (s:B ring) (f:A->B) b.
        ring_homomorphism(r,s) f /\ FINITE b /\
        module_basis r (algebra_module (r,s) f) b
        ==> ?w. free_basis (r,s) f (CARD b) w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module; module_basis; module_independent;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind"))
    ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:B->bool`; `CARD(b:B->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` MP_TAC o
    REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  ABBREV_TAC `m = CARD(b:B->bool)` THEN DISCH_THEN(LABEL_TAC "idx") THEN
  EXISTS_TAC `w:num->B` THEN
  SUBGOAL_THEN
   `(!i j. i < m /\ j < m /\ (w:num->B) i = w j ==> i = j) /\
    b = IMAGE (w:num->B) {i | i < m}`
  MP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    USE_THEN "idx" (fun th -> MESON_TAC[th]);
    REMOVE_THEN "idx" (K ALL_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN
   `!c. ring_sum s (IMAGE (w:num->B) {i | i < m})
          (\x. ring_mul s ((f:A->B) (c x)) x) =
        ring_sum s {i | i < m} (\i. ring_mul s (f(c(w i))) (w i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "inj" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w':B->num. !i. i < m ==> w'((w:num->B) i) = i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(REWRITE_RULE[IN_ELIM_THM]
     (ISPECL [`w:num->B`; `{i:num | i < m}`] INJECTIVE_ON_LEFT_INVERSE))] THEN
    USE_THEN "inj" MATCH_ACCEPT_TAC;
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (w:num->B) {i | i < m} SUBSET ring_carrier s` THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A->B`; `r:A ring`; `s:B ring`;
                   `IMAGE (w:num->B) {i | i < m}`] RING_SPAN_FINITE) THEN
    REMOVE_THEN "ind" (K ALL_TAC) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o MATCH_MP (SET_RULE
     `(s:A->bool) = t ==> !x. x IN s ==> x IN t`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. (c:B->A)((w:num->B) i)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum s {i | i < m}
        (\i. ring_mul s ((f:A->B)((c:num->A)((w':B->num)((w:num->B) i))))
                        (w i)) =
      ring_sum s {i | i < m} (\i. ring_mul s (f(c i)) (w i))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REMOVE_THEN "ind" (MP_TAC o SPECL
     [`IMAGE (w:num->B) {i | i < m}`; `(c:num->A) o (w':B->num)`]) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET_REFL; FORALL_IN_IMAGE;
                 IN_ELIM_THM; o_THM; GROUP_SUM_RING_ADDITIVE_GROUP]]);;

let MODULE_BASIS_IMP_FREE_BASIS = prove
 (`!(r:A ring) (s:B ring) (h:A->B) (d:num) (v:num->B).
        ring_homomorphism(r,s) h /\
        (!i j. i < d /\ j < d /\ v i = v j ==> i = j) /\
        module_basis r (algebra_module (r,s) h) (IMAGE v {i | i < d})
        ==> free_basis (r,s) h d v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module; module_basis; module_independent;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind"))
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c. ring_sum s (IMAGE (v:num->B) {i | i < d})
          (\x. ring_mul s ((h:A->B) (c x)) x) =
        ring_sum s {i | i < d} (\i. ring_mul s (h(c(v i))) (v i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "inj" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:B->num. !i. i < d ==> w((v:num->B) i) = i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(REWRITE_RULE[IN_ELIM_THM]
     (ISPECL [`v:num->B`; `{i:num | i < d}`] INJECTIVE_ON_LEFT_INVERSE))] THEN
    USE_THEN "inj" MATCH_ACCEPT_TAC;
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (v:num->B) {i | i < d} SUBSET ring_carrier s` THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`;
                   `IMAGE (v:num->B) {i | i < d}`] RING_SPAN_FINITE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o MATCH_MP (SET_RULE
     `(s:A->bool) = t ==> !x. x IN s ==> x IN t`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. (c:B->A)((v:num->B) i)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum s {i | i < d}
        (\i. ring_mul s ((h:A->B)((c:num->A)((w:B->num)((v:num->B) i))))
                        (v i)) =
      ring_sum s {i | i < d} (\i. ring_mul s (h(c i)) (v i))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REMOVE_THEN "ind" (MP_TAC o SPECL
     [`IMAGE (v:num->B) {i | i < d}`; `(c:num->A) o (w:B->num)`]) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET_REFL; FORALL_IN_IMAGE;
                 IN_ELIM_THM; o_THM; GROUP_SUM_RING_ADDITIVE_GROUP]]);;
