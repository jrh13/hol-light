(* ========================================================================= *)
(* Artinian modules and rings, and the length of a module (Atiyah-Macdonald, *)
(* Introduction to Commutative Algebra; Eisenbud, Commutative Algebra with a *)
(* View Toward Algebraic Geometry).                                          *)
(*                                                                           *)
(*   artinian_module r M       <=> the proper inclusion of submodules of M   *)
(*                                 is wellfounded: the descending chain      *)
(*                                 condition                                 *)
(*   submodule_chain r M c n   <=> c 0, .., c n are submodules of M, each    *)
(*                                 properly contained in the next            *)
(*   finite_length_module r M  <=> the lengths n of such chains are bounded  *)
(*   module_length r M         the largest such n                            *)
(*   artinian_ring r           <=> the descending chain condition on ideals  *)
(*                                                                           *)
(* module_length r M is specified for modules of finite length only.         *)
(*                                                                           *)
(* Main results: a module has finite length if and only if it is Noetherian  *)
(* and Artinian (FINITE_LENGTH_EQ_NOETHERIAN_ARTINIAN); the length is        *)
(* additive in short exact sequences (MODULE_LENGTH_SHORT_EXACT_SEQUENCE),   *)
(* it is the length of every chain from 0 to M that cannot be refined        *)
(* (MODULE_LENGTH_COMPOSITION_SERIES), and for a finitely generated module   *)
(* over a field it is the dimension. In an Artinian ring every prime ideal   *)
(* is maximal, there are finitely many maximal ideals and the nilradical is  *)
(* nilpotent; an Artinian ring is a finite product of Artinian local rings   *)
(* (ARTINIAN_RING_STRUCTURE); and a ring is Artinian if and only if it is    *)
(* Noetherian and all its prime ideals are maximal (AKIZUKI_HOPKINS).        *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* Artinian modules: the descending chain condition on submodules, in the    *)
(* form that the proper inclusion of submodules is wellfounded; equivalently *)
(* there is no infinite strictly descending sequence of submodules, or every *)
(* nonempty set of submodules has a minimal element. Like the Noetherian     *)
(* modules they are closed under epimorphic images, monomorphic preimages,   *)
(* submodules, quotients, extensions and finite products and sums, and every *)
(* module with a finite carrier is Artinian. A localization of an Artinian   *)
(* module is Artinian (ARTINIAN_MODULE_LOCALIZATION).                        *)
(* ------------------------------------------------------------------------- *)

let artinian_module = new_definition
 `artinian_module (r:A ring) (M:B group#(A->B->B)) <=>
        WF(\s t. submodule r M s /\ submodule r M t /\ s PSUBSET t)`;;

let ARTINIAN_MODULE_EQ_DCC = prove
 (`!r (M:B group#(A->B->B)).
        artinian_module r M <=>
        ~(?s. (!n. submodule r M (s n)) /\ (!n. s(n + 1) PSUBSET s n))`,
  REWRITE_TAC[artinian_module; WF_DCHAIN; ADD1] THEN MESON_TAC[]);;

let ARTINIAN_MODULE_EQ_MINIMAL = prove
 (`!r (M:B group#(A->B->B)).
        artinian_module r M <=>
        !u. ~(u = {}) /\ (!s. s IN u ==> submodule r M s)
            ==> ?k. k IN u /\ !s. s IN u ==> ~(s PSUBSET k)`,
  REWRITE_TAC[artinian_module; WF] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN SET_TAC[]);;

let FINITE_IMP_ARTINIAN_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        FINITE(group_carrier(FST M)) ==> artinian_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN REWRITE_TAC[artinian_module] THEN
  MATCH_MP_TAC(ISPECL
   [`\a b:B->bool. submodule r (G,(e:A->B->B)) a /\
                   submodule r (G,e) b /\ a PSUBSET b`;
    `\t1 t2:B->bool. t1 PSUBSET t2 /\ t2 SUBSET group_carrier G`]
   WF_SUBSET) THEN
  ASM_SIMP_TAC[WF_PSUBSET] THEN MESON_TAC[SUBMODULE_IMP_SUBSET]);;

let ARTINIAN_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f /\ artinian_module r M
        ==> artinian_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`] THEN
  REWRITE_TAC[artinian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_PAIR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  MP_TAC(ISPECL
   [`\s t:B->bool. submodule r (G,(e:A->B->B)) s /\
                   submodule r (G,e) t /\ s PSUBSET t`;
    `\t:C->bool. {x | x IN group_carrier G /\ (f:B->C) x IN t}`]
   WF_MEASURE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:C->bool`; `u:C->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. submodule r (G',(e':A->C->C)) v
        ==> submodule r (G,(e:A->B->B))
              {x | x IN group_carrier G /\ (f:B->C) x IN v}`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->bool) SUBSET group_carrier G' /\ u SUBSET group_carrier G'`
  MP_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(t:C->bool) PSUBSET u` THEN
  UNDISCH_TAC `IMAGE (f:B->C) (group_carrier G) = group_carrier G'` THEN
  SET_TAC[]);;

let ARTINIAN_MODULE_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f /\ artinian_module r N
        ==> artinian_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`] THEN
  REWRITE_TAC[artinian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_PAIR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  MP_TAC(ISPECL
   [`\s t:C->bool. submodule r (G',(e':A->C->C)) s /\
                   submodule r (G',e') t /\ s PSUBSET t`;
    `\s:B->bool. IMAGE (f:B->C) s`] WF_MEASURE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:B->bool`; `t:B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. submodule r (G,(e:A->B->B)) v
        ==> submodule r (G',(e':A->C->C)) (IMAGE (f:B->C) v)`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G`
  MP_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(s:B->bool) PSUBSET t` THEN
  UNDISCH_TAC
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\ (f:B->C) x = f y
          ==> x = y` THEN
  SET_TAC[]);;

let ISOMORPHIC_MODULE_ARTINIANNESS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (artinian_module r M <=> artinian_module r N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?f. module_monomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f) /\
    (?g. module_monomorphism r (N,M) g)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM; isomorphic_module;
                  MODULE_ISOMORPHISM_IMP_MONOMORPHISM];
    ASM_MESON_TAC[ARTINIAN_MODULE_MONOMORPHIC_PREIMAGE]]);;

let ARTINIAN_MODULE_SHORT_EXACT_SEQUENCE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\ module r N /\
        short_exact_module_sequence r (M,N,P) (f,g)
        ==> (artinian_module r N <=>
             artinian_module r M /\ artinian_module r P)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `G'':D group`; `e'':A->D->D`; `f:B->C`; `g:C->D`] THEN
  STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[short_exact_module_sequence;
                  ARTINIAN_MODULE_MONOMORPHIC_PREIMAGE;
                  ARTINIAN_MODULE_EPIMORPHIC_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [SHORT_EXACT_MODULE_SEQUENCE_PAIR; MODULE_EXACTNESS_PAIR;
    MODULE_MONOMORPHISM_PAIR; MODULE_EPIMORPHISM_PAIR; group_monomorphism;
    group_epimorphism]) THEN
  REWRITE_TAC[artinian_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s t:B->bool. submodule r (G,(e:A->B->B)) s /\
                   submodule r (G,e) t /\ s PSUBSET t`;
    `\s t:D->bool. submodule r (G'',(e'':A->D->D)) s /\
                   submodule r (G'',e'') t /\ s PSUBSET t`] WF_LEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    ISPEC `\s:C->bool. {x | x IN group_carrier G /\ (f:B->C) x IN s},
                       IMAGE (g:C->D) s` o
    MATCH_MP (INST_TYPE [`:C->bool`,`:A`] WF_MEASURE_GEN)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:C->bool`; `t:C->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!v. submodule r (G',(e':A->C->C)) v
         ==> submodule r (G,(e:A->B->B))
               {x | x IN group_carrier G /\ (f:B->C) x IN v}) /\
    (!v. submodule r (G',(e':A->C->C)) v
         ==> submodule r (G'',(e'':A->D->D)) (IMAGE (g:C->D) v))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN ASM_MESON_TAC[];
      MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(a:B->bool) SUBSET b /\ (c:D->bool) SUBSET d /\ ~(a = b /\ c = d)
    ==> a PSUBSET b \/ a = b /\ c PSUBSET d`) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(s:C->bool) PSUBSET t` THEN SET_TAC[];
    UNDISCH_TAC `(s:C->bool) PSUBSET t` THEN SET_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(s:C->bool) subgroup_of G' /\ t subgroup_of G' /\
    s SUBSET group_carrier G' /\ t SUBSET group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->bool) SUBSET s` MP_TAC THENL
   [ALL_TAC; UNDISCH_TAC `(s:C->bool) PSUBSET t` THEN SET_TAC[]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?y:C. y IN s /\ (g:C->D) x = g y` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (g:C->D) s = IMAGE g t` THEN
    UNDISCH_TAC `(x:C) IN t` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:C) IN group_carrier G' /\ (y:C) IN group_carrier G' /\ y IN t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s:C->bool) PSUBSET t` THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div G' x y IN group_kernel (G',G'') (g:C->D)`
  MP_TAC THENL
   [ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_DIV] THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV
     (ASSUME `group_homomorphism (G',G'') (g:C->D)`)] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    UNDISCH_TAC `IMAGE (g:C->D) (group_carrier G') = group_carrier G''` THEN
    UNDISCH_TAC `(y:C) IN group_carrier G'` THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check ((=) `group_kernel (G',G'') (g:C->D)` o rand o concl)) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (STRIP_ASSUME_TAC o GSYM)) THEN
  SUBGOAL_THEN `group_div G' x (y:C) IN t` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div G' x (y:C) IN s` ASSUME_TAC THENL
   [UNDISCH_TAC
     `{x | x IN group_carrier G /\ (f:B->C) x IN s} =
      {x | x IN group_carrier G /\ f x IN t}` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = group_mul G' (group_div G' x y) (y:C)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

let ARTINIAN_MODULE_SUBMODULE_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> (artinian_module r M <=>
             artinian_module r (module_on M n) /\
             artinian_module r (quotient_module M n))`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_ON_PAIR] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC ARTINIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x`; `right_coset G (n:B->bool)`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE]);;

let ARTINIAN_MODULE_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        artinian_module r M ==> artinian_module r (module_on M s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC
   (REWRITE_RULE[IMP_CONJ] ARTINIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC `\x:B. x` THEN
  REWRITE_TAC[module_on; module_monomorphism; module_homomorphism; FST; SND;
              GROUP_MONOMORPHISM_INCLUSION; GROUP_HOMOMORPHISM_INCLUSION]);;

let ARTINIAN_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n /\ artinian_module r M
        ==> artinian_module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ARTINIAN_MODULE_EPIMORPHIC_IMAGE THEN
  ASM_MESON_TAC[MODULE_EPIMORPHISM_RIGHT_COSET]);;

let ARTINIAN_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (artinian_module r (prod_module M N) <=>
             artinian_module r M /\ artinian_module r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(H:C group,f:A->C->C)`] MODULE_PROD_MODULE) THEN
  ASM_REWRITE_TAC[prod_module; FST; SND] THEN DISCH_TAC THEN
  MATCH_MP_TAC ARTINIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x,group_id H:C`; `SND:B#C->C`] THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE;
                  SHORT_EXACT_SEQUENCE_PROD_GROUP] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_PAIR; GROUP_HOMOMORPHISM_SND;
              GROUP_HOMOMORPHISM_PAIRED; GROUP_HOMOMORPHISM_ID;
              GROUP_HOMOMORPHISM_TRIVIAL] THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  MODULE_ASM_SIMP_TAC[MODULE_SMUL_ID]);;

let ARTINIAN_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ artinian_module r (M i))
        ==> artinian_module r (sum_module k M)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_ARTINIAN_MODULE THEN
    REWRITE_TAC[sum_module; FST] THEN
    MP_TAC(ISPECL [`{}:K->bool`; `\i. FST((M:K->B group#(A->B->B)) i)`]
      TRIVIAL_SUM_GROUP) THEN
    REWRITE_TAC[NOT_IN_EMPTY; TRIVIAL_GROUP_ALT] THEN
    MESON_TAC[FINITE_SUBSET; FINITE_SING];
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `M:K->B group#(A->B->B)` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `M:K->B group#(A->B->B)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `i:K`; `k:K->bool`; `M:K->B group#(A->B->B)`]
      ISOMORPHIC_SUM_MODULE_INSERT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_ARTINIANNESS) THEN
    ASM_SIMP_TAC[ARTINIAN_PROD_MODULE; MODULE_SUM_MODULE]]);;

let ARTINIAN_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\ (!i. i IN k ==> module r (M i))
        ==> (artinian_module r (product_module k M) <=>
             !i. i IN k ==> artinian_module r (M i))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
      `(M:K->B group#(A->B->B)) i`; `\x:K->B. x i`]
     ARTINIAN_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE;
                 MODULE_EPIMORPHISM_PRODUCT_PROJECTION];
    ASM_SIMP_TAC[GSYM SUM_MODULE_EQ_PRODUCT_MODULE; ARTINIAN_SUM_MODULE]]);;

let ARTINIAN_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ artinian_module r M
        ==> artinian_module (ring_localization r s)
                            (module_localization r s M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[artinian_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t t':B->bool. submodule r (M:B group#(A->B->B)) t /\
                    submodule r M t' /\ t PSUBSET t'`;
    `\n:(B#A->bool)->bool.
        {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
             module_fractionate r s M x IN n}`] WF_MEASURE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:(B#A->bool)->bool`; `n':(B#A->bool)->bool`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_LOCALIZATION_CONTRACTION] THEN
  REWRITE_TAC[PSUBSET; GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_CONTRACTION_SUBSET] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Chains of submodules and the length of a module, as the supremum of the   *)
(* lengths of strictly increasing chains. For a module of finite length it   *)
(* is the length of a longest chain (MODULE_LENGTH), and a chain that no     *)
(* chain exceeds in length gives it (MODULE_LENGTH_UNIQUE). A monomorphism   *)
(* maps a chain of submodules to a chain of the same length                  *)
(* (SUBMODULE_CHAIN_MONOMORPHIC_IMAGE).                                      *)
(* ------------------------------------------------------------------------- *)

let submodule_chain = new_definition
 `submodule_chain (r:A ring) (M:B group#(A->B->B)) c n <=>
        (!i. i <= n ==> submodule r M (c i)) /\
        (!i. i < n ==> c i PSUBSET c(SUC i))`;;

let finite_length_module = new_definition
 `finite_length_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?N. !c n. submodule_chain r M c n ==> n <= N`;;

let module_length = new_definition
 `module_length (r:A ring) (M:B group#(A->B->B)) =
        @N. (?c. submodule_chain r M c N) /\
            !c n. submodule_chain r M c n ==> n <= N`;;

let SUBMODULE_CHAIN_0 = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s ==> submodule_chain r M (\i. s) 0`,
  SIMP_TAC[submodule_chain; LT]);;

let SUBMODULE_CHAIN_MONOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f c n.
        module_monomorphism r (M,N) f /\ submodule_chain r M c n
        ==> submodule_chain r N (\i. IMAGE f (c i)) n`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_MONOMORPHISM_PAIR; group_monomorphism;
              submodule_chain] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`; `c:num->B->bool`; `n:num`] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(c:num->B->bool) i PSUBSET c(SUC i) /\
      c(SUC i) SUBSET group_carrier G`
    MP_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET;
                    ARITH_RULE `i < n ==> SUC i <= n`];
      UNDISCH_TAC
       `!x y. x IN group_carrier G /\ y IN group_carrier G /\
              (f:B->C) x = f y
              ==> x = y` THEN
      SET_TAC[]]]);;

let MODULE_LENGTH = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_length_module r M
        ==> (?c. submodule_chain r M c (module_length r M)) /\
            (!c n. submodule_chain r M c n ==> n <= module_length r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[finite_length_module; module_length] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?N. (?c. submodule_chain r (G:B group,e:A->B->B) c N) /\
        !c n. submodule_chain r (G,e) c n ==> n <= N`
  (ACCEPT_TAC o SELECT_RULE) THEN
  MP_TAC(ISPEC `\n. ?c. submodule_chain r (G:B group,e:A->B->B) c n`
    num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN EXISTS_TAC `(\i. {group_id G}):num->B->bool` THEN
      ASM_SIMP_TAC[SUBMODULE_CHAIN_0; SUBMODULE_TRIVIAL];
      ASM_MESON_TAC[]];
    MESON_TAC[]]);;

let MODULE_LENGTH_UNIQUE = prove
 (`!r (M:B group#(A->B->B)) c n.
        submodule_chain r M c n /\
        (!d m. submodule_chain r M d m ==> m <= n)
        ==> finite_length_module r M /\ module_length r M = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[finite_length_module] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[module_length]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `N:num` THEN
  EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  ASM_MESON_TAC[LE_ANTISYM]);;

(* ------------------------------------------------------------------------- *)
(* Chains of submodules in an interval [t,s]: an interval with no submodule  *)
(* strictly between its ends has chains of length at most 1, and the chain   *)
(* length of [u,s] is at most that of [u,t] plus that of [t,s]. So a chain   *)
(* from 0 to M that cannot be refined, a composition series, has the length  *)
(* of M (MODULE_LENGTH_COMPOSITION_SERIES).                                  *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_CHAIN_INTERVAL_REFL = prove
 (`!r (M:B group#(A->B->B)) s c n.
        submodule_chain r M c n /\
        (!i. i <= n ==> s SUBSET c i /\ c i SUBSET s)
        ==> n = 0`,
  REWRITE_TAC[submodule_chain] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(0 < n) ==> n = 0`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:num->B->bool) 0 = s /\ c(SUC 0) = s` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
    ASM_MESON_TAC[LE_0; ARITH_RULE `0 < n ==> SUC 0 <= n`];
    ALL_TAC] THEN
  UNDISCH_TAC `!i. i < n ==> (c:num->B->bool) i PSUBSET c(SUC i)` THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[PSUBSET_IRREFL]);;

let SUBMODULE_CHAIN_INTERVAL_TWO = prove
 (`!r (M:B group#(A->B->B)) t s c n.
        (!b. submodule r M b /\ t SUBSET b /\ b SUBSET s ==> b = t \/ b = s) /\
        submodule_chain r M c n /\
        (!i. i <= n ==> t SUBSET c i /\ c i SUBSET s)
        ==> n <= 1`,
  REWRITE_TAC[submodule_chain] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(2 <= n) ==> n <= 1`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i <= n ==> (c:num->B->bool) i = t \/ c i = s`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `!i. i < n ==> (c:num->B->bool) i PSUBSET c(SUC i)` THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
  SIMP_TAC[ASSUME `2 <= n`; ARITH_RULE `2 <= n ==> 0 <= n /\ 1 <= n /\
                                       2 <= n /\ 0 < n /\ 1 < n`] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`] THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  MESON_TAC[PSUBSET_TRANS; PSUBSET_IRREFL]);;

let SUBMODULE_CHAIN_INTERVAL_ADD = prove
 (`!r (M:B group#(A->B->B)) u t s N1 N2.
        module r M /\ submodule r M t /\ submodule r M s /\
        u SUBSET t /\ t SUBSET s /\
        (!c n. submodule_chain r M c n /\
               (!i. i <= n ==> u SUBSET c i /\ c i SUBSET t) ==> n <= N1) /\
        (!c n. submodule_chain r M c n /\
               (!i. i <= n ==> t SUBSET c i /\ c i SUBSET s) ==> n <= N2)
        ==> !c n. submodule_chain r M c n /\
                  (!i. i <= n ==> u SUBSET c i /\ c i SUBSET s)
                  ==> n <= N1 + N2`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`; `t:B->bool`;
    `s:B->bool`; `N1:num`; `N2:num`] THEN
  REWRITE_TAC[submodule_chain] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> submodule r (G:B group,e:A->B->B) ((c:num->B->bool) i INTER t) /\
            u SUBSET c i INTER t /\ c i INTER t SUBSET t /\
            submodule r (G,e) (group_setmul G (c i) t) /\
            t SUBSET group_setmul G (c i) t /\ group_setmul G (c i) t SUBSET s`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `submodule r (G:B group,e:A->B->B) (c i) /\ u SUBSET (c:num->B->bool) i /\
      c i SUBSET s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUBMODULE_INTER; INTER_SUBSET; SUBMODULE_GROUP_SETMUL] THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`u SUBSET (c:num->B->bool) i`; `(u:B->bool) SUBSET t`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `w:B`] THEN
      ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; GROUP_MUL_LID;
                    SUBMODULE_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_MUL; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ~((c:num->B->bool) i INTER t = c(SUC i) INTER t) \/
                  ~(group_setmul G (c i) t = group_setmul G (c(SUC i)) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[TAUT `~p \/ ~q <=> ~(p /\ q)`] THEN STRIP_TAC THEN
    UNDISCH_TAC `!i. i < n ==> (c:num->B->bool) i PSUBSET c(SUC i)` THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[PSUBSET] THEN
    REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_MODULAR_EQ THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `t:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_SMT_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`\x:B->bool. submodule r (G:B group,e:A->B->B) x /\ u SUBSET x /\
                 x SUBSET t`;
    `\x:B->bool. submodule r (G:B group,e:A->B->B) x /\ t SUBSET x /\
                 x SUBSET s`;
    `\i:num. (c:num->B->bool) i INTER t`;
    `\i:num. group_setmul G ((c:num->B->bool) i) t`]
   WEAK_CHAIN_PAIR_BOUND) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:num->B->bool`; `m:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (can (find_term ((=) `N1:num`)) o
      concl)) THEN
    EXISTS_TAC `d:num->B->bool` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:num->B->bool`; `m:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (can (find_term ((=) `N2:num`)) o
      concl)) THEN
    EXISTS_TAC `d:num->B->bool` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!i. i < n ==> (c:num->B->bool) i PSUBSET c(SUC i)` THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[PSUBSET] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(a:B->bool) SUBSET b ==> a INTER t SUBSET b INTER t`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    FIRST_ASSUM ACCEPT_TAC]);;

let MODULE_LENGTH_COMPOSITION_SERIES = prove
 (`!r (M:B group#(A->B->B)) c n.
        module r M /\ submodule_chain r M c n /\
        c 0 = {group_id(FST M)} /\ c n = group_carrier(FST M) /\
        (!i b. i < n /\ submodule r M b /\ c i SUBSET b /\ b SUBSET c(SUC i)
               ==> b = c i \/ b = c(SUC i))
        ==> finite_length_module r M /\ module_length r M = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_LENGTH_UNIQUE THEN
  EXISTS_TAC `c:num->B->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule_chain]) THEN
  SUBGOAL_THEN
   `!s. submodule r (M:B group#(A->B->B)) s
        ==> (c:num->B->bool) 0 SUBSET s /\ s SUBSET c n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN
    REWRITE_TAC[submodule] THEN
    MESON_TAC[IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> !d m. submodule_chain r (M:B group#(A->B->B)) d m /\
                  (!i. i <= m ==> c 0 SUBSET d i /\ d i SUBSET c k)
                  ==> m <= k`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `d:num->B->bool` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:num` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule_chain]) THEN
    ASM_MESON_TAC[]] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[LE] THEN
    MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_REFL THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `(c:num->B->bool) 0`;
      `d:num->B->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[ADD1]] THEN
  MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_ADD THEN
  EXISTS_TAC `(c:num->B->bool) k` THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC k <= n ==> k <= n`; GSYM ADD1] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PSUBSET; ARITH_RULE `SUC k <= n ==> k < n`];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `SUC k <= n ==> k <= n`];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `(c:num->B->bool) k`;
      `(c:num->B->bool) (SUC k)`; `d:num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A module has finite length if and only if it is Noetherian and Artinian.  *)
(* ------------------------------------------------------------------------- *)

let FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_length_module r M
        ==> noetherian_module r M /\ artinian_module r M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o REWRITE_RULE[finite_length_module]) THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_ACC; ARTINIAN_MODULE_EQ_DCC;
               GSYM ADD1] THEN
  CONJ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->B->bool` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`s:num->B->bool`; `SUC N`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`\i. (s:num->B->bool)(SUC N - i)`;
                                  `SUC N`])] THEN
  ASM_REWRITE_TAC[submodule_chain; ARITH_RULE `~(SUC N <= N)`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `SUC N - i = SUC(SUC N - SUC i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let NOETHERIAN_ARTINIAN_IMP_FINITE_LENGTH = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ noetherian_module r M /\ artinian_module r M
        ==> finite_length_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. submodule r (G:B group,e:A->B->B) s
        ==> ?N. !c n. (!i. i <= n
                           ==> submodule r (G,e) (c i) /\ c i SUBSET s) /\
                      (!i. i < n ==> c i PSUBSET c(SUC i))
                      ==> n <= N`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `group_carrier G:B->bool`) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER; finite_length_module; submodule_chain] THEN
    MESON_TAC[SUBMODULE_IMP_SUBSET]] THEN
  UNDISCH_TAC `artinian_module r (G:B group,e:A->B->B)` THEN
  REWRITE_TAC[artinian_module; WF_IND] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\s:B->bool.
      submodule r (G,e) s
      ==> ?N. !c n. (!i. i <= n ==> submodule r (G:B group,e:A->B->B) (c i) /\
                                    c i SUBSET s) /\
                    (!i. i < n ==> c i PSUBSET c(SUC i))
                    ==> n <= N`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `s = {group_id G:B}` THENL
   [EXISTS_TAC `0` THEN MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `n:num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC(ARITH_RULE `~(0 < n) ==> n <= 0`) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. i <= n ==> (c:num->B->bool) i = {group_id G}`
    (fun th -> ASM_SIMP_TAC[th; LE_0; ARITH_RULE `0 < n ==> 1 <= n`;
                            GSYM ONE; PSUBSET_IRREFL]) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; SET_RULE
     `(a:B) IN c /\ c SUBSET {a} ==> c = {a}`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{t | submodule r (G:B group,e:A->B->B) t /\ t PSUBSET s}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `{group_id G:B}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; PSUBSET;
                  SING_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "max"))) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= n ==> submodule r (G:B group,e:A->B->B)
                             ((c:num->B->bool) i INTER t) /\
                   c i INTER t SUBSET t /\
                   submodule r (G,e) (group_setmul G (c i) t) /\
                   (group_setmul G (c i) t = t \/ group_setmul G (c i) t = s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_INTER; INTER_SUBSET; SUBMODULE_GROUP_SETMUL] THEN
    SUBGOAL_THEN
     `t SUBSET group_setmul G ((c:num->B->bool) i) t /\
      group_setmul G (c i) t SUBSET s`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC [`group_id G:B`; `w:B`] THEN
        ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; GROUP_MUL_LID;
                      SUBMODULE_IMP_SUBSET; SUBSET];
        ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_MUL; SUBSET]];
      ALL_TAC] THEN
    ASM_CASES_TAC `group_setmul G ((c:num->B->bool) i) t = s` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "max" (MP_TAC o SPEC `group_setmul G ((c:num->B->bool) i) t`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; PSUBSET];
      UNDISCH_TAC `t SUBSET group_setmul G ((c:num->B->bool) i) t` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ~((c:num->B->bool) i INTER t = c(SUC i) INTER t) \/
                  ~(group_setmul G (c i) t = group_setmul G (c(SUC i)) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[TAUT `~p \/ ~q <=> ~(p /\ q)`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`)) (concl th)))
    THEN ASM_REWRITE_TAC[PSUBSET] THEN
    REWRITE_TAC[TAUT `~(p /\ ~q) <=> p ==> q`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_MODULAR_EQ THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `t:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_SMT_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`\x:B->bool. submodule r (G:B group,e:A->B->B) x /\ x SUBSET t`;
    `\x:B->bool. x = t \/ x = s`;
    `\i. (c:num->B->bool) i INTER t`;
    `\i. group_setmul G ((c:num->B->bool) i) t`] WEAK_CHAIN_PAIR_BOUND) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`d:num->B->bool`; `m:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(2 <= m) ==> m <= 1`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th))
    THEN FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN
      MP_TAC(SPEC `2` th)) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= m ==> 0 <= m /\ 1 <= m /\ 2 <= m /\
                                        0 < m /\ 1 < m`] THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`] THEN
    REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
    MESON_TAC[PSUBSET_TRANS; PSUBSET_IRREFL];
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!i. i < n ==> (c:num->B->bool) i PSUBSET c(SUC i)` THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[PSUBSET] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(a:B->bool) SUBSET b ==> a INTER t SUBSET b INTER t`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    FIRST_ASSUM ACCEPT_TAC]);;

let FINITE_LENGTH_EQ_NOETHERIAN_ARTINIAN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finite_length_module r M <=>
             noetherian_module r M /\ artinian_module r M)`,
  MESON_TAC[FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN;
            NOETHERIAN_ARTINIAN_IMP_FINITE_LENGTH]);;

(* ------------------------------------------------------------------------- *)
(* Length is additive on short exact sequences, and in particular on a       *)
(* submodule and its quotient; a module has length zero exactly when it is   *)
(* trivial.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_LENGTH_SHORT_EXACT_SEQUENCE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> (finite_length_module r M2 <=>
             finite_length_module r M1 /\ finite_length_module r M3) /\
            (finite_length_module r M2
             ==> module_length r M2 =
                 module_length r M1 + module_length r M3)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `u:B->C`; `v:C->D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `module r (G3:D group,e3:A->D->D)` ASSUME_TAC THENL
     [MP_TAC th THEN REWRITE_TAC[short_exact_module_sequence] THEN
      ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE];
      ASSUME_TAC th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_module_sequence; module_exactness; module_monomorphism;
    module_epimorphism; group_monomorphism; group_epimorphism]) THEN
  SUBGOAL_THEN
   `!s t. s PSUBSET t /\ t SUBSET group_carrier G1
          ==> IMAGE (u:B->C) s PSUBSET IMAGE u t`
  (LABEL_TAC "H1") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!x y. x IN group_carrier G1 /\ y IN group_carrier G1 /\
                       (u:B->C) x = u y ==> x = y` THEN
    MAP_EVERY UNDISCH_TAC
     [`(s:B->bool) PSUBSET t`; `(t:B->bool) SUBSET group_carrier G1`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s PSUBSET t /\ t SUBSET group_carrier G3
          ==> {x | x IN group_carrier G2 /\ (v:C->D) x IN s} PSUBSET
              {x | x IN group_carrier G2 /\ v x IN t}`
  (LABEL_TAC "H2") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `IMAGE (v:C->D) (group_carrier G2) = group_carrier G3` THEN
    MAP_EVERY UNDISCH_TAC
     [`(s:D->bool) PSUBSET t`; `(t:D->bool) SUBSET group_carrier G3`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s SUBSET group_carrier G1 /\ group_id G3 IN t
          ==> IMAGE (u:B->C) s SUBSET
              {x | x IN group_carrier G2 /\ (v:C->D) x IN t}`
  (LABEL_TAC "H3") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_image (G1,G2) (u:B->C) = group_kernel (G2,G3) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel] THEN
    MAP_EVERY UNDISCH_TAC
     [`(s:B->bool) SUBSET group_carrier G1`; `group_id G3 IN (t:D->bool)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c'. submodule r (G2:C group,e2:A->C->C) c /\ submodule r (G2,e2) c' /\
           c SUBSET c' /\
           {x | x IN group_carrier G1 /\ (u:B->C) x IN c} =
           {x | x IN group_carrier G1 /\ u x IN c'} /\
           IMAGE (v:C->D) c = IMAGE v c'
           ==> c = c'`
  (LABEL_TAC "H4") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:C->D) x IN IMAGE v c` MP_TAC THENL
     [UNDISCH_TAC `IMAGE (v:C->D) c = IMAGE v c'` THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(c:C->bool) SUBSET group_carrier G2 /\ c' SUBSET group_carrier G2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e2:A->C->C`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:C) IN group_carrier G2 /\ y IN group_carrier G2 /\ y IN c'`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:C) IN c'`; `(y:C) IN c`; `(c:C->bool) SUBSET c'`;
        `(c':C->bool) SUBSET group_carrier G2`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_div G2 x y IN group_kernel (G2,G3) (v:C->D)`
    MP_TAC THENL
     [ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_DIV] THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV
       (ASSUME `group_homomorphism (G2,G3) (v:C->D)`)] THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      UNDISCH_TAC `group_homomorphism (G2,G3) (v:C->D)` THEN
      REWRITE_TAC[group_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      UNDISCH_TAC `(y:C) IN group_carrier G2` THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check ((=) `group_kernel (G2,G3) (v:C->D)` o rand o concl)) THEN
    REWRITE_TAC[group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (STRIP_ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN `group_div G2 x (y:C) IN c` ASSUME_TAC THENL
     [SUBGOAL_THEN `(z:B) IN {x | x IN group_carrier G1 /\ (u:B->C) x IN c}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `e2:A->C->C`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = group_mul G2 (group_div G2 x y) (y:C)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e2:A->C->C`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a p b q. submodule_chain r (G1:B group,e1:A->B->B) a p /\
              submodule_chain r (G3:D group,e3:A->D->D) b q
              ==> ?c. submodule_chain r (G2:C group,e2:A->C->C) c (p + q)`
  (LABEL_TAC "C1") THENL
   [MAP_EVERY X_GEN_TAC
     [`a:num->B->bool`; `p:num`; `b:num->D->bool`; `q:num`] THEN
    REWRITE_TAC[submodule_chain] THEN STRIP_TAC THEN
    EXISTS_TAC
     `\i:num. if i <= p then IMAGE (u:B->C) (a i)
          else {x | x IN group_carrier G2 /\ (v:C->D) x IN b(i - p)}` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [COND_CASES_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `(G1:B group,e1:A->B->B)` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
        MAP_EVERY EXISTS_TAC [`G3:D group`; `e3:A->D->D`] THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `SUC i <= p` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `i:num <= p` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; USE_THEN "H1" MATCH_MP_TAC] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e1:A->B->B`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `i:num <= p` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `SUC i - p = SUC 0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_PSUBSET_TRANS THEN
      EXISTS_TAC `{x | x IN group_carrier G2 /\ (v:C->D) x IN b 0}` THEN
      CONJ_TAC THENL
       [USE_THEN "H3" MATCH_MP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
          MAP_EVERY EXISTS_TAC [`r:A ring`; `e1:A->B->B`] THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC IN_SUBGROUP_ID THEN
          MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
          MAP_EVERY EXISTS_TAC [`r:A ring`; `e3:A->D->D`] THEN
          ASM_SIMP_TAC[LE_0]];
        USE_THEN "H2" MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `e3:A->D->D`] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      SUBGOAL_THEN `SUC i - p = SUC(i - p)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; USE_THEN "H2" MATCH_MP_TAC] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e3:A->D->D`] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c n N1 N3.
        submodule_chain r (G2:C group,e2:A->C->C) c n /\
        (!a m. submodule_chain r (G1:B group,e1:A->B->B) a m ==> m <= N1) /\
        (!b m. submodule_chain r (G3:D group,e3:A->D->D) b m ==> m <= N3)
        ==> n <= N1 + N3`
  (LABEL_TAC "C2") THENL
   [MAP_EVERY X_GEN_TAC [`c:num->C->bool`; `n:num`; `N1:num`; `N3:num`] THEN
    REWRITE_TAC[submodule_chain] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`submodule r (G1:B group,e1:A->B->B)`;
      `submodule r (G3:D group,e3:A->D->D)`;
      `\i. {x | x IN group_carrier G1 /\ (u:B->C) x IN (c:num->C->bool) i}`;
      `\i. IMAGE (v:C->D) ((c:num->C->bool) i)`] WEAK_CHAIN_PAIR_BOUND) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
        MAP_EVERY EXISTS_TAC [`G2:C group`; `e2:A->C->C`] THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `(G2:C group,e2:A->C->C)` THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->C->bool) i SUBSET c(SUC i)` MP_TAC THENL
       [UNDISCH_TAC `!i. i < n ==> (c:num->C->bool) i PSUBSET c(SUC i)` THEN
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[PSUBSET];
        SET_TAC[]];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->C->bool) i PSUBSET c(SUC i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[PSUBSET; TAUT `~p \/ ~q <=> ~(p /\ q)`] THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `~((c:num->C->bool) i = c(SUC i))` THEN
      REWRITE_TAC[] THEN USE_THEN "H4" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p <=> q) /\ (p /\ q ==> r) ==> (p <=> q) /\ (p ==> r)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[finite_length_module] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN CONJ_TAC THEN
      EXISTS_TAC `N:num` THENL
       [MAP_EVERY X_GEN_TAC [`a:num->B->bool`; `p:num`] THEN DISCH_TAC THEN
        REMOVE_THEN "C1" (MP_TAC o SPECL
         [`a:num->B->bool`; `p:num`; `(\i. {group_id G3}):num->D->bool`;
          `0`]);
        MAP_EVERY X_GEN_TAC [`b:num->D->bool`; `q:num`] THEN DISCH_TAC THEN
        REMOVE_THEN "C1" (MP_TAC o SPECL
         [`(\i. {group_id G1}):num->B->bool`; `0`; `b:num->D->bool`;
          `q:num`])] THEN
      ASM_SIMP_TAC[SUBMODULE_CHAIN_0; SUBMODULE_TRIVIAL; ADD_CLAUSES];
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_TAC `N1:num`) (X_CHOOSE_TAC `N3:num`)) THEN
      EXISTS_TAC `N1 + N3:num` THEN
      MAP_EVERY X_GEN_TAC [`c:num->C->bool`; `n:num`] THEN DISCH_TAC THEN
      USE_THEN "C2" MATCH_MP_TAC THEN EXISTS_TAC `c:num->C->bool` THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`] MODULE_LENGTH) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G2:C group,e2:A->C->C)`] MODULE_LENGTH) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G3:D group,e3:A->D->D)`] MODULE_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num->D->bool`) ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:num->C->bool`) ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:num->B->bool`) ASSUME_TAC) THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [USE_THEN "C2" MATCH_MP_TAC THEN EXISTS_TAC `c:num->C->bool` THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "C1" (MP_TAC o SPECL
       [`a:num->B->bool`; `module_length r (G1:B group,e1:A->B->B)`;
        `b:num->D->bool`; `module_length r (G3:D group,e3:A->D->D)`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num->C->bool`) THEN
      UNDISCH_TAC
       `!c n. submodule_chain r (G2:C group,e2:A->C->C) c n
              ==> n <= module_length r (G2,e2)` THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `d:num->C->bool` THEN
      ASM_REWRITE_TAC[]]]);;

let MODULE_LENGTH_SUBMODULE_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> (finite_length_module r M <=>
             finite_length_module r (module_on M n) /\
             finite_length_module r (quotient_module M n)) /\
            (finite_length_module r M
             ==> module_length r M =
                 module_length r (module_on M n) +
                 module_length r (quotient_module M n))`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_ON_PAIR] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULE_LENGTH_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x`; `right_coset G (n:B->bool)`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_QUOTIENT_MODULE;
               SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE]);;

let MODULE_LENGTH_EQ_0 = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_length_module r M
        ==> (module_length r M = 0 <=> trivial_group(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] MODULE_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:num->B->bool`) ASSUME_TAC) THEN
  REWRITE_TAC[trivial_group] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\i. if i = 0 then {group_id G} else group_carrier G:B->bool`; `1`] o
     check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[ARITH] THEN REWRITE_TAC[submodule_chain] THEN
    CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL; SUBMODULE_CARRIER];
      SUBGOAL_THEN `i = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[NOT_SUC; PSUBSET; SING_SUBSET; GROUP_ID] THEN
      ASM_MESON_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE `~(0 < n) ==> n = 0`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `submodule r (G:B group,e:A->B->B) (c 0) /\
      submodule r (G,e) (c(SUC 0)) /\
      (c:num->B->bool) 0 PSUBSET c(SUC 0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `submodule_chain r (G:B group,e:A->B->B) c (module_length r (G,e))` THEN
      REWRITE_TAC[submodule_chain] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. submodule r (G:B group,e:A->B->B) s ==> s = {group_id G}`
    MP_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(SET_RULE `(a:B) IN s /\ s SUBSET {a} ==> s = {a}`) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `{group_id G:B}`)) THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID;
                    SUBMODULE_IMP_SUBSET];
      DISCH_THEN(fun th -> MP_TAC(SPEC `(c:num->B->bool) 0` th) THEN
                           MP_TAC(SPEC `(c:num->B->bool)(SUC 0)` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
      ASM_MESON_TAC[PSUBSET_IRREFL]]]);;

let MODULE_LENGTH_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ trivial_group(FST M)
        ==> finite_length_module r M /\ module_length r M = 0`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `finite_length_module r (G:B group,e:A->B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_length_module] THEN EXISTS_TAC `0:num` THEN
    MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `n:num`] THEN
    REWRITE_TAC[submodule_chain] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 0 <=> n = 0`] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0:num`) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `0:num` th) THEN
                            MP_TAC(SPEC `1:num` th)) THEN
    ASM_SIMP_TAC[ARITH_RULE `~((n:num) = 0) ==> 1 <= n /\ 0 < n`; LE_0;
                 ARITH_RULE `SUC 0 = 1`] THEN
    REWRITE_TAC[submodule; subgroup_of] THEN
    UNDISCH_TAC `trivial_group(G:B group)` THEN
    REWRITE_TAC[trivial_group] THEN SET_TAC[];
    ASM_MESON_TAC[MODULE_LENGTH_EQ_0; FST]]);;

(* ------------------------------------------------------------------------- *)
(* Lengths along homomorphisms and under a change of the ring. An            *)
(* epimorphism does not increase the length, and a module that embeds in a   *)
(* module of finite length has finite length at most that length; a module   *)
(* has finite length exactly when the kernel and the image of an epimorphism *)
(* out of it do, and its length is then the sum of their lengths. Isomorphic *)
(* modules have the same length, and the kernel and the cokernel of an       *)
(* endomorphism of a module of finite length have the same length.           *)
(* Restriction of scalars along a ring epimorphism changes neither the       *)
(* submodules nor the length, and a localization of a module of finite       *)
(* length has finite length, at most that of the module.                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_LENGTH_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f /\
        finite_length_module r M
        ==> finite_length_module r N /\
            module_length r N <= module_length r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `G':C group`; `e':A->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_PAIR]) THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (group_kernel (G,G') (f:B->C))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated G (group_kernel (G,G') (f:B->C)),
                   e:A->B->B)`;
                 `(G:B group,e:A->B->B)`; `(G':C group,e':A->C->C)`;
                 `\x:B. x`; `f:B->C`] MODULE_LENGTH_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
    REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE; SHORT_EXACT_SEQUENCE] THEN
    ASM_REWRITE_TAC[GROUP_MONOMORPHISM_INCLUSION] THEN CONJ_TAC THENL
     [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION];
      REWRITE_TAC[group_image; IMAGE_ID] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_MESON_TAC[SUBGROUP_GROUP_KERNEL; group_epimorphism]];
    ASM_SIMP_TAC[] THEN ARITH_TAC]);;

let MODULE_LENGTH_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_monomorphism r (M,N) f /\
        finite_length_module r N
        ==> finite_length_module r M /\
            module_length r M <= module_length r N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. submodule_chain r (M:B group#(A->B->B)) c n
          ==> submodule_chain r (N:C group#(A->C->C))
                (\i. IMAGE (f:B->C) (c i)) n`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_CHAIN_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `finite_length_module r (N:C group#(A->C->C))` THEN
    REWRITE_TAC[finite_length_module] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->B->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?k d. submodule_chain r (N:C group#(A->C->C)) d k /\
          !d' n. submodule_chain r N d' n ==> n <= k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `\n. ?d. submodule_chain r (N:C group#(A->C->C)) d n`
      num_MAX) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[];
        UNDISCH_TAC `finite_length_module r (N:C group#(A->C->C))` THEN
        REWRITE_TAC[finite_length_module] THEN MESON_TAC[]];
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:C group#(A->C->C)`; `d:num->C->bool`; `k:num`]
   MODULE_LENGTH_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_MESON_TAC[]);;

let MODULE_LENGTH_EPIMORPHISM_KERNEL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f
        ==> (finite_length_module r M <=>
             finite_length_module r
               (module_on M (group_kernel (FST M,FST N) f)) /\
             finite_length_module r N) /\
            (finite_length_module r M
             ==> module_length r M =
                 module_length r
                   (module_on M (group_kernel (FST M,FST N) f)) +
                 module_length r N)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_ON_PAIR; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `G':C group`; `e':A->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_PAIR]) THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (group_kernel (G,G') (f:B->C))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_LENGTH_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x`; `f:B->C`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE; SHORT_EXACT_SEQUENCE] THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_INCLUSION] THEN CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION];
    REWRITE_TAC[group_image; IMAGE_ID] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_MESON_TAC[SUBGROUP_GROUP_KERNEL; group_epimorphism]]);;

let ISOMORPHIC_MODULE_LENGTH = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (finite_length_module r M <=> finite_length_module r N) /\
            module_length r M = module_length r N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?f. module_monomorphism r
          (M:B group#(A->B->B),N:C group#(A->C->C)) f) /\
    (?g. module_monomorphism r (N,M) g)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM; isomorphic_module;
                  MODULE_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (?c. submodule_chain r (M:B group#(A->B->B)) c n) <=>
        (?c. submodule_chain r (N:C group#(A->C->C)) c n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `\i. IMAGE (f:B->C) ((c:num->B->bool) i)`;
      EXISTS_TAC `\i. IMAGE (g:C->B) ((c:num->C->bool) i)`] THEN
    MATCH_MP_TAC SUBMODULE_CHAIN_MONOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[finite_length_module; module_length] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]]]);;

let MODULE_LENGTH_KERNEL_COKERNEL = prove
 (`!(r:A ring) G (e:A->B->B) f.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        finite_length_module r (G,e)
        ==> finite_length_module r
              (subgroup_generated G (group_kernel (G,G) f),e) /\
            finite_length_module r (quotient_module (G,e) (group_image (G,G)
              f)) /\
            module_length r (subgroup_generated G (group_kernel (G,G) f),e) =
            module_length r (quotient_module (G,e) (group_image (G,G) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `i = group_image (G:B group,G) f` THEN
  SUBGOAL_THEN `submodule (r:A ring) (G,(e:A->B->B)) (i:B->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `e:A->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring)
      ((G,(e:A->B->B)),(subgroup_generated G i,e)) (f:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
    SUBGOAL_THEN `group_carrier(subgroup_generated G i) = (i:B->bool)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `(G:B group,(e:A->B->B))`; `i:B->bool`; `f:B->B`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[module_on; FST; SND] THEN ANTS_TAC THENL
     [EXPAND_TAC "i" THEN REWRITE_TAC[group_image; SUBSET_REFL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
      MP_TAC(GEN_REWRITE_RULE I [module_homomorphism] th)) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "i" THEN REWRITE_TAC[group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(subgroup_generated G (i:B->bool),(e:A->B->B))`; `f:B->B`]
    MODULE_LENGTH_EPIMORPHISM_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `i:B->bool`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; module_on; FST; SND] THEN
  SUBGOAL_THEN
   `group_kernel (G,subgroup_generated G i) (f:B->B) = group_kernel (G,G) f`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; SUBGROUP_GENERATED]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MODULE_LENGTH_RESTRICT_SCALARS_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_epimorphism(r,s) h
        ==> (finite_length_module r (restrict_scalars h M) <=>
             finite_length_module s M) /\
            module_length r (restrict_scalars h M) = module_length s M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[finite_length_module; module_length; submodule_chain;
                MATCH_MP SUBMODULE_RESTRICT_SCALARS_EPIMORPHISM th]));;

let MODULE_LENGTH_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finite_length_module r M
        ==> finite_length_module (ring_localization r s)
                                 (module_localization r s M) /\
            module_length (ring_localization r s)
                          (module_localization r s M) <=
            module_length r M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. submodule_chain (ring_localization r s)
                          (module_localization r s (M:B group#(A->B->B))) c n
          ==> n <= module_length r M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    EXISTS_TAC
     `\i. {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
               module_fractionate r s M x IN
               (c:num->(B#A->bool)->bool) i}` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule_chain]) THEN
    REWRITE_TAC[submodule_chain] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_LOCALIZATION_CONTRACTION THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[PSUBSET; GSYM SUBSET_ANTISYM_EQ] THEN
      SUBGOAL_THEN
       `submodule (ring_localization r s)
                  (module_localization r s (M:B group#(A->B->B))) (c i) /\
        submodule (ring_localization r s)
                  (module_localization r s M) (c(SUC i)) /\
        (c:num->(B#A->bool)->bool) i PSUBSET c(SUC i)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`];
        ASM_SIMP_TAC[MODULE_LOCALIZATION_CONTRACTION_SUBSET] THEN
        ASM SET_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[finite_length_module] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s (M:B group#(A->B->B))`] MODULE_LENGTH) THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]]);;

(* ------------------------------------------------------------------------- *)
(* Products, sums and free modules. The length is additive on products and   *)
(* on finite sums, so the free module on a finite set k has CARD k times the *)
(* length of the ring. A field has length 1 as a module over itself, and     *)
(* over a field the length of a finitely generated module is its dimension.  *)
(* ------------------------------------------------------------------------- *)

let MODULE_LENGTH_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (finite_length_module r (prod_module M N) <=>
             finite_length_module r M /\ finite_length_module r N) /\
            (finite_length_module r M /\ finite_length_module r N
             ==> module_length r (prod_module M N) =
                 module_length r M + module_length r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C)`;
                 `(H:C group,f:A->C->C)`;
                 `\x:B. x,group_id(H:C group)`; `SND:B#C->C`]
         MODULE_LENGTH_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN
    MP_TAC(ISPECL [`G:B group`; `H:C group`]
      SHORT_EXACT_SEQUENCE_PROD_GROUP) THEN
    REWRITE_TAC[SHORT_EXACT_SEQUENCE; group_monomorphism;
                group_epimorphism] THEN
    STRIP_TAC THEN
    REWRITE_TAC[short_exact_module_sequence; module_monomorphism;
                module_exactness; module_epimorphism; group_monomorphism;
                group_epimorphism] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS;
                 MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS] THEN
    ASM_REWRITE_TAC[prod_module; FST];
    SMT_TAC[]]);;

let MODULE_LENGTH_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ finite_length_module r (M i))
        ==> finite_length_module r (sum_module k M) /\
            module_length r (sum_module k M) =
            nsum k (\i. module_length r (M i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NSUM_CLAUSES] THEN
    MATCH_MP_TAC MODULE_LENGTH_TRIVIAL THEN
    SIMP_TAC[MODULE_SUM_MODULE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[sum_module; TRIVIAL_SUM_GROUP; NOT_IN_EMPTY];
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `M:K->B group#(A->B->B)` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `M:K->B group#(A->B->B)`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `i:K`; `k:K->bool`; `M:K->B group#(A->B->B)`]
      ISOMORPHIC_SUM_MODULE_INSERT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `sum_module ((i:K) INSERT k) (M:K->B group#(A->B->B))`;
      `prod_module ((M:K->B group#(A->B->B)) i) (sum_module k M)`]
     ISOMORPHIC_MODULE_LENGTH) THEN
    MP_TAC(ISPECL [`r:A ring`; `(M:K->B group#(A->B->B)) i`;
                   `sum_module k (M:K->B group#(A->B->B))`]
      MODULE_LENGTH_PROD_MODULE) THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_PROD_MODULE; IN_INSERT;
                 NSUM_CLAUSES]]);;

let MODULE_LENGTH_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k /\ finite_length_module r (ring_module r)
        ==> finite_length_module r (free_module r k) /\
            module_length r (free_module r k) =
            CARD k * module_length r (ring_module r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module (r:A ring)`]
    MODULE_LENGTH_SUM_MODULE) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; NSUM_CONST]);;

let MODULE_LENGTH_RING_MODULE_FIELD = prove
 (`!r:A ring.
        field r
        ==> finite_length_module r (ring_module r) /\
            module_length r (ring_module r) = 1`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [FIELD_EQ_TRIVIAL_IDEALS]) THEN
  MATCH_MP_TAC MODULE_LENGTH_UNIQUE THEN
  EXISTS_TAC `\i. if i = 0 then {ring_0 r:A} else ring_carrier r` THEN
  REWRITE_TAC[submodule_chain; SUBMODULE_RING_MODULE; NOT_SUC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_IDEAL_0; RING_IDEAL_CARRIER];
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    UNDISCH_TAC `~trivial_ring(r:A ring)` THEN REWRITE_TAC[trivial_ring] THEN
    MP_TAC(ISPEC `r:A ring` RING_0) THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC [`d:num->A->bool`; `m:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ideals") (LABEL_TAC "strict")) THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i <= m
          ==> (d:num->A->bool) i = {ring_0 r} \/ d i = ring_carrier r`
    (LABEL_TAC "two") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "strict" (fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) THEN
    REMOVE_THEN "two" (fun th ->
      MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `1` th) THEN
      MP_TAC(SPEC `0` th)) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (ARITH_RULE
     `1 < m ==> 0 <= m /\ 1 <= m /\ 2 <= m /\ 0 < m /\ 1 < m`) th]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[PSUBSET_IRREFL] THEN SET_TAC[]]);;

let MODULE_LENGTH_EQ_DIMENSION = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ module r M /\ finitely_generated_module r M
        ==> finite_length_module r M /\
            module_length r M = module_dimension r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`] MODULE_LENGTH_FREE_MODULE) THEN
  ASM_SIMP_TAC[MODULE_LENGTH_RING_MODULE_FIELD; MULT_CLAUSES] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `(G:B group,e:A->B->B)`] ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_FREE_MODULE_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* The length of the quotients r/j as modules over r. For a regular element  *)
(* b, length r/(a b) = length r/(a) + length r/(b), so the length of         *)
(* r/(prod_i q_i) is the sum of the lengths of the r/(q_i) for regular q_i;  *)
(* and length r/k <= length r/j for ideals j SUBSET k, with equality only    *)
(* for j = k when r/j has finite length.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_LENGTH_QUOTIENT_RING_MUL = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ ring_regular r b
        ==> (finite_length_module r
              (quotient_module (ring_module r)
                               (ideal_generated r {ring_mul r a b})) <=>
             finite_length_module r
              (quotient_module (ring_module r) (ideal_generated r {a})) /\
             finite_length_module r
              (quotient_module (ring_module r) (ideal_generated r {b}))) /\
            (finite_length_module r
              (quotient_module (ring_module r)
                               (ideal_generated r {ring_mul r a b}))
             ==> module_length r
                   (quotient_module (ring_module r)
                                    (ideal_generated r {ring_mul r a b})) =
                 module_length r
                   (quotient_module (ring_module r) (ideal_generated r {a})) +
                 module_length r
                   (quotient_module (ring_module r) (ideal_generated r {b})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_mul r a b} SUBSET ideal_generated r {b:A}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_MUL; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_DIVIDES_TRANS; RING_DIVIDES_LMUL; RING_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r (ideal_generated r {ring_mul r a b:A}) /\
    ring_ideal r (ideal_generated r {a:A}) /\
    ring_ideal r (ideal_generated r {b:A})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ideal_generated r {ring_mul r a b:A}) normal_subgroup_of
    ring_additive_group r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP;
                 RING_IDEAL_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier r /\
         SND(quotient_module (ring_module r)
               (ideal_generated r {ring_mul r a b}))
            c (right_coset (ring_additive_group r)
                           (ideal_generated r {ring_mul r a b}) b) =
         group_id(FST(quotient_module (ring_module r)
                        (ideal_generated r {ring_mul r a b})))} =
    ideal_generated r {a:A}`
  ASSUME_TAC THENL
   [REWRITE_TAC[quotient_module; ring_module] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:A` THEN
    ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`;
                   `ideal_generated r {ring_mul r a b:A}`]
      QUOTIENT_MODULE_SMUL) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                SUBMODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
      lhand o snd) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBGROUP; RING_ADDITIVE_GROUP; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_MUL] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(ISPECL [`r:A ring`; `b:A`] RING_MUL_RCANCEL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN ASM_SMT_TAC[RING_MUL_AC; RING_MUL];
      ASM_MESON_TAC[RING_MUL_AC; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (quotient_module (ring_module r)
                     (ideal_generated r {ring_mul r a b}))
      {right_coset (ring_additive_group r)
                   (ideal_generated r {ring_mul r a b}) (b:A)} =
    IMAGE (right_coset (ring_additive_group r)
                       (ideal_generated r {ring_mul r a b}))
          (ideal_generated r {b})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`;
                   `ideal_generated r {ring_mul r a b:A}`;
                   `{b:A}`] MODULE_SPAN_QUOTIENT_MODULE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                MODULE_SPAN_RING_MODULE; IMAGE_CLAUSES] THEN
    ASM_REWRITE_TAC[SING_SUBSET; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (ring_additive_group r) (ideal_generated r {ring_mul r a b})
                (b:A)
    IN group_carrier(FST(quotient_module (ring_module r)
                           (ideal_generated r {ring_mul r a b})))`
  ASSUME_TAC THENL
   [REWRITE_TAC[quotient_module; ring_module] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (ring_module r)
           (ideal_generated r {ring_mul r a b:A}))`;
    `SND(quotient_module (ring_module r)
           (ideal_generated r {ring_mul r a b:A}))`;
    `right_coset (ring_additive_group r) (ideal_generated r {ring_mul r a b})
                 (b:A)`] ISOMORPHIC_MODULE_CYCLIC) THEN
  ASM_SIMP_TAC[PAIR; MODULE_QUOTIENT_RING_MODULE;
               module_element_annihilator] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule r (quotient_module (ring_module r)
                   (ideal_generated r {ring_mul r a b}))
      (IMAGE (right_coset (ring_additive_group r)
                          (ideal_generated r {ring_mul r a b}))
             (ideal_generated r {b:A}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `quotient_module (ring_module r) (ideal_generated r {ring_mul r a b:A})`;
      `{right_coset (ring_additive_group r)
                    (ideal_generated r {ring_mul r a b}) (b:A)}`]
     SUBMODULE_MODULE_SPAN) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (ring_module r) (ideal_generated r {ring_mul r a b:A})`;
    `IMAGE (right_coset (ring_additive_group r)
                        (ideal_generated r {ring_mul r a b}))
           (ideal_generated r {b:A})`]
   MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; module_on] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `ideal_generated r {b:A}`;
                 `ideal_generated r {ring_mul r a b:A}`]
    THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module
      (quotient_module (ring_module r) (ideal_generated r {ring_mul r a b:A}))
      (IMAGE (right_coset (ring_additive_group r)
                          (ideal_generated r {ring_mul r a b}))
             (ideal_generated r {b:A}))`;
    `quotient_module (ring_module r) (ideal_generated r {b:A})`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (ring_module r) (ideal_generated r {a:A})`;
    `(subgroup_generated
       (FST(quotient_module (ring_module r)
              (ideal_generated r {ring_mul r a b})))
       (IMAGE (right_coset (ring_additive_group r)
                           (ideal_generated r {ring_mul r a b}))
              (ideal_generated r {b:A})),
      SND(quotient_module (ring_module r)
            (ideal_generated r {ring_mul r a b})))`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[]);;

let MODULE_LENGTH_QUOTIENT_RING_PRODUCT = prove
 (`!(r:A ring) k (q:K->A).
        FINITE k /\
        (!i. i IN k
             ==> ring_regular r (q i) /\
                 finite_length_module r
                  (quotient_module (ring_module r) (ideal_generated r {q i})))
        ==> finite_length_module r
             (quotient_module (ring_module r)
                              (ideal_generated r {ring_product r k q})) /\
            module_length r
             (quotient_module (ring_module r)
                              (ideal_generated r {ring_product r k q})) =
            nsum k (\i. module_length r
                          (quotient_module (ring_module r)
                                           (ideal_generated r {q i})))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `q:K->A` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; NOT_IN_EMPTY] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`]
      IDEAL_GENERATED_SING_EQ_CARRIER) THEN
    REWRITE_TAC[RING_1; RING_UNIT_1] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_LENGTH_TRIVIAL THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_CARRIER] THEN
    REWRITE_TAC[quotient_module; ring_module] THEN
    MP_TAC(ISPEC `ring_additive_group r:A group`
      TRIVIAL_QUOTIENT_GROUP_SELF) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_REGULAR_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES] THEN
    MP_TAC(ISPECL [`r:A ring`; `(q:K->A) i`; `ring_product r k (q:K->A)`]
      MODULE_LENGTH_QUOTIENT_RING_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`r:A ring`; `ring_regular (r:A ring)`]
        RING_PRODUCT_CLOSED) THEN
      ASM_SIMP_TAC[RING_REGULAR_1; RING_REGULAR_MUL];
      ASM_SIMP_TAC[]]]);;

let MODULE_LENGTH_QUOTIENT_RING_SUBSET = prove
 (`!(r:A ring) j k.
        ring_ideal r j /\ ring_ideal r k /\ j SUBSET k /\
        finite_length_module r (quotient_module (ring_module r) j)
        ==> finite_length_module r (quotient_module (ring_module r) k) /\
            module_length r (quotient_module (ring_module r) k) <=
            module_length r (quotient_module (ring_module r) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (quotient_module (ring_module r) j)
      (IMAGE (right_coset (ring_additive_group r) j) (k:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_module r:(A group#(A->A->A))` THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_QUOTIENT_RING_MODULE;
                 SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `j:A->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                SUBMODULE_RING_MODULE] THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                 `IMAGE (right_coset (ring_additive_group r) j) (k:A->bool)`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `k:A->bool`; `j:A->bool`]
    THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (quotient_module (ring_module r) j)
                     (IMAGE (right_coset (ring_additive_group r) j)
                            (k:A->bool))`;
    `quotient_module (ring_module r) (k:A->bool)`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[ARITH_RULE `m:num = p + q ==> q <= m`]);;

let MODULE_LENGTH_QUOTIENT_RING_SUBSET_EQ = prove
 (`!(r:A ring) j k.
        ring_ideal r j /\ ring_ideal r k /\ j SUBSET k /\
        finite_length_module r (quotient_module (ring_module r) j) /\
        module_length r (quotient_module (ring_module r) k) =
        module_length r (quotient_module (ring_module r) j)
        ==> j = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (quotient_module (ring_module r) j)
      (IMAGE (right_coset (ring_additive_group r) j) (k:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_module r:(A group#(A->A->A))` THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_QUOTIENT_RING_MODULE;
                 SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `j:A->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                SUBMODULE_RING_MODULE] THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                 `IMAGE (right_coset (ring_additive_group r) j) (k:A->bool)`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; module_on] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `k:A->bool`; `j:A->bool`]
    THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (quotient_module (ring_module r) j)
                     (IMAGE (right_coset (ring_additive_group r) j)
                            (k:A->bool))`;
    `quotient_module (ring_module r) (k:A->bool)`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(quotient_module (ring_module r) (j:A->bool)))
        (IMAGE (right_coset (ring_additive_group r) j) (k:A->bool)),
      SND(quotient_module (ring_module r) j))`]
   MODULE_LENGTH_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[PAIR; MODULE_QUOTIENT_RING_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ] THEN
  SUBGOAL_THEN `(j:A->bool) normal_subgroup_of ring_additive_group r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBGROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                  ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; ring_module] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_ID] THEN
  DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `right_coset (ring_additive_group r) j (x:A)` o
    REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group r:A group`; `j:A->bool`; `x:A`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; NORMAL_SUBGROUP_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Modules killed by a maximal ideal m behave like vector spaces over r/m:   *)
(* scalars outside m are invertible modulo m, and adding one generator to    *)
(* a span gives a covering pair of submodules.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_IDEAL_INVERSE = prove
 (`!r G (e:A->B->B) m t x c.
        module r (G,e) /\ maximal_ideal r m /\
        x IN group_carrier G /\ (!a. a IN m ==> e a x IN t) /\
        c IN ring_carrier r /\ ~(c IN m)
        ==> ?d z. d IN ring_carrier r /\ z IN t /\
                  x = group_mul G (e d (e c x)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d:A. d IN ring_carrier r /\
          ring_sub r (ring_mul r d c) (ring_1 r) IN m`
   (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)
  THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `c:A`]
      RING_UNIT_QUOTIENT_RING_MAXIMAL) THEN
    ASM_SIMP_TAC[RING_UNIT_QUOTIENT_RING_COSET; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  EXISTS_TAC `d:A` THEN
  EXISTS_TAC
   `(e:A->B->B) (ring_neg r (ring_sub r (ring_mul r d c) (ring_1 r))) x` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(e:A->B->B) (ring_add r (ring_mul r d c)
                 (ring_neg r (ring_sub r (ring_mul r d c) (ring_1 r)))) x` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `d:A`; `c:A`]
     (RING_RULE
       `!r d c:A.
          d IN ring_carrier r /\ c IN ring_carrier r
          ==> ring_add r (ring_mul r d c)
               (ring_neg r (ring_sub r (ring_mul r d c) (ring_1 r))) =
              ring_1 r`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MODULE_ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `ring_mul r d c IN ring_carrier r /\
      ring_neg r (ring_sub r (ring_mul r d c) (ring_1 r)) IN
      ring_carrier (r:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_SUB; RING_1]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_SUB; RING_1]]);;

let MODULE_MAXIMAL_IDEAL_COVER = prove
 (`!r G (e:A->B->B) m t u a.
        module r (G,e) /\ maximal_ideal r m /\
        submodule r (G,e) u /\ t SUBSET u /\
        a IN group_carrier G /\ (!c. c IN m ==> e c a IN t)
        ==> !b. submodule r (G,e) b /\ u SUBSET b /\
                b SUBSET module_span r (G,e) (a INSERT u)
                ==> b = u \/ b = module_span r (G,e) (a INSERT u)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `b:B->bool = u` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?y:B. y IN b /\ ~(y IN u)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(b:B->bool = u)`; `(u:B->bool) SUBSET b`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN module_span r (G,e:A->B->B) (a INSERT u)` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`; `a:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(w:B) IN group_carrier G /\ (w:B) IN b /\ u subgroup_of G /\
    b subgroup_of G /\ (e:A->B->B) c a IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBMODULE_IMP_SUBGROUP; SUBSET;
                  MODULE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((y:B) IN u)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) c a IN b` ASSUME_TAC THENL
   [SUBGOAL_THEN `(e:A->B->B) c a = group_mul G y (group_inv G w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                   `t:B->bool`; `a:B`; `c:A`]
                  MODULE_MAXIMAL_IDEAL_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [th]) o
      check (fun th -> lhs(concl th) = `a:B`)) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[submodule]; ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The vector-space lemma. If m s SUBSET t for a maximal ideal m, then [t,s] *)
(* has bounded chains once s is spanned by t and finitely many elements, and *)
(* the descending chain condition on [t,s] gives such a finite set. So a     *)
(* module killed by m is Noetherian iff it is Artinian iff it has finite     *)
(* length.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_IDEAL_SPAN_CHAIN = prove
 (`!r G (e:A->B->B) m t s f.
        module r (G,e) /\ maximal_ideal r m /\
        submodule r (G,e) t /\ submodule r (G,e) s /\ t SUBSET s /\
        (!a x. a IN m /\ x IN s ==> e a x IN t) /\
        FINITE f /\ f SUBSET s
        ==> !c n. submodule_chain r (G,e) c n /\
                  (!i. i <= n ==> t SUBSET c i /\
                                  c i SUBSET module_span r (G,e) (t UNION f))
                  ==> n <= CARD f`,
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`; `t:B->bool`;
    `s:B->bool`; `f:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET group_carrier G /\ s SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(f:B->bool) SUBSET s` THEN UNDISCH_TAC `FINITE(f:B->bool)` THEN
  SPEC_TAC(`f:B->bool`,`f:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `n = 0 ==> n <= CARD({}:B->bool)`) THEN
    MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_REFL THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`;
      `c:num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`]
      MODULE_SPAN_EQ_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!i. i <= n ==> t SUBSET (c:num->B->bool) i /\
                     c i SUBSET module_span r (G:B group,e:A->B->B)
                                            (t UNION {})` THEN
    ASM_REWRITE_TAC[UNION_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `f:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[CARD_CLAUSES; ARITH_RULE `SUC n = n + 1`] THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (module_span r (G,e) (t UNION f)) /\
    t SUBSET module_span r (G,e) (t UNION f) /\
    module_span r (G,e) (t UNION f) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t UNION f:B->bool` THEN
      REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[UNION_SUBSET] THEN ASM SET_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) (t UNION (a INSERT f)) =
    module_span r (G:B group,e:A->B->B)
     (a INSERT module_span r (G,e) (t UNION f))`
  SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC MODULE_SPAN_UNION_INSERT; ALL_TAC] THEN
  ABBREV_TAC `u = module_span r (G:B group,e:A->B->B) (t UNION f)` THEN
  SUBGOAL_THEN `u SUBSET module_span r (G:B group,e:A->B->B) (a INSERT u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `a INSERT (u:B->bool)` THEN
    REWRITE_TAC[SET_RULE `u SUBSET (a:B) INSERT u`] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c n. submodule_chain r (G:B group,e:A->B->B) c n /\
          (!i. i <= n ==> u SUBSET c i /\
                          c i SUBSET module_span r (G,e) (a INSERT u))
          ==> n <= 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `(G:B group,e:A->B->B)`; `u:B->bool`;
      `module_span r (G:B group,e:A->B->B) (a INSERT u)`;
      `c:num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_MAXIMAL_IDEAL_COVER THEN
    MAP_EVERY EXISTS_TAC [`m:A->bool`; `t:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_ADD THEN
  EXISTS_TAC `u:B->bool` THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_MAXIMAL_IDEAL_DCC_SPAN = prove
 (`!r G (e:A->B->B) m t s.
        module r (G,e) /\ maximal_ideal r m /\
        submodule r (G,e) t /\ submodule r (G,e) s /\ t SUBSET s /\
        (!a x. a IN m /\ x IN s ==> e a x IN t) /\
        ~(?d. (!n. submodule r (G,e) (d n) /\ t SUBSET d n /\ d n SUBSET s) /\
              (!n. d(SUC n) PSUBSET d n))
        ==> ?f. FINITE f /\ f SUBSET s /\
                module_span r (G,e) (t UNION f) = s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET group_carrier G /\ s SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f SUBSET s
        ==> module_span r (G:B group,e:A->B->B) (t UNION f) SUBSET s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!f. FINITE f /\ f SUBSET s
        ==> ?x:B. x IN s /\ ~(x IN module_span r (G,e:A->B->B) (t UNION f))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `~(module_span r (G:B group,e:A->B->B) (t UNION f) = s) /\
      module_span r (G,e) (t UNION f) SUBSET s`
    MP_TAC THENL [ASM_MESON_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `ch:(B->bool)->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`{}:B->bool`; `\X:B->bool. \n:num. (ch:(B->bool)->B) X INSERT X`]
    num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n:num. FINITE((X:num->B->bool) n) /\ X n SUBSET s`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; FINITE_INSERT;
                    INSERT_SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. (ch:(B->bool)->B) ((X:num->B->bool) n) IN s /\
            ~(ch(X n) IN module_span r (G:B group,e:A->B->B) (t UNION X n))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n i:num. i < n ==> (ch:(B->bool)->B) (X i) IN (X:num->B->bool) n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[LT; IN_INSERT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N n:num.
      ~((ch:(B->bool)->B) ((X:num->B->bool) n) IN
        module_span r (G:B group,e:A->B->B)
         (t UNION IMAGE (\j. ch(X j)) {j | n < j /\ j < N}))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LT; EMPTY_GSPEC; IMAGE_CLAUSES; UNION_EMPTY] THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`]
        MODULE_SPAN_EQ_SELF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check
       (fun th -> can (find_term ((=) `module_span r (G:B group,e:A->B->B)
                   (t UNION (X:num->B->bool) n)`)) (concl th))) THEN
      MATCH_MP_TAC(SET_RULE
       `t SUBSET u ==> (a:B) IN s /\ ~(a IN u) ==> ~(a IN t)`) THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `t UNION (X:num->B->bool) n` THEN
      REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      REWRITE_TAC[UNION_SUBSET] THEN ASM_SMT_TAC[SUBSET_TRANS];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n:num < N` THENL
     [ALL_TAC;
      SUBGOAL_THEN `{j | n < j /\ j < SUC N} = {j:num | n < j /\ j < N}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]]] THEN
    SUBGOAL_THEN
     `{j | n < j /\ j < SUC N} = N INSERT {j:num | n < j /\ j < N}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_ARITH_TAC;
      REWRITE_TAC[IMAGE_CLAUSES]] THEN
    ABBREV_TAC
     `S' = IMAGE (\j. (ch:(B->bool)->B) ((X:num->B->bool) j))
        {j | n < j /\ j < N}` THEN
    ABBREV_TAC `u = module_span r (G:B group,e:A->B->B) (t UNION S')` THEN
    SUBGOAL_THEN `(S':B->bool) SUBSET (X:num->B->bool) N /\ S' SUBSET s`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S'" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule r (G:B group,e:A->B->B) u /\ t SUBSET u /\ u SUBSET s`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      SIMP_TAC[SUBMODULE_MODULE_SPAN;
               ASSUME `module r (G:B group,e:A->B->B)`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t UNION S':B->bool` THEN
        REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
        MAP_EVERY UNDISCH_TAC
         [`(S':B->bool) SUBSET s`; `(t:B->bool) SUBSET group_carrier G`;
          `(s:B->bool) SUBSET group_carrier G`] THEN
        SET_TAC[];
        MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`(S':B->bool) SUBSET s`; `(t:B->bool) SUBSET s`] THEN
        SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:B. a IN s
            ==> module_span r (G,e) (t UNION (a INSERT S')) =
                module_span r (G:B group,e:A->B->B) (a INSERT u)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "u" THEN
      MATCH_ACCEPT_TAC MODULE_SPAN_UNION_INSERT;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ch:(B->bool)->B) ((X:num->B->bool)(n:num)) IN s /\ ch (X(N:num)) IN s /\
      ch (X n) IN X N`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((ch:(B->bool)->B) ((X:num->B->bool)(n:num)) IN u)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `n:num` o check
       (fun th -> can (find_term ((=) `N:num`)) (concl th) &&
                  is_forall(concl th))) THEN
      EXPAND_TAC "u" THEN EXPAND_TAC "S'" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                   `t:B->bool`; `u:B->bool`;
                   `(ch:(B->bool)->B) ((X:num->B->bool)(N:num))`]
      MODULE_MAXIMAL_IDEAL_COVER) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `module_span r (G:B group,e:A->B->B)
       ((ch:(B->bool)->B) ((X:num->B->bool)(n:num)) INSERT u)`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `(ch:(B->bool)->B) ((X:num->B->bool)(n:num)) INSERT u` THEN
        REWRITE_TAC[SET_RULE `u SUBSET (a:B) INSERT u`] THEN
        MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[];
        MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
        MATCH_MP_TAC(SET_RULE
         `(a:B) IN v /\ u SUBSET v ==> g INTER (a INSERT u) SUBSET v`) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `(ch:(B->bool)->B) ((X:num->B->bool)(N:num)) INSERT u` THEN
        REWRITE_TAC[SET_RULE `u SUBSET (a:B) INSERT u`] THEN
        MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC THENL
     [UNDISCH_TAC `~((ch:(B->bool)->B) ((X:num->B->bool)(n:num)) IN u)` THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (find_term ((=)
          `(ch:(B->bool)->B) ((X:num->B->bool)(n:num)) INSERT u`))
            (concl th))) THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!n:num. (ch:(B->bool)->B) ((X:num->B->bool) n) IN s /\
              ~(ch(X n) IN module_span r (G:B group,e:A->B->B)
                             (t UNION X n))` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o SPEC `N:num`) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!v. (a:B) IN v /\ v SUBSET w ==> a IN w`) THEN
    EXISTS_TAC
     `module_span r (G:B group,e:A->B->B)
       ((ch:(B->bool)->B) ((X:num->B->bool)(n:num)) INSERT u)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        can (find_term ((=)
          `(ch:(B->bool)->B) ((X:num->B->bool)(n:num)) INSERT u`))
            (concl th))) THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `(ch:(B->bool)->B) ((X:num->B->bool)(n:num)) IN s`))]) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(?d. (!n. submodule r (G:B group,e:A->B->B) (d n) /\
               t SUBSET d n /\ d n SUBSET s) /\
          (!n:num. d(SUC n) PSUBSET d n))` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  EXISTS_TAC
   `\n:num. module_span r (G:B group,e:A->B->B)
             (t UNION IMAGE (\j. (ch:(B->bool)->B) ((X:num->B->bool) j))
                {j | n <= j})` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n:num. IMAGE (\j. (ch:(B->bool)->B) ((X:num->B->bool) j))
      {j | n <= j} SUBSET s`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `t UNION IMAGE (\j. (ch:(B->bool)->B) ((X:num->B->bool) j))
       {j | n <= j}` THEN
    REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_MESON_TAC[UNION_SUBSET; SUBSET_TRANS];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[PSUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> u UNION IMAGE f s SUBSET
                                           u UNION IMAGE (f:num->B) t`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    AP_TERM
     `\v:B->bool. (ch:(B->bool)->B) ((X:num->B->bool)(n:num)) IN v`) THEN
  MATCH_MP_TAC(TAUT `~p /\ q ==> (p <=> q) ==> F`) THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_SPAN_INC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[UNION_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `n:num` THEN REWRITE_TAC[LE_REFL]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MODULE_SPAN_FINITARY)
    (ASSUME `module r (G:B group,e:A->B->B)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPECL
   [`\j. (ch:(B->bool)->B) ((X:num->B->bool) j)`; `{j:num | SUC n <= j}`;
    `V DIFF (t:B->bool)`] FINITE_SUBSET_IMAGE))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE] o
    check (fun th -> concl th = `FINITE(J:num->bool)`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  UNDISCH_TAC
   `!N n:num.
      ~((ch:(B->bool)->B) ((X:num->B->bool) n) IN
        module_span r (G:B group,e:A->B->B)
         (t UNION IMAGE (\j. ch(X j)) {j | n < j /\ j < N}))` THEN
  DISCH_THEN(MP_TAC o SPECL [`a + 1`; `n:num`]) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  MATCH_MP_TAC(SET_RULE `!v. (x:B) IN v /\ v SUBSET w ==> x IN w`) THEN
  EXISTS_TAC `module_span r (G:B group,e:A->B->B) V` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(y:B) IN t` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(y:B) IN IMAGE (\j. (ch:(B->bool)->B) ((X:num->B->bool) j)) J`
  MP_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SUC n <= j /\ j <= a` MP_TAC THENL
   [ASM SET_TAC[]; ARITH_TAC]);;

let MODULE_MAXIMAL_IDEAL_FINITE_LENGTH = prove
 (`!r (M:B group#(A->B->B)) m.
        module r M /\ maximal_ideal r m /\
        (!a x. a IN m /\ x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M))
        ==> (noetherian_module r M <=> finite_length_module r M) /\
            (artinian_module r M <=> finite_length_module r M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. FINITE f /\ f SUBSET group_carrier G /\
        module_span r (G:B group,e:A->B->B) ({group_id G} UNION f) =
        group_carrier G
        ==> finite_length_module r (G,e)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[finite_length_module] THEN
    EXISTS_TAC `CARD(f:B->bool)` THEN
    MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `n:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                   `{group_id G:B}`; `group_carrier G:B->bool`; `f:B->bool`]
      MODULE_MAXIMAL_IDEAL_SPAN_CHAIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_TRIVIAL; SUBMODULE_CARRIER; IN_SING;
                   SING_SUBSET; GROUP_ID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:num->B->bool`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `submodule_chain r (G:B group,e:A->B->B) c n` THEN
    REWRITE_TAC[submodule_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; SUBMODULE_IMP_SUBSET;
              SING_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> r) /\ (q ==> r) /\ (r ==> p /\ q) ==> (p <=> r) /\ (q <=> r)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[noetherian_module] THEN
    DISCH_THEN(MP_TAC o SPEC `group_carrier G:B->bool`) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:B->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
    REWRITE_TAC[ARTINIAN_MODULE_EQ_DCC] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                   `{group_id G:B}`; `group_carrier G:B->bool`]
      MODULE_MAXIMAL_IDEAL_DCC_SPAN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_TRIVIAL; SUBMODULE_CARRIER; IN_SING;
                   SING_SUBSET; GROUP_ID] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num->B->bool` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `~(?s. (!n. submodule r (G:B group,e:A->B->B) (s n)) /\
              (!n. s(n + 1) PSUBSET s n))` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `d:num->B->bool` THEN
      ASM_REWRITE_TAC[GSYM ADD1];
      DISCH_THEN(X_CHOOSE_THEN `f:B->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:B->bool` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Artinian rings: the descending chain condition on ideals, equivalently on *)
(* the ring as a module over itself. Fields and finite rings are Artinian,   *)
(* and so are the epimorphic images, quotients, binary products and          *)
(* localizations of Artinian rings. A decreasing sequence of ideals that     *)
(* contain the kernel of an epimorphism onto an Artinian ring has two equal  *)
(* consecutive terms; so the ideals above j satisfy the descending chain     *)
(* condition when r/j is Artinian. The powers of an element x eventually     *)
(* satisfy x^n = x^(n+1) a for some a (ARTINIAN_RING_POW_STABLE), so a       *)
(* regular element of an Artinian ring is a unit                             *)
(* (ARTINIAN_RING_REGULAR_IMP_UNIT), an Artinian integral domain is a field, *)
(* and an Artinian ring with a monomorphism into a local ring is local       *)
(* (LOCAL_RING_MONOMORPHIC_PREIMAGE_ARTINIAN).                               *)
(* ------------------------------------------------------------------------- *)

let artinian_ring = new_definition
 `artinian_ring (r:A ring) <=>
        WF(\s t. ring_ideal r s /\ ring_ideal r t /\ s PSUBSET t)`;;

let ARTINIAN_RING_MODULE = prove
 (`!r:A ring. artinian_module r (ring_module r) <=> artinian_ring r`,
  REWRITE_TAC[artinian_module; artinian_ring; SUBMODULE_RING_MODULE]);;

let ARTINIAN_RING_EQ_DCC = prove
 (`!r:A ring.
        artinian_ring r <=>
        ~(?s. (!n. ring_ideal r (s n)) /\ (!n. s(n + 1) PSUBSET s n))`,
  REWRITE_TAC[artinian_ring; WF_DCHAIN; ADD1] THEN MESON_TAC[]);;

let FIELD_IMP_ARTINIAN_RING = prove
 (`!r:A ring. field r ==> artinian_ring r`,
  GEN_TAC THEN REWRITE_TAC[FIELD_EQ_TRIVIAL_IDEALS; ARTINIAN_RING_EQ_DCC] THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n:num. (s:num->A->bool) n = {ring_0 r} \/ s n = ring_carrier (r:A ring)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN
                       MP_TAC(SPEC `2` th)) THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SET_TAC[]);;

let FINITE_IMP_ARTINIAN_RING = prove
 (`!r:A ring. FINITE(ring_carrier r) ==> artinian_ring r`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ARTINIAN_RING_MODULE] THEN
  MATCH_MP_TAC FINITE_IMP_ARTINIAN_MODULE THEN
  ASM_REWRITE_TAC[FST_RING_MODULE; RING_ADDITIVE_GROUP]);;

let ARTINIAN_RING_EQ_MINIMAL = prove
 (`!r:A ring.
        artinian_ring r <=>
        !u. ~(u = {}) /\ (!s. s IN u ==> ring_ideal r s)
            ==> ?k. k IN u /\ !s. s IN u ==> ~(s PSUBSET k)`,
  REWRITE_TAC[GSYM ARTINIAN_RING_MODULE; ARTINIAN_MODULE_EQ_MINIMAL;
              SUBMODULE_RING_MODULE]);;

let ARTINIAN_RING_EPIMORPHIC_IMAGE = prove
 (`!r r' (f:A->B).
        ring_epimorphism(r,r') f /\ artinian_ring r ==> artinian_ring r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARTINIAN_RING_EQ_DCC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n:num. {x | x IN ring_carrier r /\ (f:A->B) x IN s n}` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `r':B ring` THEN
    ASM_MESON_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `(s:num->B->bool) n SUBSET ring_carrier r'` MP_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `!n:num. (s:num->B->bool)(n + 1) PSUBSET s n` THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    UNDISCH_TAC `ring_epimorphism(r,r') (f:A->B)` THEN
    REWRITE_TAC[ring_epimorphism] THEN SET_TAC[]]);;

let ARTINIAN_QUOTIENT_RING = prove
 (`!r j:A->bool.
        artinian_ring r /\ ring_ideal r j
        ==> artinian_ring(quotient_ring r j)`,
  MESON_TAC[ARTINIAN_RING_EPIMORPHIC_IMAGE; RING_EPIMORPHISM_RING_COSET]);;

let ISOMORPHIC_RING_ARTINIANNESS = prove
 (`!(r:A ring) (r':B ring).
         r isomorphic_ring r' ==> (artinian_ring r <=> artinian_ring r')`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ARTINIAN_RING_EPIMORPHIC_IMAGE) THEN
  ASM_MESON_TAC[ISOMORPHIC_RING_SYM; isomorphic_ring;
                RING_ISOMORPHISM_IMP_EPIMORPHISM]);;

let ARTINIAN_PROD_RING = prove
 (`!(r1:A ring) (r2:B ring).
        artinian_ring(prod_ring r1 r2) <=>
        artinian_ring r1 /\ artinian_ring r2`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> CONJ_TAC THEN MP_TAC th) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ARTINIAN_RING_EPIMORPHIC_IMAGE) THEN
    MESON_TAC[RING_EPIMORPHISM_FST; RING_EPIMORPHISM_SND];
    REWRITE_TAC[ARTINIAN_RING_EQ_MINIMAL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2"))] THEN
  X_GEN_TAC `u:(A#B->bool)->bool` THEN STRIP_TAC THEN
  USE_THEN "a1" (MP_TAC o SPEC
   `{j1:A->bool | ?j2:B->bool. ring_ideal r1 j1 /\ ring_ideal r2 j2 /\
                               (j1 CROSS j2) IN u}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; SIMP_TAC[IN_ELIM_THM]] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:A#B->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A#B->bool`) THEN
    ASM_REWRITE_TAC[RING_IDEAL_PROD_RING; GSYM MEMBER_NOT_EMPTY] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k1:A->bool`; `j2:B->bool`] THEN STRIP_TAC] THEN
  USE_THEN "a2" (MP_TAC o SPEC
   `{j2:B->bool | ring_ideal r2 j2 /\ ((k1:A->bool) CROSS j2) IN u}`) THEN
  ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `k2:B->bool` THEN STRIP_TAC] THEN
  EXISTS_TAC `(k1:A->bool) CROSS (k2:B->bool)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A#B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal (prod_ring r1 r2) (t:A#B->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_IDEAL_PROD_RING; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i1:A->bool`; `i2:B->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[PSUBSET; SUBSET_CROSS] THEN STRIP_TAC THENL
   [UNDISCH_TAC `ring_ideal r1 (i1:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[IN_RING_IDEAL_0; NOT_IN_EMPTY];
    UNDISCH_TAC `ring_ideal r2 (i2:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[IN_RING_IDEAL_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `i1:A->bool = k1` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`i1:A->bool`; `i2:B->bool`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[PSUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `i2:B->bool = k2` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i2:B->bool` o
      check (fun th -> length(fst(strip_forall(concl th))) = 1 &&
                       can (find_term ((=) `k2:B->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[PSUBSET];
    ASM_MESON_TAC[]]);;

let ARTINIAN_RING_LOCALIZATION = prove
 (`!r (s:A->bool).
        ring_multsys r s /\ artinian_ring r
        ==> artinian_ring (ring_localization r s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `ring_module (r:A ring)`]
    ARTINIAN_MODULE_LOCALIZATION) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; ARTINIAN_RING_MODULE;
               MODULE_LOCALIZATION_RING_MODULE]);;

let ARTINIAN_RING_EPIMORPHIC_PREIMAGE_DCC = prove
 (`!r r' (f:A->B) s.
        ring_epimorphism(r,r') f /\ artinian_ring r' /\
        (!n. ring_ideal r (s n) /\ ring_kernel(r,r') f SUBSET s n /\
             s(n + 1) SUBSET s n)
        ==> ?n. s n = s(n + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n:num. ring_ideal r' (IMAGE (f:A->B) (s n)) /\
            {x | x IN ring_carrier r /\ f x IN IMAGE f (s n)} =
            (s:num->A->bool) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `(s:num->A->bool) n`]
      RING_EPIMORPHISM_IDEAL_CORRESPONDENCE_ALT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_DCC]) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `\n:num. IMAGE (f:A->B) (s n)`) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[PSUBSET] THEN ASM_SIMP_TAC[IMAGE_SUBSET] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\k. {x | x IN ring_carrier r /\ (f:A->B) x IN k}`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let ARTINIAN_QUOTIENT_RING_DCC = prove
 (`!r (j:A->bool).
        ring_ideal r j /\ artinian_ring (quotient_ring r j)
        ==> WF(\s t. ring_ideal r s /\ j SUBSET s /\ ring_ideal r t /\
                     j SUBSET t /\ s PSUBSET t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WF_DCHAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`; `c:num->A->bool`]
    ARTINIAN_RING_EPIMORPHIC_PREIMAGE_DCC) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET;
               GSYM ADD1] THEN
  ASM SET_TAC[]);;

let ARTINIAN_RING_POW_STABLE = prove
 (`!r x:A.
        artinian_ring r /\ x IN ring_carrier r
        ==> ?n a. a IN ring_carrier r /\
                  ring_pow r x n = ring_mul r (ring_pow r x (n + 1)) a`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_DCC]) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `\n. ideal_generated r {ring_pow r (x:A) n}`) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_pow r (x:A) (n + 1)} SUBSET
    ideal_generated r {ring_pow r x n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM;
                 ring_divides] THEN
    EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[GSYM ADD1; ring_pow] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[PSUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow r (x:A) n IN ideal_generated r {ring_pow r x (n + 1)}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[RING_POW; IN_SING];
    SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM; ring_divides;
             ASSUME `(x:A) IN ring_carrier r`]]);;

let ARTINIAN_RING_REGULAR_IMP_UNIT = prove
 (`!r x:A. artinian_ring r /\ ring_regular r x ==> ring_unit r x`,
  REWRITE_TAC[ring_regular; ring_zerodivisor] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b /\ c) <=> a /\ c ==> b`] THEN
  DISCH_THEN(ASSUME_TAC o GEN `y:A` o SPEC `y:A`) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`] ARTINIAN_RING_POW_STABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!m y. y IN ring_carrier r /\ ring_mul r (ring_pow r x m) y = ring_0 r
          ==> y = ring_0 (r:A ring)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
   [SIMP_TAC[ring_pow; RING_MUL_LID] THEN MESON_TAC[RING_MUL_LID];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `m:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      not(can (find_term ((=) `m:num`)) (concl th)) &&
      can (find_term ((=) `y:A`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    UNDISCH_TAC `ring_mul r (ring_pow r x (SUC m)) y = ring_0 (r:A ring)` THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_ASSOC; RING_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ring_pow r x n:A`)) THEN
  REWRITE_TAC[GSYM ADD1; ring_pow] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
  SUBGOAL_THEN `ring_pow r x n IN ring_carrier (r:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r x n:A`,`q:A`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r (ring_1 r) (ring_mul r x a):A` o
    check (fun th -> is_forall(concl th))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th))) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `q = ring_mul r (ring_mul r x q) a
      ==> ring_mul r q (ring_sub r (ring_1 r) (ring_mul r x a)) =
          ring_0 r:A`)) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL]]);;

let ARTINIAN_INTEGRAL_DOMAIN_IMP_FIELD = prove
 (`!r:A ring. artinian_ring r /\ integral_domain r ==> field r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[integral_domain]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ARTINIAN_RING_REGULAR_IMP_UNIT THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]);;

let LOCAL_RING_MONOMORPHIC_PREIMAGE_ARTINIAN = prove
 (`!r r' (f:A->B).
        ring_monomorphism(r,r') f /\ artinian_ring r /\ local_ring r'
        ==> local_ring r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier r /\ ~ring_unit r x} =
    {x | x IN ring_carrier r /\
         (f:A->B) x IN {y | y IN ring_carrier r' /\ ~ring_unit r' y}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->B) x IN ring_carrier r'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THENL
     [DISCH_TAC THEN MATCH_MP_TAC ARTINIAN_RING_REGULAR_IMP_UNIT THEN
      ASM_REWRITE_TAC[ring_regular; ring_zerodivisor] THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b /\ c) <=> a /\ c ==> b`] THEN
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `f:A->B`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_0] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IMP_REGULAR o
        check (fun th -> concl th = `ring_unit r' ((f:A->B) x)`)) THEN
      ASM_REWRITE_TAC[ring_regular; ring_zerodivisor; NOT_EXISTS_THM;
                      TAUT `~(a /\ ~b /\ c) <=> a /\ c ==> b`] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->B) (ring_0 r) = ring_0 r'` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:A->B) (ring_mul r x y) = ring_mul r' (f x) (f y)`
       (SUBST1_TAC o SYM) THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]];
    MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `r':B ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS]]);;

(* ------------------------------------------------------------------------- *)
(* In an Artinian ring every prime ideal is maximal, so the Jacobson radical *)
(* is the nilradical; there are only finitely many maximal ideals, and the   *)
(* nilradical is nilpotent. If every maximal ideal m lies in m^2, the        *)
(* nilradical is 0 (ARTINIAN_RING_REDUCED_IDEMPOTENT_MAXIMAL). If r/j is     *)
(* Artinian, a power of the radical of j lies in j                           *)
(* (ARTINIAN_QUOTIENT_RING_RADICAL_POW_SUBSET). In a local ring, an ideal j  *)
(* with finite quotient contains a power of any proper ideal i               *)
(* (IDEAL_POW_SUBSET_FINITE_QUOTIENT): the powers of an x in i repeat modulo *)
(* j, and 1 - x^d is a unit, so x lies in the radical of j.                  *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_RING_PRIME_IMP_MAXIMAL = prove
 (`!r p:A->bool. artinian_ring r /\ prime_ideal r p ==> maximal_ideal r p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r /\ ~(x IN p)
          ==> ?c. c IN ring_carrier r /\
                  ring_sub r (ring_1 r) (ring_mul r c x) IN p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC
      `{ideal_generated r {ring_pow r (x:A) n} | n IN (:num)}` o
      GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_MINIMAL]) THEN
    REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC; IN_UNIV;
                RING_IDEAL_IDEAL_GENERATED] THEN
    ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (MP_TAC o SPEC `SUC m`)) THEN
    SUBGOAL_THEN
     `ideal_generated r {ring_pow r x (SUC m)} SUBSET
      ideal_generated r {ring_pow r (x:A) m}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET] THEN
      MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
      ASM_SIMP_TAC[ring_divides; RING_POW] THEN EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[ring_pow; RING_POW] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[PSUBSET] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_pow r (x:A) m IN s`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; RING_DIVIDES_REFL] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
      CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_pow r (x:A) m`; `c:A`]
     (RING_RULE
      `!r x y c:A.
          x IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r
          ==> y = ring_mul r (ring_mul r x y) c
              ==> ring_mul r y (ring_sub r (ring_1 r) (ring_mul r c x)) =
                  ring_0 r`)) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    DISCH_THEN(fun th -> DISCH_THEN(ASSUME_TAC o MATCH_MP th)) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime_ideal]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_pow r (x:A) m`; `ring_sub r (ring_1 r) (ring_mul r c (x:A))`]) THEN
    ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL; RING_POW; RING_SUB; RING_1;
                 RING_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[maximal_ideal; PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROPER_IDEAL]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `?x:A. x IN j /\ ~(x IN p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:A->bool) PSUBSET j` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_1 r:A =
    ring_add r (ring_sub r (ring_1 r) (ring_mul r c x)) (ring_mul r c x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`; `ring_mul r c (x:A)`]
     (RING_RULE
       `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> a = ring_add r (ring_sub r a b) b`)) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(p:A->bool) PSUBSET j` THEN
      UNDISCH_TAC `ring_sub r (ring_1 r) (ring_mul r c x) IN (p:A->bool)` THEN
      SET_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]]]);;

let ARTINIAN_RING_PRIME_EQ_MAXIMAL = prove
 (`!r p:A->bool.
        artinian_ring r ==> (prime_ideal r p <=> maximal_ideal r p)`,
  MESON_TAC[ARTINIAN_RING_PRIME_IMP_MAXIMAL; MAXIMAL_IMP_PRIME_IDEAL]);;

let ARTINIAN_RING_JACOBSON_RADICAL = prove
 (`!r:A ring. artinian_ring r ==> jacobson_radical r = radical r {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_NILRADICAL; jacobson_radical; IN_ELIM_THM] THEN
  ASM_MESON_TAC[ARTINIAN_RING_PRIME_EQ_MAXIMAL]);;

let ARTINIAN_RING_FINITE_MAXIMAL = prove
 (`!r:A ring. artinian_ring r ==> FINITE {m | maximal_ideal r m}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{INTERS(ring_carrier r INSERT s) | s |
     FINITE s /\ !m:A->bool. m IN s ==> maximal_ideal r m}` o
   GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_MINIMAL]) THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `INTERS {ring_carrier r:A->bool}` THEN
      EXISTS_TAC `{}:(A->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_IDEAL_INTERS THEN
      ASM_SIMP_TAC[FORALL_IN_INSERT; NOT_INSERT_EMPTY; RING_IDEAL_CARRIER;
                   MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(A->bool)->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `(m:A->bool) INSERT s`) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FORALL_IN_INSERT] THEN
  REWRITE_TAC[INTERS_INSERT; PSUBSET] THEN
  REWRITE_TAC[SET_RULE `(a:A->bool) INTER m INTER b SUBSET a INTER b`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier r INTER INTERS s SUBSET (m:A->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_carrier r INTER m INTER INTERS s =
      ring_carrier r INTER INTERS (s:(A->bool)->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                 `ring_carrier r INSERT (s:(A->bool)->bool)`]
    INTERS_SUBSET_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; FINITE_INSERT; FORALL_IN_INSERT;
               RING_IDEAL_CARRIER; MAXIMAL_IMP_RING_IDEAL; INTERS_INSERT] THEN
  REWRITE_TAC[EXISTS_IN_INSERT] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_PSUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_carrier r SUBSET (m:A->bool)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A->bool) = m` (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `!m:A->bool. m IN s ==> maximal_ideal r m` THEN
  DISCH_THEN(MP_TAC o SPEC `a:A->bool`) THEN
  ASM_REWRITE_TAC[maximal_ideal] THEN
  DISCH_THEN(MP_TAC o SPEC `m:A->bool` o REWRITE_RULE[NOT_EXISTS_THM] o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET]);;

let ARTINIAN_RING_NILRADICAL_NILPOTENT = prove
 (`!r:A ring.
        artinian_ring r
        ==> ?k. ideal_pow r (radical r {ring_0 r}) k = {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = radical (r:A ring) {ring_0 r}` THEN
  SUBGOAL_THEN `ring_ideal r (N:A->bool) /\ N SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[RING_IDEAL_NILRADICAL; NILRADICAL_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `{ideal_pow r (N:A->bool) n | n IN (:num)}` o
    GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_MINIMAL]) THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC; IN_UNIV;
              RING_IDEAL_IDEAL_POW] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
  SUBGOAL_THEN
   `!n:num. ideal_pow r (N:A->bool) (k + n) = ideal_pow r N k`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `N:A->bool`; `k:num`; `k + n:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[LE_ADD] THEN
    FIRST_ASSUM(MP_TAC o SPEC `k + n:num`) THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_pow r (N:A->bool) k` THEN
  SUBGOAL_THEN
   `ring_ideal r (J:A->bool) /\ J SUBSET ring_carrier r /\ J SUBSET N /\
    ideal_prod r J J = J`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal r (J:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `1` th)]) THEN
      MP_TAC(ISPECL [`r:A ring`; `N:A->bool`; `1`; `k + 1`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; ARITH_RULE `1 <= k + 1`];
      MP_TAC(ISPECL [`r:A ring`; `N:A->bool`; `k:num`; `k:num`]
        IDEAL_POW_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{a | ring_ideal r a /\ ~(ideal_prod r a J = {ring_0 r:A})}` o
    GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_MINIMAL]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `J:A->bool` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->bool` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM])
   (LABEL_TAC "min" o REWRITE_RULE[IN_ELIM_THM]))) THEN
  SUBGOAL_THEN
   `?x y:A. x IN a /\ y IN J /\ ~(ring_mul r x y = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    UNDISCH_TAC `~(ideal_prod r a J = {ring_0 r:A})` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_PROD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `a:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:A) IN a` THEN SET_TAC[];
      UNDISCH_TAC `(y:A) IN J` THEN
      UNDISCH_TAC `(J:A->bool) SUBSET ring_carrier r` THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `b = ideal_generated r {x:A}` THEN
  SUBGOAL_THEN
   `ring_ideal r (b:A->bool) /\ b SUBSET ring_carrier r /\ (x:A) IN b /\
    b SUBSET a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_SUBSET;
                IN_IDEAL_GENERATED_SELF; ASSUME `(x:A) IN ring_carrier r`] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_prod r b J = {ring_0 r:A})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `b:A->bool`; `J:A->bool`; `x:A`; `y:A`]
      RING_MUL_IN_IDEAL_PROD) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A->bool) = a` ASSUME_TAC THENL
   [USE_THEN "min" (MP_TAC o SPEC `b:A->bool`) THEN
    REWRITE_TAC[ASSUME `ring_ideal r (b:A->bool)`; PSUBSET;
                ASSUME `~(ideal_prod r b J = {ring_0 r:A})`;
                ASSUME `(b:A->bool) SUBSET a`];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)] THEN
  SUBGOAL_THEN `ideal_prod r b J = (b:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ideal_prod r (ideal_prod r b J) J = ideal_prod r b (J:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `b:A->bool`; `J:A->bool`; `J:A->bool`]
        IDEAL_PROD_ASSOC) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ideal_prod r b J SUBSET (b:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_PROD_SUBSET_LEFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "min" (MP_TAC o SPEC `ideal_prod r b (J:A->bool)`) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PROD; PSUBSET;
     ASSUME `ideal_prod r (ideal_prod r b J) J = ideal_prod r b (J:A->bool)`;
     ASSUME `~(ideal_prod r b J = {ring_0 r:A})`;
     ASSUME `ideal_prod r b J SUBSET (b:A->bool)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z:A. z IN J /\ ring_mul r x z = x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:A) IN ideal_prod r b J` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> lhand(concl th) = `ideal_generated r {x:A}`)) THEN
    SIMP_TAC[IDEAL_PROD_SCALE; IN_IMAGE; ASSUME `(x:A) IN ring_carrier r`;
             ASSUME `ring_ideal r (J:A->bool)`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_nilpotent r (z:A)` MP_TAC THENL
   [UNDISCH_TAC `(z:A) IN J` THEN UNDISCH_TAC `(J:A->bool) SUBSET N` THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[RADICAL_0] THEN SET_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ring_nilpotent])] THEN
  SUBGOAL_THEN `!m:num. ring_mul r x (ring_pow r z m) = (x:A)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_MUL_RID] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_0 r:A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `n:num` th)]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    UNDISCH_TAC `~(ring_mul r x y = ring_0 r:A)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

let ARTINIAN_QUOTIENT_RING_RADICAL_POW_SUBSET = prove
 (`!(r:A ring) j.
        ring_ideal r j /\ artinian_ring(quotient_ring r j)
        ==> ?n. ideal_pow r (radical r j) n SUBSET j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `radical (quotient_ring r j) {ring_0 (quotient_ring r j)} =
    IMAGE (ring_coset r (j:A->bool)) (radical r j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RADICAL_0] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `c:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_nilpotent]) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_NILPOTENT_QUOTIENT_RING];
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_RADICAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ASM_MESON_TAC[RING_NILPOTENT_QUOTIENT_RING]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_QUOTIENT_RING_IMAGE; RING_IDEAL_RADICAL;
               QUOTIENT_RING_0] THEN
  DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`] RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
   `IMAGE (f:A->A->bool) s = {a} ==> !x. x IN s ==> f x = a`)) THEN
  ASM_SIMP_TAC[]);;

let IDEAL_POW_SUBSET_FINITE_QUOTIENT = prove
 (`!(r:A ring) i j.
        local_ring r /\ proper_ideal r i /\
        ring_ideal r j /\ FINITE(ring_carrier(quotient_ring r j))
        ==> ?n. ideal_pow r i n SUBSET j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
    ARTINIAN_QUOTIENT_RING_RADICAL_POW_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_IMP_ARTINIAN_RING] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(SET_RULE
   `(s:A->bool) SUBSET t ==> t SUBSET u ==> s SUBSET u`) THEN
  MATCH_MP_TAC IDEAL_POW_MONO THEN
  REWRITE_TAC[SUBSET; radical; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal; RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?m d. ~(d = 0) /\
          ring_coset r j (ring_pow r (x:A) m) =
          ring_coset r j (ring_pow r x (m + d))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. ring_coset r j (ring_pow r (x:A) n)`; `(:num)`]
      FINITE_IMAGE_INJ_EQ) THEN
    REWRITE_TAC[IN_UNIV; REWRITE_RULE[INFINITE] num_INFINITE] THEN
    MATCH_MP_TAC(TAUT `q /\ (~p ==> r) ==> (p ==> ~q) ==> r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(quotient_ring r (j:A->bool))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_pow r (x:A) k` THEN ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
       (ARITH_RULE `~(p:num = q) ==> p < q \/ q < p`)) THENL
       [MAP_EVERY EXISTS_TAC [`p:num`; `q - p:num`];
        MAP_EVERY EXISTS_TAC [`q:num`; `p - q:num`]] THEN
      ASM_SIMP_TAC[ARITH_RULE
       `p:num < q ==> ~(q - p = 0) /\ p + (q - p) = q`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r (x:A) d IN i` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW_IN_IDEAL THEN
    ASM_MESON_TAC[proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (ring_add r (ring_1 r) (ring_neg r (ring_pow r (x:A) d)))`
  MP_TAC THENL
   [MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_NEG; RING_POW] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROPER_IDEAL_UNIT] o
      check (fun th -> concl th = `proper_ideal r (i:A->bool)`)) THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT (i:A->bool) {u | P u} <=> !u. u IN i ==> ~P u`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `m + 1:num` THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow r (x:A) m =
    ring_mul r (ring_sub r (ring_pow r x m) (ring_pow r x (m + d))) b`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) (ring_add r (ring_1 r) (ring_neg r y)) b =
      ring_1 r
      ==> z = ring_mul r (ring_sub r z (ring_mul r z y)) b`)) THEN
    ASM_SIMP_TAC[RING_POW];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `ring_coset:A ring->(A->bool)->A->A->bool`))
          (concl th))) THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_POW]]);;

let ARTINIAN_RING_REDUCED_IDEMPOTENT_MAXIMAL = prove
 (`!r:A ring.
        artinian_ring r /\
        (!m. maximal_ideal r m ==> m SUBSET ideal_pow r m 2)
        ==> radical r {ring_0 r} = {ring_0 r}`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. maximal_ideal r m ==> ideal_pow r m 2 = (m:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `2`] IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL;
                 MAXIMAL_IDEAL_IMP_SUBSET; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. maximal_ideal r m ==> !n. ideal_pow r (m:A->bool) (n + 1) = m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool) /\ ideal_prod r m m = m`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
      ASM_REWRITE_TAC[num_CONV `2`; ideal_pow] THEN
      ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[ADD_CLAUSES; IDEAL_POW_1; ideal_pow];
    ALL_TAC] THEN
  ABBREV_TAC `S = {m:A->bool | maximal_ideal r m}` THEN
  SUBGOAL_THEN
   `FINITE(S:(A->bool)->bool) /\ !m:A->bool. m IN S <=> maximal_ideal r m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pairwise (\m m'. ring_setadd r m m' = ring_carrier r) (S:(A->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:A->bool`; `m':A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MAXIMAL_IDEAL_COMAXIMAL; MAXIMAL_IMP_RING_IDEAL] THEN
    DISCH_TAC THEN UNDISCH_TAC `maximal_ideal r (m':A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ideal_pow r (radical r {ring_0 r}) (n + 1) =
        radical r {ring_0 r}:A->bool`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `radical r {ring_0 r} = ideal_product r S (\m:A->bool. m)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`; `\m:A->bool. m`]
        IDEAL_PRODUCT_COMAXIMAL) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
        ARTINIAN_RING_JACOBSON_RADICAL th)]) THEN
      REWRITE_TAC[jacobson_radical; EXTENSION; IN_INTER; INTERS_GSPEC;
                  IN_INTERS; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`; `\m:A->bool. m`; `n + 1`]
      IDEAL_PRODUCT_POW) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
              MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  ASM_CASES_TAC `k = 0` THENL
   [UNDISCH_TAC `ideal_pow r (radical r {ring_0 r}) k = {ring_0 r:A}` THEN
    UNDISCH_TAC `k = 0` THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ideal_pow] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV
       [SYM(ASSUME `ring_carrier r = {ring_0 r:A}`)] THEN
      REWRITE_TAC[NILRADICAL_SUBSET];
      REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_NILRADICAL]];
    FIRST_X_ASSUM(MP_TAC o SPEC `k - 1`) THEN
    ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `~(k = 0) ==> 1 <= k`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* An Artinian ring is a finite product of Artinian local rings r/m^k, one   *)
(* for each maximal ideal m: a power of the nilradical is 0, so for some k   *)
(* the ideals m^k, which are pairwise comaximal, have product 0              *)
(* (IDEAL_PRODUCT_POW of ANT/ideal_arith.ml); then the Chinese remainder     *)
(* theorem applies, and r/m^k is local by                                    *)
(* LOCAL_QUOTIENT_RING_MAXIMAL_RADICAL of Library/ringtheory.ml. The factors *)
(* of a finite product of local rings are determined by the ring up to       *)
(* isomorphism (PRODUCT_LOCAL_RINGS_ISOMORPHIC of Library/ringtheory.ml).    *)
(* A reduced Artinian ring is the product of its residue fields, by the      *)
(* explicit map                                                              *)
(* x |-> RESTRICTION {m | maximal_ideal r m} (\m. ring_coset r m x)          *)
(* (ARTINIAN_RING_REDUCED_PRODUCT_FIELDS).                                   *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_RING_STRUCTURE = prove
 (`!r:A ring.
        artinian_ring r
        ==> ?k. FINITE {m | maximal_ideal r m} /\
                r isomorphic_ring
                product_ring {m | maximal_ideal r m}
                             (\m. quotient_ring r (ideal_pow r m k)) /\
                !m. maximal_ideal r m
                    ==> local_ring(quotient_ring r (ideal_pow r m k)) /\
                        artinian_ring(quotient_ring r (ideal_pow r m k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  EXISTS_TAC `SUC k` THEN
  ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL;
               LOCAL_QUOTIENT_RING_MAXIMAL_RADICAL; RADICAL_PRIME_IDEAL_POW;
               MAXIMAL_IMP_PRIME_IDEAL;
               ARTINIAN_QUOTIENT_RING; RING_IDEAL_IDEAL_POW; NOT_SUC] THEN
  ABBREV_TAC `S = {m:A->bool | maximal_ideal r m}` THEN
  SUBGOAL_THEN
   `FINITE(S:(A->bool)->bool) /\ !m:A->bool. m IN S <=> maximal_ideal r m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pairwise (\m m'. ring_setadd r (ideal_pow r m (SUC k))
                                   (ideal_pow r m' (SUC k)) = ring_carrier r)
             (S:(A->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:A->bool`; `m':A->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal r (m':A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier r INTER INTERS {ideal_pow r m (SUC k) | (m:A->bool) IN S} =
    {ring_0 r}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SING_SUBSET; IN_INTER; INTERS_GSPEC; IN_ELIM_THM;
                  RING_0] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]] THEN
    MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`;
                   `\m:A->bool. ideal_pow r m (SUC k)`]
      IDEAL_PRODUCT_COMAXIMAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`; `\m:A->bool. m`; `SUC k`]
      IDEAL_PRODUCT_POW) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_pow r (radical r {ring_0 r}:A->bool) (SUC k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_MONO THEN
      REWRITE_TAC[SUBSET; IN_NILRADICAL] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `ideal_product r S (\m:A->bool. m)`]
          RING_IDEAL_IMP_SUBSET) THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
        UNDISCH_TAC `(x:A) IN ideal_product r S (\m. m)` THEN SET_TAC[];
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`; `\m:A->bool. m`;
                       `p:A->bool`] IDEAL_PRODUCT_SUBSET) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL;
                     ARTINIAN_RING_PRIME_IMP_MAXIMAL] THEN
        UNDISCH_TAC `(x:A) IN ideal_product r S (\m. m)` THEN SET_TAC[]];
      MP_TAC(ISPECL [`r:A ring`; `radical r {ring_0 r}:A->bool`; `k:num`;
                     `SUC k`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_REWRITE_TAC[NILRADICAL_SUBSET; ARITH_RULE `k <= SUC k`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:(A->bool)->bool`;
                 `\m:A->bool. ideal_pow r m (SUC k)`]
    CHINESE_REMAINDER_PRODUCT_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME
   `ring_carrier r INTER INTERS {ideal_pow r m (SUC k) | (m:A->bool) IN S} =
    {ring_0 r}`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:A->bool`,`:B`] ISOMORPHIC_RING_TRANS) THEN
  EXISTS_TAC `quotient_ring r {ring_0 r:A}` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_RING_SYM] THEN
  REWRITE_TAC[QUOTIENT_RING_ZERO_ISOMORPHIC]);;

let ARTINIAN_RING_REDUCED_PRODUCT_FIELDS = prove
 (`!r:A ring.
        artinian_ring r /\ radical r {ring_0 r} = {ring_0 r}
        ==> FINITE {m | maximal_ideal r m} /\
            ring_isomorphism
             (r,product_ring {m | maximal_ideal r m} (\m. quotient_ring r m))
             (\x. RESTRICTION {m | maximal_ideal r m} (\m. ring_coset r m x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. m`]
    RING_ISOMORPHISM_PRODUCT_QUOTIENT_RING) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM;
               MAXIMAL_IMP_RING_IDEAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[pairwise; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:A->bool`; `m':A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MAXIMAL_IDEAL_COMAXIMAL; MAXIMAL_IMP_RING_IDEAL] THEN
    DISCH_TAC THEN UNDISCH_TAC `maximal_ideal r (m':A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET];
    UNDISCH_TAC `radical r {ring_0 r} = {ring_0 r:A}` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      ARTINIAN_RING_JACOBSON_RADICAL th)]) THEN
    REWRITE_TAC[jacobson_radical; EXTENSION; IN_INTER; IN_INTERS;
                IN_ELIM_THM; IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* If the zero ideal is a finite product of powers of maximal ideals, then   *)
(* r is Noetherian iff it is Artinian: each layer of the filtration          *)
(* r > m1 > m1 m2 > ... > 0 is killed by a maximal ideal, so that under      *)
(* either chain condition r has finite length as a module over itself.       *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_EQ_ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO = prove
 (`!r s (f:K->A->bool) g.
        FINITE s /\ (!i. i IN s ==> maximal_ideal r (f i)) /\
        ideal_product r s (\i. ideal_pow r (f i) (g i)) = {ring_0 r}
        ==> (noetherian_ring r <=> artinian_ring r)`,
  let induct = prove
   (`!(r:A ring) P.
        P(ring_carrier r) /\
        (!m k. maximal_ideal r m /\ ring_ideal r k /\ P k
               ==> P(ideal_prod r m k))
        ==> !s (f:K->A->bool) g.
                FINITE s /\ (!i. i IN s ==> maximal_ideal r (f i))
                ==> P(ideal_product r s (\i. ideal_pow r (f i) (g i)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!m k n. maximal_ideal r m /\ ring_ideal r k /\ P k
              ==> P(ideal_prod r (ideal_pow r m n) (k:A->bool))`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:A->bool`; `k:A->bool`] THEN
      REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
      INDUCT_TAC THENL
       [ASM_SIMP_TAC[ideal_pow; IDEAL_PROD_CARRIER_LEFT];
        REWRITE_TAC[IDEAL_POW_SUC] THEN
        MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_pow r (m:A->bool) n`;
                       `k:A->bool`] IDEAL_PROD_ASSOC) THEN
        ASM_SIMP_TAC[MAXIMAL_IDEAL_IMP_SUBSET; RING_IDEAL_IMP_SUBSET;
                     RING_IDEAL_IDEAL_POW] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_PROD]];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[IDEAL_PRODUCT_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `f:K->A->bool` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN X_GEN_TAC `g:K->num` THEN
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                   `\i. ideal_pow r ((f:K->A->bool) i) ((g:K->num) i)`; `a:K`]
      IDEAL_PRODUCT_INSERT) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_PRODUCT])
  and layer = prove
   (`!(r:A ring) m k.
        (noetherian_ring r \/ artinian_ring r) /\
        maximal_ideal r m /\ ring_ideal r k /\
        (?N. !c n. submodule_chain r (ring_module r) c n /\
                   (!i. i <= n ==> k SUBSET c i /\ c i SUBSET ring_carrier r)
                   ==> n <= N)
        ==> ?N. !c n. submodule_chain r (ring_module r) c n /\
                      (!i. i <= n ==> ideal_prod r m k SUBSET c i /\
                                      c i SUBSET ring_carrier r)
                      ==> n <= N`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)))) THEN
    SUBGOAL_THEN
     `ring_ideal r (ideal_prod r m k) /\ ideal_prod r m (k:A->bool) SUBSET k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
      MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN
      ASM_SIMP_TAC[MAXIMAL_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a x:A. a IN m /\ x IN k ==> ring_mul r a x IN ideal_prod r m k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    ABBREV_TAC `j = ideal_prod r (m:A->bool) k` THEN
    SUBGOAL_THEN
     `?b. FINITE b /\ b SUBSET k /\
          ideal_generated r (j UNION b) = (k:A->bool)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [FIRST_ASSUM(MP_TAC o SPEC `k:A->bool` o
          GEN_REWRITE_RULE I [noetherian_ring]) THEN
        ASM_REWRITE_TAC[finitely_generated_ideal] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `b:A->bool` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(b:A->bool) SUBSET k` ASSUME_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
          REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]] THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
          ASM_REWRITE_TAC[UNION_SUBSET];
          FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
            check (fun th -> lhs(concl th) = `ideal_generated r (b:A->bool)`))
          THEN MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[]];
        MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                       `ring_mul r:A->A->A`; `m:A->bool`; `j:A->bool`;
                       `k:A->bool`] MODULE_MAXIMAL_IDEAL_DCC_SPAN) THEN
        REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    SUBMODULE_RING_MODULE; MODULE_SPAN_RING_MODULE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:num->A->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `artinian_ring(r:A ring)` THEN
        REWRITE_TAC[ARTINIAN_RING_EQ_DCC] THEN
        EXISTS_TAC `d:num->A->bool` THEN ASM_REWRITE_TAC[GSYM ADD1]];
      ALL_TAC] THEN
    EXISTS_TAC `CARD(b:A->bool) + N` THEN
    MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_ADD THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                    RING_IDEAL_CARRIER] THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `m:A->bool`; `j:A->bool`;
                   `k:A->bool`; `b:A->bool`]
      MODULE_MAXIMAL_IDEAL_SPAN_CHAIN) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                MODULE_SPAN_RING_MODULE] THEN
    ASM_REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `noetherian_ring r \/ artinian_ring r
    ==> finite_length_module r (ring_module (r:A ring))`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `\j:A->bool.
          ?N. !c n. submodule_chain r (ring_module r) c n /\
                    (!i. i <= n ==> j SUBSET c i /\
                                    c i SUBSET ring_carrier r)
                    ==> n <= N`] induct) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `n = 0 ==> n <= 0`) THEN
        MATCH_MP_TAC(ISPECL
         [`r:A ring`; `ring_module r:A group#(A->A->A)`;
          `ring_carrier r:A->bool`; `c:num->A->bool`]
         SUBMODULE_CHAIN_INTERVAL_REFL) THEN
        ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC layer THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o
        SPECL [`s:K->bool`; `f:K->A->bool`; `g:K->num`])] THEN
    ASM_REWRITE_TAC[finite_length_module] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `c:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `submodule_chain r (ring_module r) (c:num->A->bool) n` THEN
    REWRITE_TAC[submodule_chain; SUBMODULE_RING_MODULE] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IMP_SUBSET; SING_SUBSET];
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`]
      FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN) THEN
    REWRITE_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE;
                ARTINIAN_RING_MODULE] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Akizuki-Hopkins theorem: a ring is Artinian iff it is Noetherian and  *)
(* every prime ideal is maximal. In an Artinian ring the zero ideal is a     *)
(* product of powers of the maximal ideals                                   *)
(* (ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO), and in a Noetherian ring it         *)
(* contains a product of prime ideals (NOETHERIAN_PRIME_PRODUCT_SUBSET of    *)
(* ANT/ideal_arith.ml), so both directions follow from the last section. So  *)
(* Artinian rings are Noetherian and of finite length as modules over        *)
(* themselves, and a product of rings is Artinian iff its factors are and    *)
(* all but finitely many of them are trivial. The quotient ring r/j is       *)
(* Artinian iff the r-module r/j has finite length, and it is Artinian when  *)
(* r is Noetherian and every prime containing j is maximal. Over a domain    *)
(* that is not a field, every module of finite length is torsion; over a     *)
(* principal ideal domain, r/(d) has finite length for every nonzero d.      *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO = prove
 (`!r:A ring.
        artinian_ring r
        ==> ?k. ideal_product r {m | maximal_ideal r m} (\m. ideal_pow r m k) =
                {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  EXISTS_TAC `k:num` THEN
  MP_TAC(ISPEC `r:A ring` ARTINIAN_RING_FINITE_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT]] THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. m`; `k:num`] IDEAL_PRODUCT_POW) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC IDEAL_POW_MONO THEN
  REWRITE_TAC[SUBSET; IN_NILRADICAL] THEN X_GEN_TAC `x:A` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `ideal_product r {m:A->bool | maximal_ideal r m} (\m. m)`]
      RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
    UNDISCH_TAC
     `(x:A) IN ideal_product r {m | maximal_ideal r m} (\m. m)` THEN
    SET_TAC[];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                   `\m:A->bool. m`; `p:A->bool`] IDEAL_PRODUCT_SUBSET) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; MAXIMAL_IMP_RING_IDEAL;
                 ARTINIAN_RING_PRIME_IMP_MAXIMAL] THEN
    UNDISCH_TAC
     `(x:A) IN ideal_product r {m | maximal_ideal r m} (\m. m)` THEN
    SET_TAC[]]);;

let AKIZUKI_HOPKINS = prove
 (`!r:A ring.
        artinian_ring r <=>
        noetherian_ring r /\ !p. prime_ideal r p ==> maximal_ideal r p`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[ARTINIAN_RING_PRIME_IMP_MAXIMAL] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
      MATCH_MP ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
    MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                   `\m:A->bool. m`; `\m:A->bool. (k:num)`]
      NOETHERIAN_EQ_ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
    ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `{ring_0 r:A}`]
      NOETHERIAN_PRIME_PRODUCT_SUBSET) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0; monomial] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `monomial_vars(e:(A->bool)->num)`;
                   `\p:A->bool. p`; `e:(A->bool)->num`]
      NOETHERIAN_EQ_ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT]]);;

let ARTINIAN_IMP_NOETHERIAN_RING = prove
 (`!r:A ring. artinian_ring r ==> noetherian_ring r`,
  SIMP_TAC[AKIZUKI_HOPKINS]);;

let ARTINIAN_PRODUCT_RING = prove
 (`!(r:K->A ring) k.
        artinian_ring(product_ring k r) <=>
        FINITE {i | i IN k /\ ~trivial_ring(r i)} /\
        !i. i IN k ==> artinian_ring (r i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_IMP_NOETHERIAN_RING) THEN
      SIMP_TAC[NOETHERIAN_PRODUCT_RING];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ_ALT] ARTINIAN_RING_EPIMORPHIC_IMAGE)) THEN
      ASM_MESON_TAC[RING_EPIMORPHISM_PRODUCT_PROJECTION]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K->bool`; `r:K->A ring`]
    ISOMORPHIC_PRODUCT_RING_SUPPORT) THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_RING_ARTINIANNESS) THEN
  SUBGOAL_THEN
   `!l. FINITE l
        ==> (!i. i IN l ==> artinian_ring((r:K->A ring) i))
            ==> artinian_ring(product_ring l r)`
  (fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] th) THEN
             ASM_REWRITE_TAC[] THEN ASM SET_TAC[]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[artinian_ring] THEN
    MATCH_MP_TAC(MESON[WF_FALSE] `(R:X->X->bool) = (\x y. F) ==> WF R`) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:(K->A)->bool`; `t:(K->A)->bool`] THEN
    SUBGOAL_THEN `trivial_ring(product_ring {} (r:K->A ring))` MP_TAC THENL
     [REWRITE_TAC[TRIVIAL_PRODUCT_RING; NOT_IN_EMPTY]; ALL_TAC] THEN
    REWRITE_TAC[trivial_ring] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`product_ring {} (r:K->A ring)`; `s:(K->A)->bool`]
      IN_RING_IDEAL_0) THEN
    MP_TAC(ISPECL [`product_ring {} (r:K->A ring)`; `t:(K->A)->bool`]
      IN_RING_IDEAL_0) THEN
    MP_TAC(ISPECL [`product_ring {} (r:K->A ring)`; `s:(K->A)->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`product_ring {} (r:K->A ring)`; `t:(K->A)->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `l:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K->A ring`; `{a:K}`; `l:K->bool`]
    ISOMORPHIC_PRODUCT_RING_DISJOINT_UNION) THEN
  ASM_REWRITE_TAC[SET_RULE `DISJOINT {a:K} l <=> ~(a IN l)`] THEN
  REWRITE_TAC[SET_RULE `{a:K} UNION l = a INSERT l`] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_ARTINIANNESS) THEN
  REWRITE_TAC[ARTINIAN_PROD_RING] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:K->A ring`; `a:K`] ISOMORPHIC_PRODUCT_RING_SING) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_ARTINIANNESS) THEN
  ASM_REWRITE_TAC[]);;

let ARTINIAN_RING_EQ_FINITE_LENGTH = prove
 (`!r:A ring. artinian_ring r <=> finite_length_module r (ring_module r)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC NOETHERIAN_ARTINIAN_IMP_FINITE_LENGTH THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE;
                 ARTINIAN_RING_MODULE; ARTINIAN_IMP_NOETHERIAN_RING];
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`]
      FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN) THEN
    SIMP_TAC[MODULE_RING_MODULE; ARTINIAN_RING_MODULE]]);;

let ARTINIAN_QUOTIENT_RING_EQ_FINITE_LENGTH = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> (artinian_ring(quotient_ring r j) <=>
             finite_length_module r (quotient_module (ring_module r) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
    `algebra_module (r:A ring,quotient_ring r j) (ring_coset r j)`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_QUOTIENT_RING_ALGEBRA_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM RESTRICT_SCALARS_RING_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring r (j:A->bool)`; `ring_coset r (j:A->bool)`;
    `ring_module (quotient_ring r (j:A->bool))`]
   MODULE_LENGTH_RESTRICT_SCALARS_EPIMORPHISM) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; ARTINIAN_RING_EQ_FINITE_LENGTH]);;

let ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j /\
        (!p. prime_ideal r p /\ j SUBSET p ==> maximal_ideal r p)
        ==> artinian_ring(quotient_ring r j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[AKIZUKI_HOPKINS] THEN
  ASM_SIMP_TAC[NOETHERIAN_QUOTIENT_RING] THEN
  X_GEN_TAC `k:(A->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`;
                 `{x | x IN ring_carrier r /\ ring_coset r j x IN
                       (k:(A->bool)->bool)}`;
                 `k:(A->bool)->bool`]
    MAXIMAL_IDEAL_CORRESPONDENCE) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `quotient_ring r (j:A->bool)` THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
                 RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_KERNEL_RING_COSET) THEN
    ASM_REWRITE_TAC[ring_kernel] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]);;

let MODULE_TORSION_FINITE_LENGTH = prove
 (`!(r:A ring) G (e:A->B->B).
        integral_domain r /\ ~field r /\ module r (G,e) /\
        finite_length_module r (G,e)
        ==> module_torsion r (G,e) = group_carrier G`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM;
              MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN
               (ASSUME `integral_domain (r:A ring)`)] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~field(r:A ring)` THEN REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
  MATCH_MP_TAC ARTINIAN_RING_PRIME_IMP_MAXIMAL THEN
  ASM_REWRITE_TAC[PRIME_IDEAL_0; ARTINIAN_RING_EQ_FINITE_LENGTH] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:(A group#(A->A->A))`;
                 `(G:B group,e:A->B->B)`; `\c:A. (e:A->B->B) c x`]
    MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (r ==> s) ==> (p ==> (r <=> q)) ==> s`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; module_monomorphism; module_homomorphism;
                group_monomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MODULE_ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r c d:A` o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  REWRITE_TAC[module_on; FST; SND] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r (ring_module r,(G:B group,e:A->B->B)) (\c:A. e c x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B)
      (group_image (FST(ring_module r),G) (\c:A. e c x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                   `\c:A. (e:A->B->B) c x`] SUBMODULE_GROUP_IMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `group_image (FST(ring_module r),G) (\c:A. (e:A->B->B) c x)`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_REWRITE_TAC[module_on; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_module r:(A group#(A->A->A))`;
    `(subgroup_generated G
       (group_image (FST(ring_module r),G) (\c:A. (e:A->B->B) c x)),e)`]
   ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[isomorphic_module] THEN ASM_MESON_TAC[]; SIMP_TAC[]]);;

let PID_QUOTIENT_RING_FINITE_LENGTH = prove
 (`!(r:A ring) d.
        PID r /\ d IN ring_carrier r /\ ~(d = ring_0 r)
        ==> finite_length_module r
              (quotient_module (ring_module r) (ideal_generated r {d}))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM ARTINIAN_QUOTIENT_RING_EQ_FINITE_LENGTH;
           RING_IDEAL_IDEAL_GENERATED] THEN
  MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] PID_MAXIMAL_EQ_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ideal_generated r {d:A} SUBSET {ring_0 r}` THEN
  REWRITE_TAC[SUBSET; IN_SING] THEN DISCH_THEN(MP_TAC o SPEC `d:A`) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING]);;
