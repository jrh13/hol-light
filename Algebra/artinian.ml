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
(* Noetherian and all its prime ideals are maximal (AKIZUKI_HOPKINS). Over   *)
(* an Artinian ring a module is Noetherian if and only if it is Artinian     *)
(* (ARTINIAN_RING_NOETHERIAN_EQ_ARTINIAN_MODULE), and a finitely generated   *)
(* module over a Noetherian ring has finite length if and only if its        *)
(* associated primes are maximal                                             *)
(* (FINITE_LENGTH_EQ_ASSOCIATED_PRIMES_MAXIMAL).                             *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/primary.ml";;

(* ------------------------------------------------------------------------- *)
(* Artinian modules: the descending chain condition on submodules, in the    *)
(* form that the proper inclusion of submodules is wellfounded; equivalently *)
(* there is no infinite strictly descending sequence of submodules, or every *)
(* nonempty set of submodules has a minimal element. Like the Noetherian     *)
(* modules they are closed under epimorphic images, monomorphic preimages,   *)
(* submodules, quotients, extensions and finite products and sums, and every *)
(* module with a finite carrier is Artinian. Along an epimorphism of rings a *)
(* module is Artinian over the one ring exactly when it is over the other    *)
(* (ARTINIAN_MODULE_RESTRICT_SCALARS_EPIMORPHISM), and a module that an      *)
(* ideal j kills is Artinian over r exactly when it is Artinian over r/j     *)
(* (ARTINIAN_MODULE_QUOTIENT_RING_ACTION). A localization of an Artinian     *)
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
  REPEAT GEN_TAC THEN
  REWRITE_TAC[artinian_module; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (ISPEC `\t. {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
                    (f:B->C) x IN t}`
     (ONCE_REWRITE_RULE[SWAP_FORALL_THM] WF_MEASURE_GEN))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:C->bool`; `u:C->bool`] THEN STRIP_TAC THEN
  REPEAT(CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE];
    ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (MODULE_VAR_RULE SUBMODULE_IMP_SUBSET))) THEN
  ASM SET_TAC[]);;

let ARTINIAN_MODULE_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f /\ artinian_module r N
        ==> artinian_module r M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[artinian_module; MODULE_MONOMORPHISM_INJECTIVE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (ISPEC `IMAGE (f:B->C)`
     (ONCE_REWRITE_RULE[SWAP_FORALL_THM] WF_MEASURE_GEN))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:B->bool`; `t:B->bool`] THEN STRIP_TAC THEN
  REPEAT(CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_HOMOMORPHIC_IMAGE]; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (MODULE_VAR_RULE SUBMODULE_IMP_SUBSET))) THEN
  ASM SET_TAC[]);;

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
  SUBGOAL_THEN `(s:C->bool) = t` MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`G:B group`; `G':C group`; `G'':D group`; `f:B->C`; `g:C->D`]
     SUBGROUP_EXACT_SEQUENCE_EQ) THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; PSUBSET];
    ASM SET_TAC[]]);;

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

let ARTINIAN_MODULE_RESTRICT_SCALARS_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_epimorphism(r,s) h
        ==> (artinian_module r (restrict_scalars h M) <=>
             artinian_module s M)`,
  SIMP_TAC[artinian_module; SUBMODULE_RESTRICT_SCALARS_EPIMORPHISM]);;

let ARTINIAN_MODULE_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B).
        ring_ideal r j /\ module r (G,e) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G)
        ==> (artinian_module (quotient_ring r j)
                             (G,quotient_ring_action e) <=>
             artinian_module r (G,e))`,
  SIMP_TAC[artinian_module; SUBMODULE_QUOTIENT_RING_ACTION]);;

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
(* is the length of a longest chain (MODULE_LENGTH; in                       *)
(* MODULE_LENGTH_FROM_CHAIN the existence of a chain stands for the module   *)
(* hypothesis); a bound on the lengths of all chains bounds it               *)
(* (MODULE_LENGTH_LE), and a chain that no chain exceeds in length gives it  *)
(* (MODULE_LENGTH_UNIQUE); for every module it is the least number that      *)
(* bounds the lengths of all chains, as the operator minimal gives it        *)
(* (MODULE_LENGTH_MINIMAL). A monomorphism maps a chain of submodules to a   *)
(* chain of the same length (SUBMODULE_CHAIN_MONOMORPHIC_IMAGE), the         *)
(* preimages of the terms of a chain under an epimorphism form a chain       *)
(* (SUBMODULE_CHAIN_EPIMORPHIC_PREIMAGE), a chain whose last term lies in    *)
(* the first term of another one can be continued by that one                *)
(* (SUBMODULE_CHAIN_APPEND), and a submodule that lies strictly between two  *)
(* consecutive terms of a chain, below its first term or above its last one  *)
(* can be put into the chain (SUBMODULE_CHAIN_INSERT).                       *)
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

let SUBMODULE_CHAIN_EPIMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f c n.
        module r M /\ module_epimorphism r (M,N) f /\ submodule_chain r N c n
        ==> submodule_chain r M
              (\i. {x | x IN group_carrier(FST M) /\ f x IN c i}) n`,
  REWRITE_TAC[submodule_chain; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(c:num->C->bool) i PSUBSET c(SUC i) /\
      c(SUC i) SUBSET group_carrier(FST(N:C group#(A->C->C)))`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_IMP_SUBSET) THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[LE_SUC_LT]]);;

let SUBMODULE_CHAIN_APPEND = prove
 (`!r (M:B group#(A->B->B)) c d m n.
        submodule_chain r M c m /\ submodule_chain r M d n /\ c m SUBSET d 0
        ==> submodule_chain r M (\i. if i <= m then c i else d(i - m))
                                (m + n)`,
  REWRITE_TAC[submodule_chain] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (ARITH_RULE
   `SUC i <= m \/ i = m \/ m < i`)
  THENL
   [ASM_SIMP_TAC[ARITH_RULE `SUC i <= m ==> i <= m`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC m <= m)`;
                    ARITH_RULE `SUC m - m = SUC 0`] THEN
    MATCH_MP_TAC SUBSET_PSUBSET_TRANS THEN
    EXISTS_TAC `(d:num->B->bool) 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[ARITH_RULE
     `m < i ==> ~(SUC i <= m) /\ ~(i <= m) /\ SUC i - m = SUC(i - m)`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let SUBMODULE_CHAIN_INSERT = prove
 (`!r (M:B group#(A->B->B)) c n b k.
        submodule_chain r M c n /\ submodule r M b /\ k <= SUC n /\
        (0 < k ==> c(k - 1) PSUBSET b) /\ (k <= n ==> b PSUBSET c k)
        ==> submodule_chain r M
              (\i. if i < k then c i else if i = k then b else c(i - 1))
              (SUC n)`,
  REWRITE_TAC[submodule_chain] THEN REPEAT STRIP_TAC THENL
   [REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[] THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (ARITH_RULE
     `SUC i < k \/ k = SUC i \/ i = k \/ k < i`) THENL
     [SUBGOAL_THEN `i < k /\ i < n:num` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[ARITH_RULE `i < SUC i`; LT_REFL] THEN
      UNDISCH_TAC `k <= n ==> b PSUBSET (c:num->B->bool) k` THEN
      UNDISCH_TAC `0 < k ==> (c:num->B->bool)(k - 1) PSUBSET b` THEN
      ASM_REWRITE_TAC[LT_0; SUC_SUB1] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[LT_REFL; ARITH_RULE `~(SUC k < k) /\ ~(SUC k = k)`;
                      SUC_SUB1] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[ARITH_RULE
       `k < i ==> ~(SUC i < k) /\ ~(SUC i = k) /\ ~(i < k) /\ ~(i = k)`;
       SUC_SUB1] THEN
      SUBGOAL_THEN `i = SUC(i - 1) /\ i - 1 < n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[]]]]);;

let MODULE_LENGTH_FROM_CHAIN = prove
 (`!r (M:B group#(A->B->B)).
        (?c n. submodule_chain r M c n) /\ finite_length_module r M
        ==> (?c. submodule_chain r M c (module_length r M)) /\
            (!c n. submodule_chain r M c n ==> n <= module_length r M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_length_module; module_length] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?N. (?c. submodule_chain r (M:B group#(A->B->B)) c N) /\
        !c n. submodule_chain r M c n ==> n <= N`
  (ACCEPT_TAC o SELECT_RULE) THEN
  MP_TAC(ISPEC `\n. ?c. submodule_chain r (M:B group#(A->B->B)) c n`
    num_MAX) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MODULE_LENGTH = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_length_module r M
        ==> (?c. submodule_chain r M c (module_length r M)) /\
            (!c n. submodule_chain r M c n ==> n <= module_length r M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_LENGTH_FROM_CHAIN THEN
  ASM_MESON_TAC[SUBMODULE_CHAIN_0; MODULE_VAR_RULE SUBMODULE_TRIVIAL]);;

let MODULE_LENGTH_LE = prove
 (`!r (M:B group#(A->B->B)) N.
        module r M /\ (!c n. submodule_chain r M c n ==> n <= N)
        ==> finite_length_module r M /\ module_length r M <= N`,
  MESON_TAC[finite_length_module; MODULE_LENGTH]);;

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

let MODULE_LENGTH_MINIMAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_length r M =
            minimal N. !c n. submodule_chain r M c n ==> n <= N`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `finite_length_module r (M:B group#(A->B->B))` THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[NOT_LT];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[finite_length_module;
      NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[module_length; minimal]]);;

(* ------------------------------------------------------------------------- *)
(* Chains of submodules in an interval [t,s]: an interval with no submodule  *)
(* strictly between its ends has chains of length at most 1, and the chain   *)
(* length of [u,s] is at most that of [u,t] plus that of [t,s]. So a chain   *)
(* from 0 to M that cannot be refined, a composition series, has the length  *)
(* of M (MODULE_LENGTH_COMPOSITION_SERIES), and a module has finite length   *)
(* exactly when it has a composition series                                  *)
(* (FINITE_LENGTH_MODULE_EQ_COMPOSITION_SERIES).                             *)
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

let FINITE_LENGTH_MODULE_EQ_COMPOSITION_SERIES = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finite_length_module r M <=>
             ?c n. submodule_chain r M c n /\
                   c 0 = {group_id(FST M)} /\ c n = group_carrier(FST M) /\
                   (!i b. i < n /\ submodule r M b /\
                          c i SUBSET b /\ b SUBSET c(SUC i)
                          ==> b = c i \/ b = c(SUC i)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:num->B->bool`
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `c:num->B->bool`;
                   `n:num`] MODULE_LENGTH_COMPOSITION_SERIES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_LENGTH) THEN
  ABBREV_TAC `n = module_length r (M:B group#(A->B->B))` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:num->B->bool`) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`c:num->B->bool`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b k. submodule r (M:B group#(A->B->B)) b /\ k <= SUC n /\
          (0 < k ==> c(k - 1) PSUBSET b) /\ (k <= n ==> b PSUBSET c k) ==> F`
  (LABEL_TAC "max") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `c:num->B->bool`;
                   `n:num`; `b:B->bool`; `k:num`] SUBMODULE_CHAIN_INSERT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule_chain]) THEN
  SUBGOAL_THEN
   `!s. submodule r (M:B group#(A->B->B)) s
        ==> {group_id(FST M)} SUBSET s /\ s SUBSET group_carrier(FST M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; SING_SUBSET] THEN
    MESON_TAC[IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "max" (MP_TAC o SPECL
     [`{group_id(FST(M:B group#(A->B->B)))}`; `0`]) THEN
    ASM_SIMP_TAC[MODULE_VAR_RULE SUBMODULE_TRIVIAL; LE_0; LT_REFL;
                 PSUBSET] THEN
    MESON_TAC[];
    REMOVE_THEN "max" (MP_TAC o SPECL
     [`group_carrier(FST(M:B group#(A->B->B)))`; `SUC n`]) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER_GEN; LE_REFL; SUC_SUB1; PSUBSET; LT_0;
                 ARITH_RULE `~(SUC n <= n)`];
    MAP_EVERY X_GEN_TAC [`i:num`; `b:B->bool`] THEN STRIP_TAC THEN
    REMOVE_THEN "max" (MP_TAC o SPECL [`b:B->bool`; `SUC i`]) THEN
    ASM_SIMP_TAC[SUC_SUB1; PSUBSET; LT_0; LE_SUC_LT; LE_SUC; LT_IMP_LE] THEN
    MESON_TAC[]]);;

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
        ==> ?N. !c n. submodule_chain r (G,e) c n /\
                      (!i. i <= n ==> {group_id G} SUBSET c i /\ c i SUBSET s)
                      ==> n <= N`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `group_carrier G:B->bool`) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER; finite_length_module] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `c:num->B->bool` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[submodule_chain; SING_SUBSET] THEN
    MESON_TAC[SUBMODULE_IMP_SUBSET; SUBMODULE_IMP_SUBGROUP;
              IN_SUBGROUP_ID]] THEN
  UNDISCH_TAC `artinian_module r (G:B group,e:A->B->B)` THEN
  REWRITE_TAC[artinian_module; WF_IND] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\s:B->bool.
      submodule r (G,e) s
      ==> ?N. !c n. submodule_chain r (G:B group,e:A->B->B) c n /\
                    (!i. i <= n ==> {group_id G} SUBSET c i /\ c i SUBSET s)
                    ==> n <= N`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `s = {group_id G:B}` THENL
   [EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `n = 0 ==> n <= 0`) THEN
    MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_REFL THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`; `c:num->B->bool`] THEN
    ASM_MESON_TAC[];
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
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC)] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_ADD THEN EXISTS_TAC `t:B->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; IN_SUBGROUP_ID; SING_SUBSET];
    ASM_MESON_TAC[PSUBSET];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_CHAIN_INTERVAL_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`; `s:B->bool`;
      `c:num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PSUBSET]]);;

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
(* trivial, and a submodule of a module of finite length has the length of   *)
(* the module only when it is the whole module.                              *)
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
  REPEAT GEN_TAC THEN REWRITE_TAC[short_exact_module_sequence] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_exactness]) THEN
  SUBGOAL_THEN
   `(!a p. submodule_chain r (M1:B group#(A->B->B)) a p
           ==> submodule_chain r (M2:C group#(A->C->C))
                               (\i. IMAGE (u:B->C) (a i)) p) /\
    (!b q. submodule_chain r (M3:D group#(A->D->D)) b q
           ==> submodule_chain r M2
                (\i. {x | x IN group_carrier(FST M2) /\ (v:C->D) x IN b i})
                q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SUBMODULE_CHAIN_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `M1:B group#(A->B->B)`;
      MATCH_MP_TAC SUBMODULE_CHAIN_EPIMORPHIC_PREIMAGE THEN
      EXISTS_TAC `M3:D group#(A->D->D)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a p b q. submodule_chain r (M1:B group#(A->B->B)) a p /\
              submodule_chain r (M3:D group#(A->D->D)) b q
              ==> ?c. submodule_chain r (M2:C group#(A->C->C)) c (p + q)`
  (LABEL_TAC "C1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M2:C group#(A->C->C)`; `\i:num. IMAGE (u:B->C) (a i)`;
      `\i:num. {x | x IN group_carrier(FST(M2:C group#(A->C->C))) /\
                    (v:C->D) x IN b i}`; `p:num`; `q:num`]
     SUBMODULE_CHAIN_APPEND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]] THEN
    SUBGOAL_THEN
     `(a:num->B->bool) p SUBSET group_carrier(FST(M1:B group#(A->B->B))) /\
      group_id(FST(M3:D group#(A->D->D))) IN b 0`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[submodule_chain; submodule]) THEN
      ASM_SIMP_TAC[LE_REFL; LE_0; SUBGROUP_OF_IMP_SUBSET; IN_SUBGROUP_ID];
      RULE_ASSUM_TAC(REWRITE_RULE[group_image; group_kernel]) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N1 N3.
        (!a p. submodule_chain r (M1:B group#(A->B->B)) a p ==> p <= N1) /\
        (!b q. submodule_chain r (M3:D group#(A->D->D)) b q ==> q <= N3)
        ==> !c n. submodule_chain r (M2:C group#(A->C->C)) c n
                  ==> n <= N1 + N3`
  (LABEL_TAC "C2") THENL
   [REWRITE_TAC[submodule_chain] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`submodule r (M1:B group#(A->B->B))`;
      `submodule r (M3:D group#(A->D->D))`;
      `\i. {x | x IN group_carrier(FST(M1:B group#(A->B->B))) /\
                (u:B->C) x IN (c:num->C->bool) i}`;
      `\i. IMAGE (v:C->D) ((c:num->C->bool) i)`] WEAK_CHAIN_PAIR_BOUND) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE);
        MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE] THEN
      EXISTS_TAC `M2:C group#(A->C->C)` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(c:num->C->bool) i PSUBSET c(SUC i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; SET_TAC[]];
      SUBGOAL_THEN `(c:num->C->bool) i PSUBSET c(SUC i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[PSUBSET]] THEN
      MATCH_MP_TAC(TAUT
       `(p /\ q /\ q' ==> r) ==> p /\ ~r ==> ~q \/ ~q'`) THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`FST(M1:B group#(A->B->B))`;
        `FST(M2:C group#(A->C->C))`; `FST(M3:D group#(A->D->D))`]
        SUBGROUP_EXACT_SEQUENCE_EQ) THEN
      MAP_EVERY EXISTS_TAC [`u:B->C`; `v:C->D`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN
      ASM_SIMP_TAC[LE_SUC_LT; LT_IMP_LE] THEN
      ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> q) /\ (q ==> p /\ r) ==> (p <=> q) /\ (p ==> r)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[finite_length_module] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULE_LENGTH_UNIQUE THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`] MODULE_LENGTH) THEN
  MP_TAC(ISPECL [`r:A ring`; `M3:D group#(A->D->D)`] MODULE_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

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

let MODULE_LENGTH_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ trivial_group(FST M)
        ==> finite_length_module r M /\ module_length r M = 0`,
  REWRITE_TAC[trivial_group] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_LENGTH_COMPOSITION_SERIES THEN
  EXISTS_TAC `(\i. {group_id(FST(M:B group#(A->B->B)))}):num->B->bool` THEN
  ASM_SIMP_TAC[SUBMODULE_CHAIN_0; MODULE_VAR_RULE SUBMODULE_TRIVIAL; LT]);;

let MODULE_LENGTH_EQ_0 = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_length_module r M
        ==> (module_length r M = 0 <=> trivial_group(FST M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[MODULE_LENGTH_TRIVIAL]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
   [`\i. if i = 0 then {group_id(FST M)}
         else group_carrier(FST(M:B group#(A->B->B)))`; `1`] o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  REWRITE_TAC[submodule_chain; ARITH_RULE `i < 1 <=> i = 0`; NOT_SUC;
              FORALL_UNWIND_THM2; PSUBSET; SING_SUBSET; GROUP_ID] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[MODULE_VAR_RULE SUBMODULE_TRIVIAL; SUBMODULE_CARRIER_GEN]);;

let MODULE_LENGTH_SUBMODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ finite_length_module r M /\ submodule r M n
        ==> (module_length r (module_on M n) = module_length r M <=>
             n = group_carrier(FST M))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `a = a + b <=> b = 0`] THEN
  ASM_SIMP_TAC[MODULE_LENGTH_EQ_0; MODULE_QUOTIENT_MODULE;
               TRIVIAL_QUOTIENT_MODULE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Lengths along homomorphisms and under a change of the ring. A module has  *)
(* finite length exactly when the kernel and the image of an epimorphism out *)
(* of it do, and its length is then the sum of their lengths; so an          *)
(* epimorphism does not increase the length, and a module that embeds in a   *)
(* module of finite length has finite length at most that length. Isomorphic *)
(* modules have the same length, and the kernel and the cokernel of an       *)
(* endomorphism of a module of finite length have the same length, so that   *)
(* the endomorphism is injective exactly when it is surjective. Restriction  *)
(* of scalars along a ring epimorphism changes neither the submodules nor    *)
(* the length, a module that an ideal j kills has the same length over r and *)
(* over r/j (MODULE_LENGTH_QUOTIENT_RING_ACTION), and a localization of a    *)
(* module of finite length has finite length, at most that of the module.    *)
(* ------------------------------------------------------------------------- *)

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

let MODULE_LENGTH_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f /\
        finite_length_module r M
        ==> finite_length_module r N /\
            module_length r N <= module_length r M`,
  MESON_TAC[MODULE_LENGTH_EPIMORPHISM_KERNEL;
            ARITH_RULE `n:num = k + m ==> m <= n`]);;

let MODULE_LENGTH_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_monomorphism r (M,N) f /\
        finite_length_module r N
        ==> finite_length_module r M /\
            module_length r M <= module_length r N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULE_LENGTH_LE THEN
  ASM_MESON_TAC[SUBMODULE_CHAIN_MONOMORPHIC_IMAGE; MODULE_LENGTH_FROM_CHAIN]);;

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
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `f:B->B`] SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_epimorphism r
     ((G,(e:A->B->B)),module_on (G,e) (group_image (G,G) f)) (f:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARRIER_MODULE_ON_SUBMODULE) THEN
    REWRITE_TAC[group_image; FST] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[FST; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `module_on (G:B group,(e:A->B->B)) (group_image (G,G) f)`;
                 `f:B->B`] MODULE_LENGTH_EPIMORPHISM_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `group_image (G:B group,G) (f:B->B)`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_REWRITE_TAC[MODULE_ON_PAIR; FST; group_kernel; SUBGROUP_GENERATED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MODULE_MONOMORPHISM_EQ_EPIMORPHISM_FINITE_LENGTH = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M /\ finite_length_module r M /\
        module_homomorphism r (M,M) f
        ==> (module_monomorphism r (M,M) f <=> module_epimorphism r (M,M) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
    `SND(M:B group#(A->B->B))`; `f:B->B`] MODULE_LENGTH_KERNEL_COKERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `f:B->B`] SUBMODULE_GROUP_KERNEL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `f:B->B`] SUBMODULE_GROUP_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[PAIR; GSYM module_on] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `module_on (M:B group#(A->B->B)) (group_kernel (FST M,FST M) f)`]
    MODULE_LENGTH_EQ_0) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `quotient_module (M:B group#(A->B->B)) (group_image (FST M,FST M) f)`]
    MODULE_LENGTH_EQ_0) THEN
  ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_QUOTIENT_MODULE;
               TRIVIAL_QUOTIENT_MODULE_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[module_monomorphism; module_epimorphism;
                  GROUP_MONOMORPHISM; group_epimorphism; group_image;
                  MODULE_ON; TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN
  REWRITE_TAC[EXTENSION; SUBSET; IN_INTER; IN_SING] THEN
  ASM_MESON_TAC[IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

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

let MODULE_LENGTH_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B).
        ring_ideal r j /\ module r (G,e) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G)
        ==> (finite_length_module (quotient_ring r j)
                                  (G,quotient_ring_action e) <=>
             finite_length_module r (G,e)) /\
            module_length (quotient_ring r j) (G,quotient_ring_action e) =
            module_length r (G,e)`,
  SIMP_TAC[finite_length_module; module_length; submodule_chain;
           SUBMODULE_QUOTIENT_RING_ACTION]);;

let MODULE_LENGTH_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finite_length_module r M
        ==> finite_length_module (ring_localization r s)
                                 (module_localization r s M) /\
            module_length (ring_localization r s)
                          (module_localization r s M) <=
            module_length r M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MODULE_LENGTH_LE THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN REPEAT STRIP_TAC THEN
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
      ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Products, sums and free modules. The length is additive on products and   *)
(* on finite sums, so the free module on a finite set k has CARD k times the *)
(* length of the ring. A field has length 1 as a module over itself, and     *)
(* over a field the length of a finitely generated module is its dimension;  *)
(* an Artinian module over a field is finitely generated.                    *)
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
  MATCH_MP_TAC MODULE_LENGTH_COMPOSITION_SERIES THEN
  EXISTS_TAC `\i. if i = 0 then {ring_0 r:A} else ring_carrier r` THEN
  REWRITE_TAC[MODULE_RING_MODULE; submodule_chain; SUBMODULE_RING_MODULE;
              FST_RING_MODULE; RING_ADDITIVE_GROUP; ARITH_EQ; NOT_SUC;
              ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_IDEAL_0; RING_IDEAL_CARRIER];
    UNDISCH_TAC `~trivial_ring(r:A ring)` THEN REWRITE_TAC[trivial_ring] THEN
    MP_TAC(ISPEC `r:A ring` RING_0) THEN SET_TAC[];
    ASM_MESON_TAC[]]);;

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

let ARTINIAN_IMP_FINITELY_GENERATED_MODULE_FIELD = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ module r M /\ artinian_module r M
        ==> finitely_generated_module r M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    (MODULE_VAR_RULE MODULE_BASIS_EXISTS)) THEN
  ASM_REWRITE_TAC[module_basis] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[module_independent]; ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_module] THEN EXISTS_TAC `b:B->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM INFINITE; INFINITE_CARD_LE; le_c; IN_UNIV]) THEN
  UNDISCH_TAC `artinian_module r (M:B group#(A->B->B))` THEN
  REWRITE_TAC[artinian_module; WF_DCHAIN] THEN
  EXISTS_TAC `\n. module_span r (M:B group#(A->B->B))
                              (b DIFF IMAGE f {i:num | i < n})` THEN
  ASM_SIMP_TAC[MODULE_VAR_RULE SUBMODULE_MODULE_SPAN] THEN
  X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(SET_RULE
   `s SUBSET t /\ (?x:B. x IN t /\ ~(x IN s)) ==> s PSUBSET t`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[LT];
    EXISTS_TAC `(f:num->B) n`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[LT_REFL];
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`;
                   `(f:num->B) n`] MODULE_INDEPENDENT_NOT_IN_SPAN_DELETE) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; CONTRAPOS_THM] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_DELETE; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[LT]]);;

(* ------------------------------------------------------------------------- *)
(* The length of the quotients r/j as modules over r. For submodules n       *)
(* SUBSET k of a module M, length M/n = length k/n + length M/k, where k/n   *)
(* is the image of k in M/n (MODULE_LENGTH_QUOTIENT_MODULE_SUBSET). For a    *)
(* regular element b, length r/(a b) = length r/(a) + length r/(b), so the   *)
(* length of r/(prod_i q_i) is the sum of the lengths of the r/(q_i) for     *)
(* regular q_i. When M/n has finite length, length M/k <= length M/n for     *)
(* submodules n SUBSET k, with equality only for n = k                       *)
(* (MODULE_LENGTH_QUOTIENT_MODULE_MONO); so it is for ideals j SUBSET k and  *)
(* the lengths of r/k and r/j.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_LENGTH_QUOTIENT_MODULE_SUBSET = prove
 (`!r (M:B group#(A->B->B)) n k.
        module r M /\ submodule r M n /\ submodule r M k /\ n SUBSET k
        ==> submodule r (quotient_module M n)
                        (IMAGE (right_coset (FST M) n) k) /\
            (finite_length_module r (quotient_module M n) <=>
             finite_length_module r
              (module_on (quotient_module M n)
                         (IMAGE (right_coset (FST M) n) k)) /\
             finite_length_module r (quotient_module M k)) /\
            (finite_length_module r (quotient_module M n)
             ==> module_length r (quotient_module M n) =
                 module_length r
                  (module_on (quotient_module M n)
                             (IMAGE (right_coset (FST M) n) k)) +
                 module_length r (quotient_module M k))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `k:B->bool`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM_RIGHT_COSET;
                 MODULE_EPIMORPHISM_IMP_HOMOMORPHISM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) n`;
                 `IMAGE (right_coset G n) (k:B->bool)`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`; `n:B->bool`]
   THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ISOMORPHIC_MODULE_LENGTH) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_LENGTH_QUOTIENT_MODULE_MONO = prove
 (`!r (M:B group#(A->B->B)) n k.
        module r M /\ submodule r M n /\ submodule r M k /\ n SUBSET k /\
        finite_length_module r (quotient_module M n)
        ==> finite_length_module r (quotient_module M k) /\
            module_length r (quotient_module M k) <=
            module_length r (quotient_module M n) /\
            (module_length r (quotient_module M k) =
             module_length r (quotient_module M n) <=> n = k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`; `k:B->bool`]
    MODULE_LENGTH_QUOTIENT_MODULE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LE_ADDR; ARITH_RULE `b = a + b <=> a = 0`] THEN
  ASM_SIMP_TAC[MODULE_LENGTH_EQ_0; MODULE_MODULE_ON;
               MODULE_QUOTIENT_MODULE] THEN
  SUBGOAL_THEN
   `n subgroup_of FST(M:B group#(A->B->B)) /\ n normal_subgroup_of FST M /\
    k SUBSET group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                  MODULE_VAR_RULE MODULE_IMP_ABELIAN_GROUP;
                  MODULE_VAR_RULE SUBMODULE_IMP_SUBGROUP;
                  MODULE_VAR_RULE SUBMODULE_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ON; TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ;
               quotient_module; QUOTIENT_GROUP; QUOTIENT_GROUP_ID] THEN
  TRANS_TAC EQ_TRANS `(k:B->bool) SUBSET n` THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_SING; IMP_CONJ_ALT; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBSET]);;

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
   `ideal_generated r {ring_mul r a b} SUBSET ideal_generated r {b:A} /\
    {c | c IN ring_carrier r /\
         ring_mul r c b IN ideal_generated r {ring_mul r a b}} =
    ideal_generated r {a:A}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_MUL; SUBSET; EXTENSION;
                 IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_DIVIDES_TRANS; RING_DIVIDES_LMUL; RING_DIVIDES_REFL];
      X_GEN_TAC `c:A` THEN ASM_CASES_TAC `(c:A) IN ring_carrier r` THENL
       [ASM_MESON_TAC[RING_DIVIDES_LMUL2_REGULAR; RING_MUL_SYM];
        ASM_MESON_TAC[ring_divides]]];
    ALL_TAC] THEN
  ABBREV_TAC `j = ideal_generated r {ring_mul r a b:A}` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                 `j:A->bool`; `ideal_generated r {b:A}`]
    MODULE_LENGTH_QUOTIENT_MODULE_SUBSET) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                  RING_IDEAL_IDEAL_GENERATED; FST_RING_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (quotient_module (ring_module r) (ideal_generated r {a:A}),
      module_on (quotient_module (ring_module r) j)
                (IMAGE (right_coset (ring_additive_group r) j)
                       (ideal_generated r {b})))`
  (fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_MODULE_LENGTH th]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(quotient_module (ring_module r) (j:A->bool))`;
    `SND(quotient_module (ring_module r) (j:A->bool))`;
    `right_coset (ring_additive_group r) j (b:A)`]
   ISOMORPHIC_MODULE_CYCLIC) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                 `j:A->bool`; `b:A`]
    MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`; `{b:A}`]
    MODULE_SPAN_QUOTIENT_MODULE) THEN
  REWRITE_TAC[GSYM ring_module; PAIR; GSYM module_on; MODULE_RING_MODULE;
              SUBMODULE_RING_MODULE; MODULE_SPAN_RING_MODULE; IMAGE_CLAUSES;
              RING_MODULE; FST_RING_MODULE] THEN
  ASM_SIMP_TAC[SING_SUBSET; RING_ADDITIVE_GROUP;
               MODULE_QUOTIENT_RING_MODULE] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP (MODULE_VAR_RULE SUBMODULE_IMP_SUBSET)) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING]);;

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
  MESON_TAC[MODULE_LENGTH_QUOTIENT_MODULE_MONO; MODULE_RING_MODULE;
            SUBMODULE_RING_MODULE]);;

let MODULE_LENGTH_QUOTIENT_RING_SUBSET_EQ = prove
 (`!(r:A ring) j k.
        ring_ideal r j /\ ring_ideal r k /\ j SUBSET k /\
        finite_length_module r (quotient_module (ring_module r) j) /\
        module_length r (quotient_module (ring_module r) k) =
        module_length r (quotient_module (ring_module r) j)
        ==> j = k`,
  MESON_TAC[MODULE_LENGTH_QUOTIENT_MODULE_MONO; MODULE_RING_MODULE;
            SUBMODULE_RING_MODULE]);;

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
(* the descending chain condition on [t,s] gives such a finite set:          *)
(* otherwise there are x0, x1, .. in s, each outside the span of t and the   *)
(* earlier ones, and the spans of t and the tails xn, x(n+1), .. descend     *)
(* strictly, as xn in the span of t and later elements would give a chain of *)
(* length N in the span of t and N - 1 elements.                             *)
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
        ==> t UNION f SUBSET group_carrier G /\
            module_span r (G:B group,e:A->B->B) (t UNION f) SUBSET s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]];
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
   `!n y:B. y IN (X:num->B->bool) n <=> ?j. j < n /\ y = ch(X j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; LT; IN_INSERT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num->bool. IMAGE (\j. (ch:(B->bool)->B) (X j)) k SUBSET s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(?d. (!n. submodule r (G:B group,e:A->B->B) (d n) /\
               t SUBSET d n /\ d n SUBSET s) /\
          (!n:num. d(SUC n) PSUBSET d n))` THEN
  REWRITE_TAC[] THEN
  EXISTS_TAC
   `\n:num. module_span r (G:B group,e:A->B->B)
             (t UNION IMAGE (\j. (ch:(B->bool)->B) (X j)) {j | n <= j})` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    TRANS_TAC SUBSET_TRANS
     `t UNION IMAGE (\j. (ch:(B->bool)->B) (X j)) {j | n:num <= j}` THEN
    REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(SET_RULE
   `u SUBSET v /\ (?x:B. x IN v /\ ~(x IN u)) ==> u PSUBSET v`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `k SUBSET l ==> u UNION IMAGE f k SUBSET u UNION IMAGE (f:num->B) l`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    EXISTS_TAC `(ch:(B->bool)->B) (X(n:num))`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_INC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `n:num` THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MODULE_SPAN_FINITARY)
    (ASSUME `module r (G:B group,e:A->B->B)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\j. (ch:(B->bool)->B) ((X:num->B->bool) j)`; `{j:num | SUC n <= j}`;
    `V DIFF (t:B->bool)`] FINITE_SUBSET_IMAGE_IMP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  SUBGOAL_THEN
   `V SUBSET t UNION IMAGE (\j. (ch:(B->bool)->B) (X j))
                           ({j | j < n + a + 1} DELETE n)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `J SUBSET {j | j < n + a + 1} DELETE n` MP_TAC THENL
     [REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `SUC n <= j /\ j <= a` MP_TAC THENL
       [ASM SET_TAC[]; ARITH_TAC];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`; `t:B->bool`;
    `s:B->bool`;
    `IMAGE (\j. (ch:(B->bool)->B) (X j)) ({j | j < n + a + 1} DELETE n)`]
   MODULE_MAXIMAL_IDEAL_SPAN_CHAIN) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i:num. module_span r (G:B group,e:A->B->B) (t UNION X i)`;
    `n + a + 1`]) THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> F`) THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`\j:num. (ch:(B->bool)->B) (X j)`;
                   `{j | j < n + a + 1} DELETE n`] CARD_IMAGE_LE) THEN
    SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; CARD_DELETE; CARD_NUMSEG_LT;
             IN_ELIM_THM; ARITH_RULE `n < n + a + 1`] THEN
    ARITH_TAC] THEN
  ASM_SIMP_TAC[submodule_chain; SUBMODULE_MODULE_SPAN] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `u SUBSET v /\ (?x:B. x IN v /\ ~(x IN u)) ==> u PSUBSET v`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
      EXISTS_TAC `(ch:(B->bool)->B) (X(i:num))`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_INC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC SUBSET_TRANS `t UNION (X:num->B->bool) i` THEN
    REWRITE_TAC[SUBSET_UNION] THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC(SET_RULE `u SUBSET w ==> g INTER u SUBSET (w:B->bool)`) THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET] THEN
    CONJ_TAC THEN X_GEN_TAC `y:B` THENL
     [DISCH_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC THEN
      ASM_SIMP_TAC[IN_UNION];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_CASES_TAC `j:num = n` THENL
       [ASM_MESON_TAC[MODULE_SPAN_MONO; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A module killed by a maximal ideal m is Noetherian iff it is Artinian iff *)
(* it has finite length: it is a module over the field r/m with the same     *)
(* submodules, and over a field Noetherian and Artinian modules are finitely *)
(* generated and finitely generated modules have finite length.              *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_IDEAL_FINITE_LENGTH = prove
 (`!r (M:B group#(A->B->B)) m.
        module r M /\ maximal_ideal r m /\
        (!a x. a IN m /\ x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M))
        ==> (noetherian_module r M <=> finite_length_module r M) /\
            (artinian_module r M <=> finite_length_module r M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`r:A ring`; `m:A->bool`; `M:B group#(A->B->B)`] (MODULE_VAR_RULE th)))
   [MODULE_LENGTH_QUOTIENT_RING_ACTION; ARTINIAN_MODULE_QUOTIENT_RING_ACTION;
    NOETHERIAN_MODULE_QUOTIENT_RING_ACTION; MODULE_QUOTIENT_RING_ACTION] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`FST M,quotient_ring_action (SND(M:B group#(A->B->B)))`,
           `N:B group#((A->bool)->B->B)`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) THEN
  MAP_EVERY (MP_TAC o ISPECL [`quotient_ring r (m:A->bool)`;
                              `N:B group#((A->bool)->B->B)`])
   [ARTINIAN_IMP_FINITELY_GENERATED_MODULE_FIELD;
    NOETHERIAN_IMP_FINITELY_GENERATED_MODULE;
    MODULE_LENGTH_EQ_DIMENSION; FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN CONV_TAC TAUT);;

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
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`]
    FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_LENGTH_RING_MODULE_FIELD;
               ARTINIAN_RING_MODULE]);;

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
    REWRITE_TAC[artinian_ring]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (ISPEC `\j:A#B->bool. IMAGE FST j,IMAGE SND j`
     (ONCE_REWRITE_RULE[SWAP_FORALL_THM] WF_MEASURE_GEN)) o
   MATCH_MP WF_LEX) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] WF_SUBSET) THEN
  REWRITE_TAC[RING_IDEAL_PROD_RING] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC(MATCH_MP RING_IDEAL_IMP_NONEMPTY th)
                        with Failure _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[IMAGE_FST_CROSS; IMAGE_SND_CROSS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PSUBSET]) THEN
  ASM_REWRITE_TAC[SUBSET_CROSS; CROSS_EQ; PSUBSET] THEN MESON_TAC[]);;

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
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`] ARTINIAN_RING_POW_STABLE) THEN
  ASM_REWRITE_TAC[ring_unit; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `a:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r x n:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_REGULAR_POW; RING_MUL_RID; RING_POW] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_ASSOC; RING_POW]);;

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
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier r /\ ~ring_unit r x} =
    {x | x IN ring_carrier r /\
         (f:A->B) x IN {y | y IN ring_carrier r' /\ ~ring_unit r' y}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q <=> r) ==> (~q <=> p /\ ~r)`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    EQ_TAC THENL [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; DISCH_TAC] THEN
    MATCH_MP_TAC ARTINIAN_RING_REGULAR_IMP_UNIT THEN
    ASM_REWRITE_TAC[ring_regular] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `x:A`]
      RING_ZERODIVISOR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IMP_REGULAR) THEN
    ASM_REWRITE_TAC[ring_regular] THEN MESON_TAC[];
    MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `r':B ring` THEN
    ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS]]);;

(* ------------------------------------------------------------------------- *)
(* In an Artinian ring every prime ideal is maximal, so the Jacobson radical *)
(* is the nilradical; there are only finitely many maximal ideals, and the   *)
(* nilradical is nilpotent. If r/j is Artinian, every prime ideal that       *)
(* contains j is maximal (ARTINIAN_QUOTIENT_RING_PRIME_IMP_MAXIMAL), and a   *)
(* power of the radical of j lies in j                                       *)
(* (ARTINIAN_QUOTIENT_RING_RADICAL_POW_SUBSET). In a local ring, an ideal j  *)
(* with Artinian quotient, such as a finite one, contains a power of any     *)
(* proper ideal i (IDEAL_POW_SUBSET_ARTINIAN_QUOTIENT,                       *)
(* IDEAL_POW_SUBSET_FINITE_QUOTIENT): the primes above j are maximal, so     *)
(* they contain i, and i lies in the radical of j. The product of the        *)
(* maximal ideals is the nilradical                                          *)
(* (ARTINIAN_RING_MAXIMAL_PRODUCT_NILRADICAL), so the product of their k-th  *)
(* powers is 0 for some k (ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO); if every     *)
(* maximal ideal m lies in m^2, the nilradical is 0                          *)
(* (ARTINIAN_RING_REDUCED_IDEMPOTENT_MAXIMAL).                               *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_RING_PRIME_IMP_MAXIMAL = prove
 (`!r p:A->bool. artinian_ring r /\ prime_ideal r p ==> maximal_ideal r p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[GSYM FIELD_QUOTIENT_RING] THEN
  MATCH_MP_TAC ARTINIAN_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[ARTINIAN_QUOTIENT_RING; INTEGRAL_DOMAIN_QUOTIENT_RING]);;

let ARTINIAN_QUOTIENT_RING_PRIME_IMP_MAXIMAL = prove
 (`!r j p:A->bool.
        ring_ideal r j /\ artinian_ring(quotient_ring r j) /\
        prime_ideal r p /\ j SUBSET p
        ==> maximal_ideal r p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[GSYM FIELD_QUOTIENT_RING] THEN
  MATCH_MP_TAC ARTINIAN_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `p:A->bool`]
    THIRD_RING_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_RING_ARTINIANNESS) THEN
  MATCH_MP_TAC ARTINIAN_QUOTIENT_RING THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET]);;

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
  REWRITE_TAC[EXISTS_IN_INSERT] THEN
  ASM_MESON_TAC[MAXIMAL_IDEAL_IMP_PSUBSET; PSUBSET; SUBSET_ANTISYM;
                maximal_ideal]);;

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
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
  SUBGOAL_THEN
   `!n:num. ideal_pow r (N:A->bool) (k + n) = ideal_pow r N k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_POW_ANTIMONO; LE_ADD; PSUBSET]; ALL_TAC] THEN
  ABBREV_TAC `J = ideal_pow r (N:A->bool) k` THEN
  SUBGOAL_THEN
   `ring_ideal r (J:A->bool) /\ J SUBSET ring_carrier r /\ J SUBSET N /\
    ideal_prod r J J = J`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET;
                  IDEAL_POW_ANTIMONO; IDEAL_POW_1; IDEAL_POW_ADD;
                  ARITH_RULE `1 <= k + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] o
    SPEC `{a | ring_ideal r a /\ ~(ideal_prod r a J = {ring_0 r:A})}` o
    GEN_REWRITE_RULE I [ARTINIAN_RING_EQ_MINIMAL]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `?x y:A. x IN a /\ y IN J /\ ~(ring_mul r x y = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ideal_prod r a J = {ring_0 r:A})` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    SIMP_TAC[SING_SUBSET; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_PROD] THEN
    MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `a = ideal_generated r {x:A}` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(t:A->bool) SUBSET s /\ ~(t PSUBSET s) ==> s = t`) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL; SING_SUBSET] THEN
    USE_THEN "min" MATCH_MP_TAC THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {x:A}`; `J:A->bool`;
                   `x:A`; `y:A`] RING_MUL_IN_IDEAL_PROD) THEN
    ASM_REWRITE_TAC[IN_SING; IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_prod r (ideal_generated r {x}) J = ideal_generated r {x:A}`
  MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(t:A->bool) SUBSET s /\ ~(t PSUBSET s) ==> t = s`) THEN
    ASM_SIMP_TAC[IDEAL_PROD_SUBSET_LEFT] THEN
    REMOVE_THEN "min" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD; GSYM IDEAL_PROD_ASSOC;
                 RING_IDEAL_IMP_SUBSET];
    ASM_SIMP_TAC[IDEAL_PROD_SCALE]] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o MATCH_MP (SET_RULE
   `s = t ==> !x:A. x IN t ==> x IN s`)) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (STRIP_ASSUME_TAC o GSYM)) THEN
  SUBGOAL_THEN `ring_nilpotent r (z:A)` MP_TAC THENL
   [UNDISCH_TAC `(z:A) IN J` THEN UNDISCH_TAC `(J:A->bool) SUBSET N` THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[RADICAL_0] THEN SET_TAC[];
    REWRITE_TAC[ring_nilpotent] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `!m:num. ring_mul r x (ring_pow r z m) = (x:A)`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_MUL_RID] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ASM_MESON_TAC[RING_MUL_RZERO; RING_MUL_LZERO]]);;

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
   [REWRITE_TAC[RADICAL_0] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `c:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_nilpotent]) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_NILPOTENT_QUOTIENT_RING];
      ASM_MESON_TAC[RING_NILPOTENT_QUOTIENT_RING; RING_IDEAL_RADICAL;
                    RING_IDEAL_IMP_SUBSET; SUBSET]];
    ASM_SIMP_TAC[IDEAL_POW_QUOTIENT_RING_IMAGE; RING_IDEAL_RADICAL;
                 QUOTIENT_RING_0]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `IMAGE (f:A->A->bool) s = {a} ==> !x. x IN s ==> f x = a`)) THEN
  REWRITE_TAC[SUBSET] THEN
  ASM_MESON_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW;
                RING_IDEAL_IMP_SUBSET; SUBSET]);;

let IDEAL_POW_SUBSET_ARTINIAN_QUOTIENT = prove
 (`!(r:A ring) i j.
        local_ring r /\ proper_ideal r i /\
        ring_ideal r j /\ artinian_ring(quotient_ring r j)
        ==> ?n. ideal_pow r i n SUBSET j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
    ARTINIAN_QUOTIENT_RING_RADICAL_POW_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) THEN
  MATCH_MP_TAC IDEAL_POW_MONO THEN
  ASM_SIMP_TAC[SUBSET; IN_RADICAL_PRIME_IDEALS] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PROPER_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `i:A->bool`]
    LOCAL_RING_PROPER_IDEAL_SUBSET_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIME_IMP_MAXIMAL THEN
  EXISTS_TAC `j:A->bool` THEN ASM_REWRITE_TAC[SUBSET]);;

let IDEAL_POW_SUBSET_FINITE_QUOTIENT = prove
 (`!(r:A ring) i j.
        local_ring r /\ proper_ideal r i /\
        ring_ideal r j /\ FINITE(ring_carrier(quotient_ring r j))
        ==> ?n. ideal_pow r i n SUBSET j`,
  MESON_TAC[IDEAL_POW_SUBSET_ARTINIAN_QUOTIENT; FINITE_IMP_ARTINIAN_RING]);;

let ARTINIAN_RING_MAXIMAL_PRODUCT_NILRADICAL = prove
 (`!r:A ring.
        artinian_ring r
        ==> ideal_product r {m | maximal_ideal r m} (\m. m) =
            radical r {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. m`] IDEAL_PRODUCT_COMAXIMAL) THEN
  ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM; pairwise;
               MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEALS_COMAXIMAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP ARTINIAN_RING_JACOBSON_RADICAL) THEN
  REWRITE_TAC[jacobson_radical; EXTENSION; IN_INTER; INTERS_GSPEC;
              IN_ELIM_THM]);;

let ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO = prove
 (`!r:A ring.
        artinian_ring r
        ==> ?k. ideal_product r {m | maximal_ideal r m} (\m. ideal_pow r m k) =
                {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  EXISTS_TAC `k:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. m`; `k:num`] IDEAL_PRODUCT_POW) THEN
  ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM;
               MAXIMAL_IMP_RING_IDEAL;
               ARTINIAN_RING_MAXIMAL_PRODUCT_NILRADICAL]);;

let ARTINIAN_RING_REDUCED_IDEMPOTENT_MAXIMAL = prove
 (`!r:A ring.
        artinian_ring r /\
        (!m. maximal_ideal r m ==> m SUBSET ideal_pow r m 2)
        ==> radical r {ring_0 r} = {ring_0 r}`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. maximal_ideal r m ==> !n. ideal_pow r (m:A->bool) (SUC n) = m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    SUBGOAL_THEN `ideal_prod r m m = (m:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      ASM_SIMP_TAC[IDEAL_PROD_SUBSET_LEFT; RING_IDEAL_IMP_SUBSET] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
      ASM_SIMP_TAC[num_CONV `2`; ideal_pow; IDEAL_POW_1];
      INDUCT_TAC THEN ASM_SIMP_TAC[GSYM ONE; IDEAL_POW_1] THEN
      ASM_REWRITE_TAC[ideal_pow]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    MATCH_MP ARTINIAN_RING_MAXIMAL_PRODUCT_NILRADICAL) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  SIMP_TAC[SING_SUBSET; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_PRODUCT] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC SUBSET_TRANS
   `ideal_product r {m:A->bool | maximal_ideal r m}
                  (\m. ideal_pow r m (SUC k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `(s:A->bool) = t ==> s SUBSET t`) THEN
    MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC IDEAL_PRODUCT_MONO THEN
    SIMP_TAC[IN_ELIM_THM; IDEAL_POW_SUC_SUBSET; MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* An Artinian ring is a finite product of Artinian local rings r/m^k, one   *)
(* for each maximal ideal m: for some k the ideals m^k, which are pairwise   *)
(* comaximal, have product 0 (ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO); then the  *)
(* Chinese remainder theorem applies, in the form                            *)
(* RING_ISOMORPHISM_PRODUCT_QUOTIENT_RING of ANT/ideal_arith.ml, which gives *)
(* the explicit map                                                          *)
(* x |-> RESTRICTION {m | maximal_ideal r m} (\m. ring_coset r (m^k) x)      *)
(* (ARTINIAN_RING_STRUCTURE), and r/m^k is local by                          *)
(* LOCAL_QUOTIENT_RING_MAXIMAL_RADICAL of Library/ringtheory.ml. The factors *)
(* of a finite product of local rings are determined by the ring up to       *)
(* isomorphism (PRODUCT_LOCAL_RINGS_ISOMORPHIC of Library/ringtheory.ml). A  *)
(* reduced Artinian ring is the product of its residue fields, by the        *)
(* explicit map                                                              *)
(* x |-> RESTRICTION {m | maximal_ideal r m} (\m. ring_coset r m x)          *)
(* (ARTINIAN_RING_REDUCED_PRODUCT_FIELDS).                                   *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_RING_STRUCTURE = prove
 (`!r:A ring.
        artinian_ring r
        ==> ?k. ~(k = 0) /\
                FINITE {m | maximal_ideal r m} /\
                ring_isomorphism
                 (r,product_ring {m | maximal_ideal r m}
                                 (\m. quotient_ring r (ideal_pow r m k)))
                 (\x. RESTRICTION {m | maximal_ideal r m}
                                  (\m. ring_coset r (ideal_pow r m k) x)) /\
                !m. maximal_ideal r m
                    ==> local_ring(quotient_ring r (ideal_pow r m k)) /\
                        artinian_ring(quotient_ring r (ideal_pow r m k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` (LABEL_TAC "zero") o
    MATCH_MP ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ARTINIAN_RING_FINITE_MAXIMAL) THEN
  EXISTS_TAC `SUC k` THEN
  ASM_SIMP_TAC[LOCAL_QUOTIENT_RING_MAXIMAL_RADICAL; RADICAL_PRIME_IDEAL_POW;
               MAXIMAL_IMP_PRIME_IDEAL; ARTINIAN_QUOTIENT_RING;
               RING_IDEAL_IDEAL_POW; NOT_SUC] THEN
  SUBGOAL_THEN
   `pairwise (\m m'. ring_setadd r (ideal_pow r m (SUC k))
                                   (ideal_pow r m' (SUC k)) = ring_carrier r)
             {m:A->bool | maximal_ideal r m}`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEALS_COMAXIMAL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_ISOMORPHISM_PRODUCT_QUOTIENT_RING THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. ideal_pow r m (SUC k)`]
    IDEAL_PRODUCT_COMAXIMAL) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REMOVE_THEN "zero" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC IDEAL_PRODUCT_MONO THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
    ASM_SIMP_TAC[MAXIMAL_IDEAL_IMP_SUBSET; ARITH_RULE `k <= SUC k`];
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT]]);;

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
   [SIMP_TAC[pairwise; IN_ELIM_THM; MAXIMAL_IDEALS_COMAXIMAL];
    UNDISCH_TAC `radical r {ring_0 r} = {ring_0 r:A}` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      ARTINIAN_RING_JACOBSON_RADICAL th)]) THEN
    REWRITE_TAC[jacobson_radical; EXTENSION; IN_INTER; IN_INTERS;
                IN_ELIM_THM; IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* A module that is killed by a finite product of powers of maximal ideals   *)
(* is Noetherian iff it is Artinian iff it has finite length                 *)
(* (MODULE_MAXIMAL_PRODUCT_FINITE_LENGTH). By induction on the product: if   *)
(* the product of a maximal ideal m and an ideal k kills M, then k kills the *)
(* submodule n of the elements that k annihilates and m kills M/n, so that   *)
(* under either chain condition n has finite length by the induction         *)
(* hypothesis and M/n by MODULE_MAXIMAL_IDEAL_FINITE_LENGTH. So if the zero  *)
(* ideal is a finite product of powers of maximal ideals, then r is          *)
(* Noetherian iff it is Artinian.                                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_PRODUCT_FINITE_LENGTH = prove
 (`!r s (f:K->A->bool) g (M:B group#(A->B->B)).
        FINITE s /\ (!i. i IN s ==> maximal_ideal r (f i)) /\ module r M /\
        (!a x. a IN ideal_product r s (\i. ideal_pow r (f i) (g i)) /\
               x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M))
        ==> (noetherian_module r M <=> finite_length_module r M) /\
            (artinian_module r M <=> finite_length_module r M)`,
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
     [REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN INDUCT_TAC THEN
      ASM_SIMP_TAC[ideal_pow; IDEAL_PROD_CARRIER_LEFT; GSYM IDEAL_PROD_ASSOC;
                   MAXIMAL_IDEAL_IMP_SUBSET; RING_IDEAL_IMP_SUBSET;
                   RING_IDEAL_IDEAL_POW; RING_IDEAL_IDEAL_PROD];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[IDEAL_PRODUCT_EMPTY; FORALL_IN_INSERT; IDEAL_PRODUCT_INSERT;
                 RING_IDEAL_IDEAL_POW; RING_IDEAL_IDEAL_PRODUCT]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:A->bool. !M:B group#(A->B->B).
        module r M /\
        (!a x. a IN j /\ x IN group_carrier(FST M)
               ==> SND M a x = group_id(FST M)) /\
        (noetherian_module r M \/ artinian_module r M)
        ==> finite_length_module r M`] induct) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`s:K->bool`; `f:K->A->bool`; `g:K->num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `M:B group#(A->B->B)`) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN]] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `trivial_group(FST(M:B group#(A->B->B)))`
      (fun th -> ASM_MESON_TAC[th; MODULE_LENGTH_TRIVIAL]) THEN
     REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
     ASM_MESON_TAC[RING_1; MODULE_1_SMUL_GEN]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:A->bool`; `k:A->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `M:B group#(A->B->B)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:A->bool`]
    (MODULE_VAR_RULE SUBMODULE_TORSION_BY_SET)) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
  ABBREV_TAC
   `n = {x | x IN group_carrier(FST M) /\
             !a:A. a IN k ==> SND M a x:B = group_id(FST M)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_length_module r (module_on (M:B group#(A->B->B)) n) /\
    finite_length_module r (quotient_module M n)`
   (fun th -> ASM_MESON_TAC[th; MODULE_LENGTH_SUBMODULE_QUOTIENT]) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MODULE_MODULE_ON] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `n subgroup_of FST(M:B group#(A->B->B))` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_VAR_RULE SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_ON; CONJUNCT2 SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      EXPAND_TAC "n" THEN SIMP_TAC[IN_ELIM_THM];
      ASM_MESON_TAC[ARTINIAN_MODULE_SUBMODULE; REWRITE_RULE[GSYM module_on]
                      (MODULE_VAR_RULE NOETHERIAN_MODULE_SUBMODULE)]];
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_module (M:B group#(A->B->B)) n`; `m:A->bool`]
     MODULE_MAXIMAL_IDEAL_FINITE_LENGTH) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      ASM_MESON_TAC[NOETHERIAN_QUOTIENT_MODULE;
                    ARTINIAN_QUOTIENT_MODULE]] THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MODULE_VAR_RULE QUOTIENT_MODULE_SMUL_TRIVIAL) THEN
    EXISTS_TAC `r:A ring` THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ k SUBSET ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET; RING_IDEAL_IMP_SUBSET];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "n" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `SND(M:B group#(A->B->B)) (ring_mul r a b) x` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_MUL_SMUL_GEN; RING_MUL_SYM];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_IN_IDEAL_PROD; MAXIMAL_IDEAL_IMP_SUBSET]]]);;

let NOETHERIAN_EQ_ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO = prove
 (`!r s (f:K->A->bool) g.
        FINITE s /\ (!i. i IN s ==> maximal_ideal r (f i)) /\
        ideal_product r s (\i. ideal_pow r (f i) (g i)) = {ring_0 r}
        ==> (noetherian_ring r <=> artinian_ring r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; `f:K->A->bool`; `g:K->num`;
                 `ring_module r:A group#(A->A->A)`]
    MODULE_MAXIMAL_PRODUCT_FINITE_LENGTH) THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; RING_MODULE; IN_SING; ring_module;
               RING_ADDITIVE_GROUP; RING_MUL_LZERO] THEN
  REWRITE_TAC[GSYM ring_module; NOETHERIAN_RING_MODULE;
              ARTINIAN_RING_MODULE] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Akizuki-Hopkins theorem: a ring is Artinian iff it is Noetherian and  *)
(* every prime ideal is maximal. In an Artinian ring the zero ideal is a     *)
(* product of powers of the maximal ideals                                   *)
(* (ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO above), and in a Noetherian ring it   *)
(* contains a product of prime ideals (NOETHERIAN_PRIME_PRODUCT_SUBSET of    *)
(* ANT/ideal_arith.ml), so both directions follow from the last section. So  *)
(* Artinian rings are Noetherian and of finite length as modules over        *)
(* themselves, a module over an Artinian ring has finite length iff it is    *)
(* finitely generated (FINITE_LENGTH_FINITELY_GENERATED_ARTINIAN) and is     *)
(* Noetherian iff it is Artinian                                             *)
(* (ARTINIAN_RING_NOETHERIAN_EQ_ARTINIAN_MODULE), and a product of rings is  *)
(* Artinian iff its factors are and all but finitely many of them are        *)
(* trivial. The quotient ring r/j is Artinian iff the r-module r/j has       *)
(* finite length, and for Noetherian r iff every prime containing j is       *)
(* maximal (ARTINIAN_QUOTIENT_RING_EQ_PRIMES_MAXIMAL); a finitely generated  *)
(* module over a Noetherian ring has finite length iff all its associated    *)
(* primes are maximal (FINITE_LENGTH_EQ_ASSOCIATED_PRIMES_MAXIMAL). Over a   *)
(* domain that is not a field, every module of finite length is torsion;     *)
(* over a principal ideal domain, r/(d) has finite length for every d that   *)
(* is not 0.                                                                 *)
(* ------------------------------------------------------------------------- *)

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
   [DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_ARTINIAN_RING THEN
    MATCH_MP_TAC TRIVIAL_IMP_FINITE_RING THEN
    REWRITE_TAC[TRIVIAL_PRODUCT_RING; NOT_IN_EMPTY];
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

let FINITE_LENGTH_FINITELY_GENERATED_ARTINIAN = prove
 (`!r (M:B group#(A->B->B)).
        artinian_ring r /\ module r M
        ==> (finite_length_module r M <=> finitely_generated_module r M)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN;
                  NOETHERIAN_IMP_FINITELY_GENERATED_MODULE];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE_NUMSEG) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:(num->A)->B`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (1..n)`;
                 `M:B group#(A->B->B)`; `f:(num->A)->B`]
    MODULE_LENGTH_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_LENGTH_FREE_MODULE; FINITE_NUMSEG;
               GSYM ARTINIAN_RING_EQ_FINITE_LENGTH]);;

let ARTINIAN_RING_NOETHERIAN_EQ_ARTINIAN_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        artinian_ring r /\ module r M
        ==> (noetherian_module r M <=> artinian_module r M)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_MAXIMAL_PRODUCT_ZERO) THEN
  MP_TAC(ISPECL [`r:A ring`; `{m:A->bool | maximal_ideal r m}`;
                 `\m:A->bool. m`; `\m:A->bool. (k:num)`;
                 `M:B group#(A->B->B)`]
    MODULE_MAXIMAL_PRODUCT_FINITE_LENGTH) THEN
  ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM; IN_SING] THEN
  ASM_MESON_TAC[MODULE_0_SMUL_GEN]);;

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

let ARTINIAN_QUOTIENT_RING_EQ_PRIMES_MAXIMAL = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> (artinian_ring(quotient_ring r j) <=>
             !p. prime_ideal r p /\ j SUBSET p ==> maximal_ideal r p)`,
  MESON_TAC[ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL;
            ARTINIAN_QUOTIENT_RING_PRIME_IMP_MAXIMAL]);;

let FINITE_LENGTH_EQ_ASSOCIATED_PRIMES_MAXIMAL = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> (finite_length_module r M <=>
             !p. p IN module_associated_primes r M ==> maximal_ideal r p)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN STRIP_TAC THEN
    MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIME_IMP_MAXIMAL THEN
    EXISTS_TAC `p:A->bool` THEN
    ASM_SIMP_TAC[SUBSET_REFL; PRIME_IMP_RING_IDEAL;
                 ARTINIAN_QUOTIENT_RING_EQ_FINITE_LENGTH] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
      (MODULE_VAR_RULE ISOMORPHIC_MODULE_CYCLIC)) THEN
    ASM_REWRITE_TAC[GSYM module_on] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o MATCH_MP ISOMORPHIC_MODULE_LENGTH) THEN
    ASM_MESON_TAC[MODULE_LENGTH_SUBMODULE_QUOTIENT; SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r (module_annihilator r (M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `artinian_ring
     (quotient_ring r (module_annihilator r (M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `module_annihilator r (M:B group#(A->B->B))`;
                   `p:A->bool`] MINIMAL_PRIME_OVER_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `maximal_ideal r (q:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED];
      ASM_MESON_TAC[maximal_ideal; prime_ideal; PSUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN module_annihilator r (M:B group#(A->B->B)) /\
          x IN group_carrier(FST M)
          ==> SND M a x = group_id(FST M)`
  ASSUME_TAC THENL [SIMP_TAC[module_annihilator; IN_ELIM_THM]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`r:A ring`; `module_annihilator r (M:B group#(A->B->B))`;
     `M:B group#(A->B->B)`] (MODULE_VAR_RULE th)))
   [MODULE_LENGTH_QUOTIENT_RING_ACTION;
    NOETHERIAN_MODULE_QUOTIENT_RING_ACTION; MODULE_QUOTIENT_RING_ACTION] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[FINITE_LENGTH_FINITELY_GENERATED_ARTINIAN;
                NOETHERIAN_IMP_FINITELY_GENERATED_MODULE;
                NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]);;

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
    MODULE_LENGTH_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_monomorphism; module_homomorphism;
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
    SIMP_TAC[]]);;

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
