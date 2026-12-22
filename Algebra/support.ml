(* ========================================================================= *)
(* The support of a module (Atiyah-Macdonald, Introduction to Commutative    *)
(* Algebra).                                                                 *)
(*                                                                           *)
(*   module_support r M   the set of the prime ideals p of r at which the    *)
(*                        localization of M is not trivial                   *)
(*                                                                           *)
(* The localization at p is module_localization r (ring_carrier r DIFF p) M, *)
(* the module of fractions of Algebra/localization.ml.                       *)
(*                                                                           *)
(* Main results: a prime is in the support if and only if it contains the    *)
(* annihilator of an element of M (IN_MODULE_SUPPORT_ELEMENT_ANNIHILATOR);   *)
(* the support of a finitely generated module is the set of the primes that  *)
(* contain its annihilator (MODULE_SUPPORT_ANNIHILATOR); in a short exact    *)
(* sequence the support of the middle term is the union of the other two     *)
(* (MODULE_SUPPORT_SHORT_EXACT_SEQUENCE); for finitely generated modules the *)
(* support of a tensor product is the intersection of the supports           *)
(* (MODULE_SUPPORT_TENSOR), and the support of M/jM consists of the primes   *)
(* of the support of M that contain j.                                       *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* The support of a module, Supp M = {p prime | M_p <> 0}; it is empty only  *)
(* for M = 0. A prime is in it iff it contains the annihilator of some       *)
(* element of M, so the support contains every prime above one of its        *)
(* members, and it lies in V(Ann M), the set of the primes that contain the  *)
(* annihilator of M. For finitely generated M it is V(Ann M), since          *)
(* S^-1 M = 0 iff some element of s kills M; so the support of r/j is V(j).  *)
(* ------------------------------------------------------------------------- *)

let module_support = new_definition
 `module_support (r:A ring) (M:B group#(A->B->B)) =
        {p | prime_ideal r p /\
             ~trivial_group(FST(module_localization r
                                 (ring_carrier r DIFF p) M))}`;;

let IN_MODULE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN module_support r M <=>
        prime_ideal r p /\
        ~trivial_group(FST(module_localization r (ring_carrier r DIFF p) M))`,
  REWRITE_TAC[module_support; IN_ELIM_THM]);;

let MODULE_SUPPORT_EQ_EMPTY = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> (module_support r M = {} <=> trivial_group(FST M))`,
  SIMP_TAC[MODULE_TRIVIAL_LOCALIZATIONS_PRIME; EXTENSION; NOT_IN_EMPTY;
           IN_MODULE_SUPPORT] THEN
  MESON_TAC[]);;

let IN_MODULE_SUPPORT_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) p.
        module r M
        ==> (p IN module_support r M <=>
             prime_ideal r p /\
             ?x. x IN group_carrier(FST M) /\
                 module_element_annihilator r M x SUBSET p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MODULE_SUPPORT] THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP;
              module_element_annihilator; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` MP_TAC) THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(w = group_id(FST(module_localization r (ring_carrier r DIFF p)
                           (M:B group#(A->B->B)))))` THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN REWRITE_TAC[IN_DIFF] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `module_fractionate r (ring_carrier r DIFF p)
                  (M:B group#(A->B->B)) x` THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; MODULE_FRACTIONATE_EQ_0] THEN
    REWRITE_TAC[IN_DIFF] THEN ASM_MESON_TAC[]]);;

let MODULE_SUPPORT_UPWARD_CLOSED = prove
 (`!r (M:B group#(A->B->B)) p q.
        module r M /\ p IN module_support r M /\
        prime_ideal r q /\ p SUBSET q
        ==> q IN module_support r M`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[IN_MODULE_SUPPORT_ELEMENT_ANNIHILATOR] THEN
  MESON_TAC[SUBSET_TRANS]);;

let MODULE_SUPPORT_SUBSET_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_support r M SUBSET
            {p | prime_ideal r p /\ module_annihilator r M SUBSET p}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_MODULE_SUPPORT; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~trivial_group(FST(module_localization r (ring_carrier r DIFF p)
                       (M:B group#(A->B->B))))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC TRIVIAL_MODULE_LOCALIZATION THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; IN_DIFF] THEN
  UNDISCH_TAC `(a:A) IN module_annihilator r (M:B group#(A->B->B))` THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MODULE_SUPPORT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M
        ==> module_support r M =
            {p | prime_ideal r p /\ module_annihilator r M SUBSET p}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULE_SUPPORT; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TRIVIAL_MODULE_LOCALIZATION_EQ; RING_MULTSYS_NONPRIME] THEN
  REWRITE_TAC[SUBSET; IN_DIFF; NOT_EXISTS_THM] THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_SUPPORT_QUOTIENT_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module_support r (quotient_module (ring_module r) j) =
            {p | prime_ideal r p /\ j SUBSET p}`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SUPPORT_ANNIHILATOR o
    lhand o snd) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE;
               MODULE_ANNIHILATOR_QUOTIENT_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                  FINITELY_GENERATED_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The support along homomorphisms. For a short exact sequence the support   *)
(* of the middle term is the union of the other two; the support of an       *)
(* epimorphic image of M, and of a module that embeds in M, is contained in  *)
(* the support of M, and isomorphic modules have the same support.           *)
(* ------------------------------------------------------------------------- *)

let MODULE_SUPPORT_SHORT_EXACT_SEQUENCE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_support r M2 =
            module_support r M1 UNION module_support r M3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_carrier r DIFF p:A->bool`; `M1:B group#(A->B->B)`;
    `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `u:B->C`; `v:C->D`]
   SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION) THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_TRIVIALITY) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT);;

let MODULE_SUPPORT_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f
        ==> module_support r N SUBSET module_support r M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_localization r (ring_carrier r DIFF p):(A#A->bool)ring`;
    `module_localization r (ring_carrier r DIFF p) (M:B group#(A->B->B))`;
    `module_localization r (ring_carrier r DIFF p) (N:C group#(A->C->C))`;
    `module_localization_map r (ring_carrier r DIFF p)
      (M:B group#(A->B->B),N:C group#(A->C->C)) f`]
   TRIVIAL_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP;
               RING_MULTSYS_NONPRIME]);;

let MODULE_SUPPORT_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_monomorphism r (M,N) f
        ==> module_support r M SUBSET module_support r N`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUBSET; IN_MODULE_SUPPORT_ELEMENT_ANNIHILATOR] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(f:B->C) x` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [module_homomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o check (fun th ->
    concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[module_element_annihilator; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (free_in `p:A->bool` o concl)) THEN
  ASM_REWRITE_TAC[module_element_annihilator; IN_ELIM_THM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN
  ASM_MESON_TAC[group_homomorphism]);;

let ISOMORPHIC_MODULE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,N)
        ==> module_support r M = module_support r N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_SUPPORT_EPIMORPHIC_IMAGE THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `isomorphic_module r (N:C group#(A->C->C),M:B group#(A->B->B))`
    MP_TAC THENL [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM]; ALL_TAC];
    UNDISCH_TAC
     `isomorphic_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_EPIMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The support of a tensor product lies in the intersection of the supports, *)
(* and is equal to it for finitely generated modules, since over a local     *)
(* ring a tensor product of nonzero finitely generated modules is nonzero    *)
(* (TENSOR_MODULE_NONTRIVIAL_LOCAL_RING of Algebra/tensor.ml). So for        *)
(* finitely generated M the support of M/jM = r/j (x) M is the intersection  *)
(* of Supp M with V(j).                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_SUPPORT_TENSOR_SUBSET = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_support r (tensor_module r (M,N)) SUBSET
            module_support r M INTER module_support r N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    ISOMORPHIC_LOCALIZATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> r) /\ (q ==> r) ==> ~r ==> ~p /\ ~q`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC TENSOR_MODULE_TRIVIAL_LEFT;
    MATCH_MP_TAC TENSOR_MODULE_TRIVIAL_RIGHT] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_SUPPORT_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N
        ==> module_support r (tensor_module r (M,N)) =
            module_support r M INTER module_support r N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_TENSOR_SUBSET] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    ISOMORPHIC_LOCALIZATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  MATCH_MP_TAC TENSOR_MODULE_NONTRIVIAL_LOCAL_RING THEN
  ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               FINITELY_GENERATED_MODULE_LOCALIZATION]);;

let MODULE_SUPPORT_QUOTIENT_IDEAL_PRODUCT = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ finitely_generated_module r M /\ ring_ideal r j
        ==> module_support r
             (quotient_module M
               (module_ideal_product r M j (group_carrier(FST M)))) =
            {p | p IN module_support r M /\ j SUBSET p}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (quotient_module (ring_module r) j,
                      (G:B group,e:A->B->B))`;
    `quotient_module (G:B group,e:A->B->B)
      (module_ideal_product r (G,e) j (group_carrier G))`]
   ISOMORPHIC_MODULE_SUPPORT) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_QUOTIENT_MODULE;
               SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_TENSOR; MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE;
               MODULE_SUPPORT_QUOTIENT_RING] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_MODULE_SUPPORT] THEN MESON_TAC[]);;
