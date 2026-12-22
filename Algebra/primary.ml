(* ========================================================================= *)
(* Associated primes and primary decomposition of modules (Atiyah-Macdonald, *)
(* Introduction to Commutative Algebra; Eisenbud, Commutative Algebra with a *)
(* View Toward Algebraic Geometry).                                          *)
(*                                                                           *)
(*   module_associated_primes r M  the set Ass M of the prime ideals that    *)
(*                                 are annihilators of elements of M         *)
(*   primary_ideal r q             <=> q is a proper ideal, and x y IN q     *)
(*                                     with x not in q puts y in radical r q *)
(*   primary_submodule r M q       <=> q is a proper submodule, and a x IN q *)
(*                                     with x not in q puts a power of a in  *)
(*                                     the annihilator of M/q                *)
(*   irreducible_submodule r M q   <=> q is a proper submodule and not the   *)
(*                                     intersection of two larger ones       *)
(*                                                                           *)
(* The colon ideal (q : M) of a submodule q is written                       *)
(* module_annihilator r (quotient_module M q); for a primary submodule q its *)
(* radical is the prime that belongs to q.                                   *)
(*                                                                           *)
(* Main results: over a Noetherian ring Ass M is nonempty for M <> 0, its    *)
(* union is the set of the zero divisors on M, and for finitely generated M  *)
(* it is finite (FINITE_MODULE_ASSOCIATED_PRIMES) and contains the minimal   *)
(* primes of the support. Every proper submodule of a Noetherian module is a *)
(* finite intersection of primary submodules, which can be taken minimal     *)
(* (NOETHERIAN_MODULE_MINIMAL_PRIMARY_DECOMPOSITION); over a Noetherian ring *)
(* the primes of such a decomposition of n are the associated primes of M/n  *)
(* (MODULE_ASSOCIATED_PRIMES_PRIMARY_DECOMPOSITION), and the components at   *)
(* the isolated primes are determined by n.                                  *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/support.ml";;

(* ------------------------------------------------------------------------- *)
(* The associated primes of a module: the prime ideals that are annihilators *)
(* of elements (Matsumura, Commutative Ring Theory). Each of them contains   *)
(* the annihilator of the module.                                            *)
(* ------------------------------------------------------------------------- *)

let module_associated_primes = new_definition
 `module_associated_primes (r:A ring) (M:B group#(A->B->B)) =
        {p | prime_ideal r p /\
             ?x. x IN group_carrier(FST M) /\
                 module_element_annihilator r M x = p}`;;

let IN_MODULE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN module_associated_primes r M <=>
        prime_ideal r p /\
        ?x. x IN group_carrier(FST M) /\ module_element_annihilator r M x = p`,
  REWRITE_TAC[module_associated_primes; IN_ELIM_THM]);;

let MODULE_ANNIHILATOR_SUBSET_MODULE_ASSOCIATED_PRIME = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN module_associated_primes r M ==> module_annihilator r M SUBSET p`,
  REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[module_annihilator; SUBSET; IN_ELIM_THM;
              IN_MODULE_ELEMENT_ANNIHILATOR] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A maximal annihilator of a nonzero element is prime, so over a Noetherian *)
(* ring Ass M is nonempty for M <> 0, and its union is the set of zero       *)
(* divisors on M.                                                            *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_MAXIMAL_MODULE_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
        (!y. y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
             module_element_annihilator r M x SUBSET
             module_element_annihilator r M y
             ==> module_element_annihilator r M y =
                 module_element_annihilator r M x)
        ==> prime_ideal r (module_element_annihilator r M x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal r (module_element_annihilator r (M:B group#(A->B->B)) x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; RING_1] THEN
    ASM_SIMP_TAC[MODULE_1_SMUL_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(b:A) IN module_element_annihilator r M (x:B)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_element_annihilator r M (SND M b x) =
    {c | c IN ring_carrier r /\
         ring_mul r c b IN
         module_element_annihilator r (M:B group#(A->B->B)) x}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ELEMENT_ANNIHILATOR_SMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SND (M:B group#(A->B->B)) b x`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_SMUL_GEN];
      UNDISCH_TAC `~((b:A) IN module_element_annihilator r M (x:B))` THEN
      ASM_REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MODULE_ELEMENT_ANNIHILATOR_SUBSET; SUBSET];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let MODULE_ASSOCIATED_PRIME_EXISTS = prove
 (`!r (M:B group#(A->B->B)) x.
        noetherian_ring r /\ module r M /\
        x IN group_carrier(FST M) /\ ~(x = group_id(FST M))
        ==> ?p. p IN module_associated_primes r M /\
                module_element_annihilator r M x SUBSET p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{module_element_annihilator r (M:B group#(A->B->B)) y | y |
     y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
     module_element_annihilator r M x SUBSET
     module_element_annihilator r M y}` o
   GEN_REWRITE_RULE I [NOETHERIAN_RING_EQ_MAXIMAL]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `module_element_annihilator r (M:B group#(A->B->B)) x` THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `module_element_annihilator r (M:B group#(A->B->B)) y` THEN
  ASM_REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC PRIME_IDEAL_MAXIMAL_MODULE_ELEMENT_ANNIHILATOR THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ASM SET_TAC[]]);;

let MODULE_ASSOCIATED_PRIMES_EQ_EMPTY = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> (module_associated_primes r M = {} <=> trivial_group(FST M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING; NOT_FORALL_THM;
                NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
      MODULE_ASSOCIATED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[NOT_IN_EMPTY; IN_MODULE_ASSOCIATED_PRIMES] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_MESON_TAC[MODULE_ELEMENT_ANNIHILATOR_PRIME_NONZERO; IN_SING]]);;

let UNIONS_MODULE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> UNIONS(module_associated_primes r M) =
            {a | a IN ring_carrier r /\
                 ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                     SND M a x = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) MP_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:B` THEN
    ASM_MESON_TAC[MODULE_ELEMENT_ANNIHILATOR_PRIME_NONZERO];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
      MODULE_ASSOCIATED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR]]);;

(* ------------------------------------------------------------------------- *)
(* Associated primes along monomorphisms and short exact sequences: if       *)
(* 0 -> M1 -> M2 -> M3 -> 0 is exact, then Ass M1 lies in Ass M2 and Ass M2  *)
(* in the union of Ass M1 and Ass M3; the associated primes of a product     *)
(* M x N are those of M and those of N, and Ass(r/p) = {p} for a prime p.    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASSOCIATED_PRIMES_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_monomorphism r (M,N) f
        ==> module_associated_primes r M SUBSET module_associated_primes r N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_MODULE_ASSOCIATED_PRIMES] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `(f:B->C) x` THEN
  ASM_SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_MONOMORPHISM] THEN
  UNDISCH_TAC
   `module_monomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f` THEN
  REWRITE_TAC[module_monomorphism; module_homomorphism;
              group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_MODULE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> module_associated_primes r M = module_associated_primes r N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->C`
   (X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [module_homomorphism] th))) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M:B group#(A->B->B)))
         ==> module_element_annihilator r (N:C group#(A->C->C)) (f x) =
             module_element_annihilator r M x) /\
    (!y. y IN group_carrier(FST(N:C group#(A->C->C)))
         ==> module_element_annihilator r (M:B group#(A->B->B)) (g y) =
             module_element_annihilator r N y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_MODULE_ELEMENT_ANNIHILATOR] THEN
    ASM_MESON_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN ASM_MESON_TAC[]]);;

(* The case distinction for the exact sequence: an element y of M whose      *)
(* annihilator is prime shares it with an element of the submodule n, or     *)
(* else it is the conductor of y into n, the annihilator of the coset of y   *)
(* in M/n.                                                                   *)
let MODULE_ASSOCIATED_PRIME_SUBMODULE_CASES = prove
 (`!r (M:B group#(A->B->B)) n y.
        module r M /\ submodule r M n /\ y IN group_carrier(FST M) /\
        prime_ideal r (module_element_annihilator r M y)
        ==> (?z. z IN n /\
                 module_element_annihilator r M z =
                 module_element_annihilator r M y) \/
            {a | a IN ring_carrier r /\ SND M a y IN n} =
            module_element_annihilator r M y`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `y:B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `?c. c IN ring_carrier r /\ (e:A->B->B) c y IN n /\ ~(e c y = group_id G)`
  THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(e:A->B->B) c y` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `c:A`; `y:B`]
      MODULE_ELEMENT_ANNIHILATOR_SMUL_PRIME) THEN
    ASM_REWRITE_TAC[FST; SND; IN_MODULE_ELEMENT_ANNIHILATOR];
    DISJ2_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[]]);;

let MODULE_ASSOCIATED_PRIMES_SHORT_EXACT_SEQUENCE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_associated_primes r M1 SUBSET
            module_associated_primes r M2 /\
            module_associated_primes r M2 SUBSET
            module_associated_primes r M1 UNION module_associated_primes r M3`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `u:B->C`; `v:C->D`] THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ASSOCIATED_PRIMES_MONOMORPHISM THEN
    EXISTS_TAC `u:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_MODULE_ASSOCIATED_PRIMES; FST; SND] THEN
  X_GEN_TAC `q:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G2:C group,e2:A->C->C)`;
                 `group_kernel (G2,G3) (v:C->D)`; `y:C`]
    MODULE_ASSOCIATED_PRIME_SUBMODULE_CASES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC `e3:A->D->D` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN UNDISCH_TAC `(z:C) IN group_kernel (G2,G3) (v:C->D)` THEN
    UNDISCH_TAC
     `group_image (G1,G2) (u:B->C) = group_kernel (G2,G3) (v:C->D)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULE_ELEMENT_ANNIHILATOR_MONOMORPHISM THEN
    ASM_REWRITE_TAC[FST];
    DISJ2_TAC THEN EXISTS_TAC `(v:C->D) y` THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                  SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_kernel] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
      REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; IN_ELIM_THM; FST; SND] THEN
      ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
      MODULE_ASM_SIMP_TAC[]]]);;

let MODULE_ASSOCIATED_PRIMES_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_associated_primes r (prod_module M N) =
            module_associated_primes r M UNION module_associated_primes r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. module_element_annihilator r (prod_module (G,e) (H,f)) (x,y) =
          module_element_annihilator r (G:B group,e:A->B->B) x INTER
          module_element_annihilator r (H:C group,f:A->C->C) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_MODULE_ELEMENT_ANNIHILATOR;
                prod_module; PROD_GROUP; FST; SND; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_UNION; IN_MODULE_ASSOCIATED_PRIMES] THEN
  REWRITE_TAC[prod_module; PROD_GROUP; FST; EXISTS_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[GSYM PROD_MODULE_PAIR] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`;
                   `{module_element_annihilator r (G:B group,e:A->B->B) x,
                     module_element_annihilator r (H:C group,f:A->C->C) y}`]
      INTERS_SUBSET_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
                 INTERS_2; RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR; FST;
                 SUBSET_REFL] THEN
    REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN
    UNDISCH_TAC
     `module_element_annihilator r (G:B group,e:A->B->B) x INTER
      module_element_annihilator r (H:C group,f:A->C->C) y = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `x:B`;
      DISJ2_TAC THEN EXISTS_TAC `y:C`] THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN SET_TAC[];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `group_id H:C`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:C`]] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`]
      MODULE_ELEMENT_ANNIHILATOR_ID) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      MODULE_ELEMENT_ANNIHILATOR_ID) THEN
    ASM_REWRITE_TAC[FST] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`;
             SET_RULE `(t:A->bool) SUBSET s ==> s INTER t = t`;
             MODULE_ELEMENT_ANNIHILATOR_SUBSET]]);;

let MODULE_ASSOCIATED_PRIMES_QUOTIENT_RING_PRIME = prove
 (`!r p:A->bool.
        prime_ideal r p
        ==> module_associated_primes r (quotient_module (ring_module r) p) =
            {p}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  ASM_REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES; IN_SING; EXISTS_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier r
        ==> {a | a IN ring_carrier r /\ ring_mul r a b IN p} =
            if b IN p then ring_carrier r else (p:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THENL
     [ASM_SMT_TAC[IN_RING_IDEAL_LMUL];
      ASM_SMT_TAC[prime_ideal; IN_RING_IDEAL_RMUL; PRIME_IDEAL_IMP_SUBSET;
                    SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r IN (p:A->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `prime_ideal r (q:A->bool)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_RING] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Ass M is finite for finitely generated M over a Noetherian ring, by a     *)
(* filtration argument. So an ideal that consists of zero divisors on M      *)
(* annihilates a nonzero element of M.                                       *)
(* ------------------------------------------------------------------------- *)

(* The step of the filtration: if the conductor of x into the submodule n is *)
(* a prime p, the span of x and n has no prime annihilators of elements but  *)
(* p and those of the elements of n.                                         *)
let MODULE_ASSOCIATED_PRIMES_SPAN_INSERT = prove
 (`!r (M:B group#(A->B->B)) n x p y.
        module r M /\ submodule r M n /\ x IN group_carrier(FST M) /\
        prime_ideal r p /\ {a | a IN ring_carrier r /\ SND M a x IN n} = p /\
        y IN module_span r M (x INSERT n) /\
        prime_ideal r (module_element_annihilator r M y)
        ==> module_element_annihilator r M y = p \/
            ?z. z IN n /\
                module_element_annihilator r M z =
                module_element_annihilator r M y`,
  let lemma = prove
   (`!G n g h:B.
        n subgroup_of G /\ g IN group_carrier G /\ h IN n
        ==> (group_mul G g h IN n <=> g IN n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(h:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `g = group_div G (group_mul G g h) (h:B)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_RINV; GROUP_MUL_RID];
      ASM_SIMP_TAC[IN_SUBGROUP_DIV]]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`; `p:A->bool`;
    `y:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `y:B`]
    MODULE_ASSOCIATED_PRIME_SUBMODULE_CASES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> r \/ q ==> p \/ r`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> ((e:A->B->B) a y IN n <=> ring_mul r a c IN p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) a w IN n` ASSUME_TAC THENL
     [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
    UNDISCH_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n} = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[lemma; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_element_annihilator r (G:B group,e:A->B->B) y =
    {a | a IN ring_carrier r /\ ring_mul r a c IN p}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `prime_ideal r (module_element_annihilator r (G:B group,e:A->B->B) y)` THEN
  ASM_SIMP_TAC[PRIME_IDEAL_COLON_SING] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL]);;

let FINITE_MODULE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> FINITE(module_associated_primes r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,e:A->B->B)` MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{n | submodule r (G:B group,e:A->B->B) n /\
         FINITE {p | prime_ideal r p /\
                     ?x. x IN n /\
                         module_element_annihilator r (G,e) x = p}}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `{group_id G:B}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{ring_carrier r:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      MODULE_ELEMENT_ANNIHILATOR_ID) THEN
    ASM_REWRITE_TAC[FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:B->bool` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `n = group_carrier(G:B group)` ASSUME_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `FINITE {p | prime_ideal r p /\
                  ?x:B. x IN n /\
                        module_element_annihilator r (G:B group,e:A->B->B) x =
                        p}` THEN
    ASM_REWRITE_TAC[module_associated_primes; FST]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN n)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) n`;
                 `right_coset G n (x:B)`] MODULE_ASSOCIATED_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_ID;
                 RIGHT_COSET_EQ_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)) (K ALL_TAC)) THEN
  SUBGOAL_THEN `?x1:B. x1 IN group_carrier G /\ c = right_coset G n x1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:B->bool) IN
      group_carrier(FST(quotient_module (G:B group,e:A->B->B) n))` THEN
    REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x1:B`]
    MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `~((x1:B) IN n)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 r IN (p:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
      MODULE_ASM_SIMP_TAC[];
      ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `module_span r (G:B group,e:A->B->B) (x1 INSERT n)`) THEN
  REWRITE_TAC[TAUT `((p ==> ~q) ==> F) <=> p /\ q`] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(p:A->bool) INSERT
      {q | prime_ideal r q /\
           ?z:B. z IN n /\
                 module_element_annihilator r (G:B group,e:A->B->B) z =
                 q}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN X_GEN_TAC `q:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x1:B`;
                   `p:A->bool`; `y:B`]
                  MODULE_ASSOCIATED_PRIMES_SPAN_INSERT) THEN
    ASM_REWRITE_TAC[FST; SND];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x1:B) INSERT n`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]]]);;

let ZERO_DIVISOR_IDEAL_ANNIHILATES = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        ring_ideal r j /\
        (!a. a IN j
             ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                     SND M a x = group_id(FST M))
        ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                !a. a IN j ==> SND M a x = group_id(FST M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `module_associated_primes r (M:B group#(A->B->B))`]
    PRIME_AVOIDANCE) THEN
  ASM_SIMP_TAC[FINITE_MODULE_ASSOCIATED_PRIMES;
               UNIONS_MODULE_ASSOCIATED_PRIMES] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[IN_MODULE_ASSOCIATED_PRIMES];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ELEMENT_ANNIHILATOR_PRIME_NONZERO THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `(j:A->bool) SUBSET p` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[SUBSET; IN_MODULE_ELEMENT_ANNIHILATOR]]);;

(* ------------------------------------------------------------------------- *)
(* Associated primes and the support. Every associated prime is in the       *)
(* support. Over a Noetherian ring the associated primes of S^-1 M are the   *)
(* extensions of the associated primes of M that do not meet s, and the      *)
(* minimal primes of the support are associated. So for finitely generated M *)
(* the primes minimal over the annihilator of M are associated and the       *)
(* support is the set of the primes that contain an associated prime; and    *)
(* only finitely many primes are minimal over an ideal of a Noetherian ring. *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASSOCIATED_PRIMES_SUBSET_SUPPORT = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> module_associated_primes r M SUBSET module_support r M`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_MODULE_ASSOCIATED_PRIMES; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING; NOT_FORALL_THM;
              NOT_IMP] THEN
  EXISTS_TAC `module_fractionate r
               (ring_carrier r DIFF module_element_annihilator r M x)
               (M:B group#(A->B->B)) x` THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; MODULE_FRACTIONATE_EQ_0] THEN
  REWRITE_TAC[IN_DIFF; IN_MODULE_ELEMENT_ANNIHILATOR] THEN MESON_TAC[]);;

let MODULE_ASSOCIATED_PRIMES_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        noetherian_ring r /\ ring_multsys r s /\ module r M
        ==> module_associated_primes (ring_localization r s)
                              (module_localization r s M) =
            IMAGE (\p. {ring_localequiv r s (a,b) | a,b | a IN p /\ b IN s})
                  {p | p IN module_associated_primes r M /\ p INTER s = {}}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_1_IN_MULTSYS]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                IN_MODULE_ASSOCIATED_PRIMES] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
    ASM_SIMP_TAC[PRIME_IDEAL_LOCALIZATION_EXTENSION] THEN
    EXISTS_TAC `module_fractionate r s (G:B group,e:A->B->B) x` THEN
    ASM_SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_FRACTIONATE; FST;
                 MODULE_FRACTIONATE_IN_CARRIER]] THEN
  REWRITE_TAC[SUBSET; IN_MODULE_ASSOCIATED_PRIMES; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `P:(A#A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:B#A->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `P:(A#A->bool)->bool`]
    PRIME_IDEAL_LOCALIZATION_CONTRACTION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q = {a:A | a IN ring_carrier r /\ ring_fractionate r s a IN P}` THEN
  STRIP_TAC THEN EXISTS_TAC `q:A->bool` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `w IN group_carrier
          (FST(module_localization r s (G:B group,e:A->B->B)))` THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!a. a IN q <=>
        a IN ring_carrier r /\
        ?u. u IN s /\ (e:A->B->B) u (e a x) = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN EXPAND_TAC "q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_element_annihilator (ring_localization r s)
       (module_localization r s (G:B group,e:A->B->B)) w = P` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
      MODULE_LOCALIZATION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[ring_fractionate; RING_LOCALEQUIV_IN_CARRIER] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(e:A->B->B) a x`; `ring_mul r (ring_1 r) (t:A)`]
      MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_SIMP_TAC[FST; SND; RING_MUL_IN_MULTSYS] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (q:A->bool)` MP_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP
   (GEN_REWRITE_RULE I [noetherian_ring] th))) THEN
  REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN g
        ==> ?u. u IN s /\ (e:A->B->B) u (e a x) = group_id G`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN q` MP_TAC THENL
     [UNDISCH_TAC `ideal_generated r g = (q:A->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `u:A->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN `!a:A. a IN g ==> (u:A->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r g (u:A->A) IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\x:A. x IN s`; `u:A->A`; `g:A->bool`]
      RING_PRODUCT_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_1_IN_MULTSYS; RING_MUL_IN_MULTSYS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r g (u:A->A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(e:A->B->B) (ring_product r g (u:A->A)) x` THEN
  MODULE_ASM_SIMP_TAC[FST] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_product r g (u:A->A)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SMT_TAC[th]);
    ALL_TAC] THEN
  UNDISCH_TAC `ideal_generated r g = (q:A->bool)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR THEN
    REWRITE_TAC[FST] THEN
    MODULE_ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a (e (ring_product r g (u:A->A)) x) =
    e (ring_product r g u) (e a x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = (a:A) INSERT (g DELETE a)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP RING_MUL_SYM
   (CONJ (MP (SPEC `a:A` th) (ASSUME `(a:A) IN g`))
         (ISPECL [`r:A ring`; `g DELETE (a:A)`; `u:A->A`]
                 RING_PRODUCT))]) THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT]);;

let MODULE_ASSOCIATED_PRIMES_MINIMAL_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) p.
        noetherian_ring r /\ module r M /\ p IN module_support r M /\
        (!q. q IN module_support r M /\ q SUBSET p ==> q = p)
        ==> p IN module_associated_primes r M`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  DISCH_THEN(fun minp ->
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULE_SUPPORT]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL
   [`ring_localization r (ring_carrier r DIFF p):(A#A->bool)ring`;
    `module_localization r (ring_carrier r DIFF p) (M:B group#(A->B->B))`]
   MODULE_ASSOCIATED_PRIMES_EQ_EMPTY) THEN
  ASM_SIMP_TAC[NOETHERIAN_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               MODULE_ASSOCIATED_PRIMES_LOCALIZATION] THEN
  REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `q:A->bool = p` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC minp THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_ASSOCIATED_PRIMES_SUBSET_SUPPORT; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET ring_carrier r` MP_TAC THENL
   [ASM_SMT_TAC[IN_MODULE_ASSOCIATED_PRIMES; PRIME_IDEAL_IMP_SUBSET];
    UNDISCH_TAC `(q:A->bool) INTER (ring_carrier r DIFF p) = {}` THEN
    SET_TAC[]]));;

let MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED = prove
 (`!r (M:B group#(A->B->B)) p.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        minimal_prime_over r (module_annihilator r M) p
        ==> p IN module_associated_primes r M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ASSOCIATED_PRIMES_MINIMAL_SUPPORT THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_ANNIHILATOR; IN_ELIM_THM] THEN
  ASM_MESON_TAC[minimal_prime_over]);;

let MODULE_SUPPORT_MODULE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> module_support r M =
            {q | prime_ideal r q /\
                 ?p. p IN module_associated_primes r M /\ p SUBSET q}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_SUPPORT_ANNIHILATOR] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `prime_ideal r (q:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `module_annihilator r (M:B group#(A->B->B))`;
                   `q:A->bool`] MINIMAL_PRIME_OVER_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[MODULE_ANNIHILATOR_SUBSET_MODULE_ASSOCIATED_PRIME;
                  SUBSET_TRANS]]);;

let FINITE_MINIMAL_PRIMES_OVER = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> FINITE {p | minimal_prime_over r j p}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `module_associated_primes r
      (quotient_module (ring_module r) (j:A->bool))` THEN
  ASM_SIMP_TAC[FINITE_MODULE_ASSOCIATED_PRIMES; MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  DISCH_TAC THEN MATCH_MP_TAC MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE;
               MODULE_ANNIHILATOR_QUOTIENT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Primary ideals and primary submodules (the module form as in Matsumura    *)
(* and Eisenbud). The colon ideal (q : M) of a submodule q is the            *)
(* annihilator of M/q (MODULE_ANNIHILATOR_QUOTIENT_MODULE of                 *)
(* Algebra/modules.ml) and is written                                        *)
(* module_annihilator r (quotient_module M q); for a submodule q of a module *)
(* M the condition in the definition of primary_submodule says that a lies   *)
(* in its radical (PRIMARY_SUBMODULE_ALT). Prime ideals are primary, the     *)
(* radical of a primary ideal is prime, and an ideal whose radical is        *)
(* maximal is primary, such as a power of a maximal ideal. The preimage of a *)
(* primary ideal under a ring homomorphism is primary, and an ideal q is     *)
(* primary exactly when r/q is nontrivial and all its zero divisors are      *)
(* nilpotent. The primary submodules of the ring are its primary ideals, the *)
(* colon ideal of a primary submodule is a primary ideal                     *)
(* (PRIMARY_SUBMODULE_COLON), and an intersection of finitely many primary   *)
(* submodules whose colon ideals have the same radical is primary, with that *)
(* radical again (PRIMARY_SUBMODULE_INTERS).                                 *)
(* ------------------------------------------------------------------------- *)

let primary_ideal = new_definition
 `primary_ideal (r:A ring) q <=>
        proper_ideal r q /\
        !x y. x IN ring_carrier r /\ y IN ring_carrier r /\
              ring_mul r x y IN q /\ ~(x IN q)
              ==> y IN radical r q`;;

let primary_submodule = new_definition
 `primary_submodule (r:A ring) (M:B group#(A->B->B)) q <=>
        submodule r M q /\ ~(q = group_carrier(FST M)) /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M) /\
              SND M a x IN q /\ ~(x IN q)
              ==> ?k. !y. y IN group_carrier(FST M)
                          ==> SND M (ring_pow r a k) y IN q`;;

let PRIMARY_IMP_PROPER_IDEAL = prove
 (`!r q:A->bool. primary_ideal r q ==> proper_ideal r q`,
  SIMP_TAC[primary_ideal]);;

let PRIMARY_IMP_RING_IDEAL = prove
 (`!r q:A->bool. primary_ideal r q ==> ring_ideal r q`,
  SIMP_TAC[primary_ideal; proper_ideal]);;

let PRIMARY_SUBMODULE_IMP_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) q.
        primary_submodule r M q ==> submodule r M q`,
  SIMP_TAC[primary_submodule]);;

let PRIME_IMP_PRIMARY_IDEAL = prove
 (`!r p:A->bool. prime_ideal r p ==> primary_ideal r p`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[primary_ideal; PRIME_IMP_PROPER_IDEAL; RADICAL_PRIME_IDEAL] THEN
  ASM_MESON_TAC[prime_ideal]);;

let PRIMARY_IDEAL_RADICAL_PRIME = prove
 (`!r q:A->bool. primary_ideal r q ==> prime_ideal r (radical r q)`,
  REWRITE_TAC[primary_ideal; PROPER_IDEAL] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN
  ASM_SIMP_TAC[RING_IDEAL_RADICAL; RADICAL_ALT; IN_ELIM_THM; RING_1;
               RING_POW_ONE] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)))) THEN
  ASM_CASES_TAC `ring_pow r x n IN (q:A->bool)` THENL
   [ASM_MESON_TAC[]; DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_pow r x n:A`; `ring_pow r y n:A`]) THEN
  ASM_SIMP_TAC[RING_POW; GSYM RING_MUL_POW; RADICAL_ALT; IN_ELIM_THM;
               RING_POW_POW] THEN
  MESON_TAC[]);;

let MAXIMAL_RADICAL_IMP_PRIMARY_IDEAL = prove
 (`!(r:A ring) q.
        ring_ideal r q /\ maximal_ideal r (radical r q) ==> primary_ideal r q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[primary_ideal] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[PROPER_IDEAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_RADICAL] THEN
    SUBGOAL_THEN `q = ring_carrier r:A->bool` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_EQ_CARRIER]; ALL_TAC] THEN
    SIMP_TAC[radical; IN_ELIM_THM; RING_1] THEN
    EXISTS_TAC `1` THEN SIMP_TAC[RING_POW_1; RING_1; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?b z:A. b IN radical r q /\ z IN ring_carrier r /\
            ring_add r b (ring_mul r y z) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_setadd r (radical r q) (ideal_generated r {y:A})` o CONJUNCT2) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_SETADD; RING_IDEAL_RADICAL;
                 RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[ring_setadd; IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (~(~p /\ q) ==> r)`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    SUBGOAL_THEN `radical r q SUBSET ring_carrier (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_RADICAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A`; `ring_0 r:A`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ring_0 r:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_RZERO];
        ASM_MESON_TAC[RING_ADD_RZERO; SUBSET]];
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `y:A`] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; IN_RING_IDEAL_0; RING_IDEAL_RADICAL] THEN
      EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  UNDISCH_TAC `(b:A) IN radical r q` THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_sub r x (ring_mul r x b) IN (q:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub r x (ring_mul r x b) =
                  ring_mul r (ring_mul r x y) (z:A)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add r b (ring_mul r y z) = ring_1 r:A` THEN RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_sub r x (ring_mul r x (ring_pow r b k)) IN (q:A->bool)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[ring_pow; RING_MUL_RID; RING_SUB_REFL; IN_RING_IDEAL_0];
      SUBGOAL_THEN
       `ring_sub r x (ring_mul r x (ring_pow r b (SUC k))) =
        ring_add r (ring_sub r x (ring_mul r x (ring_pow r b k)))
                   (ring_mul r (ring_sub r x (ring_mul r x b))
                               (ring_pow r b k:A))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_pow] THEN RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; RING_POW]]];
    DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
  SUBGOAL_THEN `ring_mul r x (ring_pow r b n) IN (q:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN q)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x = ring_add r (ring_sub r x (ring_mul r x (ring_pow r b n)))
                   (ring_mul r x (ring_pow r b n):A)`
  SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]);;

let PRIMARY_IDEAL_POW_MAXIMAL = prove
 (`!(r:A ring) m n.
        maximal_ideal r m /\ ~(n = 0) ==> primary_ideal r (ideal_pow r m n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAXIMAL_RADICAL_IMP_PRIMARY_IDEAL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; MAXIMAL_IMP_RING_IDEAL;
               RADICAL_PRIME_IDEAL_POW; MAXIMAL_IMP_PRIME_IDEAL]);;

let PRIMARY_IDEAL_HOMOMORPHIC_PREIMAGE = prove
 (`!r r' (f:A->B) q.
        ring_homomorphism(r,r') f /\ primary_ideal r' q
        ==> primary_ideal r {x | x IN ring_carrier r /\ f x IN q}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[primary_ideal] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[PROPER_IDEAL_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(f:A->B) x`; `(f:A->B) y`]) THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_POW]) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL]; MESON_TAC[]]);;

let PRIMARY_IDEAL_EQ_QUOTIENT_ZERODIVISOR_NILPOTENT = prove
 (`!r q:A->bool.
        ring_ideal r q
        ==> (primary_ideal r q <=>
             ~trivial_ring(quotient_ring r q) /\
             !x. ring_zerodivisor (quotient_ring r q) x
                 ==> ring_nilpotent (quotient_ring r q) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[primary_ideal; TRIVIAL_QUOTIENT_RING] THEN
  ASM_CASES_TAC `proper_ideal r (q:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_zerodivisor] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
              EXISTS_IN_GSPEC; LEFT_IMP_EXISTS_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_COSET_EQ_IDEAL; RING_MUL;
               RING_NILPOTENT_QUOTIENT_RING] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let PRIMARY_SUBMODULE_RING_MODULE = prove
 (`!r q:A->bool. primary_submodule r (ring_module r) q <=> primary_ideal r q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[primary_ideal; primary_submodule] THEN
  REWRITE_TAC[SUBMODULE_RING_MODULE] THEN
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  ASM_CASES_TAC `ring_ideal r (q:A->bool)` THENL
   [ALL_TAC; ASM_MESON_TAC[PROPER_IMP_RING_IDEAL]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN
  ASM_CASES_TAC `q = ring_carrier(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> ((?k. ring_pow r a k IN q) <=>
               (?k. !y. y IN ring_carrier r
                        ==> ring_mul r (ring_pow r a k) y IN q))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_RMUL];
      X_GEN_TAC `k:num` THEN DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_POW]];
    ALL_TAC] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `a:A`]) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let PRIMARY_SUBMODULE_COLON = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M /\ primary_submodule r M q
        ==> primary_ideal r (module_annihilator r (quotient_module M q))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  REWRITE_TAC[primary_submodule; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) q`]
    RING_IDEAL_MODULE_ANNIHILATOR) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_ANNIHILATOR_QUOTIENT_MODULE;
               FST; SND] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[primary_ideal; PROPER_IDEAL; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q = group_carrier(G:B group))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET];
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[MODULE_1_SMUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `a:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~((e:A->B->B) b x IN q)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `(e:A->B->B) b x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MODULE_ASM_SIMP_TAC[];
      SUBGOAL_THEN `(e:A->B->B) a (e b x) = e (ring_mul r b a) x`
      SUBST1_TAC THENL
       [MODULE_ASM_SIMP_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL_SMUL_SYM];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[RING_POW]);;

let PRIMARY_SUBMODULE_ALT = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M
        ==> (primary_submodule r M q <=>
             submodule r M q /\ ~(q = group_carrier(FST M)) /\
             !a x. a IN ring_carrier r /\ x IN group_carrier(FST M) /\
                   SND M a x IN q /\ ~(x IN q)
                   ==> a IN radical r
                             (module_annihilator r (quotient_module M q)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[primary_submodule] THEN
  ASM_CASES_TAC `submodule r (M:B group#(A->B->B)) q` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RADICAL_ALT; RING_IDEAL_MODULE_ANNIHILATOR;
               MODULE_QUOTIENT_MODULE; MODULE_ANNIHILATOR_QUOTIENT_MODULE;
               IN_ELIM_THM; RING_POW]);;

let PRIMARY_SUBMODULE_INTER = prove
 (`!r (M:B group#(A->B->B)) q q'.
        module r M /\ primary_submodule r M q /\ primary_submodule r M q' /\
        radical r (module_annihilator r (quotient_module M q)) =
        radical r (module_annihilator r (quotient_module M q'))
        ==> primary_submodule r M (q INTER q') /\
            radical r (module_annihilator r (quotient_module M (q INTER q'))) =
            radical r (module_annihilator r (quotient_module M q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) q /\ submodule r M q' /\
    submodule r M (q INTER q')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIMARY_SUBMODULE_IMP_SUBMODULE; SUBMODULE_INTER];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `module_annihilator r
        (quotient_module (M:B group#(A->B->B)) (q INTER q')) =
      module_annihilator r (quotient_module M q) INTER
      module_annihilator r (quotient_module M q')`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[RADICAL_INTER; RING_IDEAL_MODULE_ANNIHILATOR;
                   MODULE_QUOTIENT_MODULE; INTER_IDEMPOT]];
    DISCH_TAC] THEN
  UNDISCH_TAC `primary_submodule r (M:B group#(A->B->B)) q'` THEN
  UNDISCH_TAC `primary_submodule r (M:B group#(A->B->B)) q` THEN
  ASM_SIMP_TAC[PRIMARY_SUBMODULE_ALT; IN_INTER] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[submodule; SUBGROUP_OF_IMP_SUBSET]
   `submodule r (M:B group#(A->B->B)) s
    ==> s SUBSET group_carrier(FST M)`) o
   check (fun th -> rand(concl th) = `q:B->bool`)) THEN
  SET_TAC[]);;

let PRIMARY_SUBMODULE_INTERS = prove
 (`!r (M:B group#(A->B->B)) Q p.
        module r M /\ FINITE Q /\ ~(Q = {}) /\
        (!q. q IN Q
             ==> primary_submodule r M q /\
                 radical r (module_annihilator r (quotient_module M q)) = p)
        ==> primary_submodule r M (INTERS Q) /\
            radical r (module_annihilator r (quotient_module M (INTERS Q))) =
            p`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`q:B->bool`; `Q:(B->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `Q:(B->bool)->bool = {}` THENL
   [ASM_REWRITE_TAC[INTERS_1]; ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[INTERS_INSERT] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `q:B->bool`;
                 `INTERS Q:B->bool`] PRIMARY_SUBMODULE_INTER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lasker-Noether: in a Noetherian module every proper submodule is a finite *)
(* intersection of irreducible, hence primary, submodules. The primary       *)
(* decomposition can be taken minimal: no component contains the             *)
(* intersection of the others, and the radicals of the colon ideals of the   *)
(* components are distinct (NOETHERIAN_MODULE_MINIMAL_PRIMARY_DECOMPOSITION, *)
(* and NOETHERIAN_RING_MINIMAL_PRIMARY_DECOMPOSITION for ideals).            *)
(* ------------------------------------------------------------------------- *)

let irreducible_submodule = new_definition
 `irreducible_submodule (r:A ring) (M:B group#(A->B->B)) q <=>
        submodule r M q /\ ~(q = group_carrier(FST M)) /\
        !s t. submodule r M s /\ submodule r M t /\ s INTER t = q
              ==> s = q \/ t = q`;;

let NOETHERIAN_MODULE_IRREDUCIBLE_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ noetherian_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> irreducible_submodule r M q) /\
                INTERS s = n`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE] THEN REWRITE_TAC[WF_IND] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\n:B->bool. submodule r (G:B group,e:A->B->B) n
               ==> ~(n = group_carrier G)
               ==> ?s. FINITE s /\ ~(s = {}) /\
                       (!q. q IN s ==> irreducible_submodule r (G,e) q) /\
                       INTERS s = n`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:B->bool` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `irreducible_submodule r (G:B group,e:A->B->B) n` THENL
   [EXISTS_TAC `{n:B->bool}` THEN
    ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; INTERS_1] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~irreducible_submodule r (G:B group,e:A->B->B) n` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [irreducible_submodule] THEN
  ASM_REWRITE_TAC[FST; NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `t:B->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET group_carrier G /\ (t:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPEC `s:B->bool` ih) THEN MP_TAC(SPEC `t:B->bool` ih)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v UNION w:(B->bool)->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; EMPTY_UNION; IN_UNION; INTERS_UNION] THEN
  ASM_MESON_TAC[]);;

let IRREDUCIBLE_IMP_PRIMARY_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M /\ noetherian_module r M /\ irreducible_submodule r M q
        ==> primary_submodule r M q`,
  let lemma = prove
   (`!G n g h:B.
        n subgroup_of G /\ g IN n /\ h IN group_carrier G
        ==> (group_mul G g h IN n <=> h IN n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `h = group_mul G (group_inv G g) (group_mul G g h:B)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  REWRITE_TAC[irreducible_submodule; primary_submodule; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "irr"))))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_ACC) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\k. {y | y IN group_carrier G /\
             (e:A->B->B) (ring_pow r a k) y IN q}`) THEN
  ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE; RING_POW] THEN
  REWRITE_TAC[NOT_FORALL_THM; PSUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` MP_TAC) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ (e:A->B->B) (ring_pow r a k) y IN q} SUBSET
    {y | y IN group_carrier G /\ e (ring_pow r a (k + 1)) y IN q}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM ADD1; ring_pow] THEN
    MODULE_ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[submodule];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `k:num` THEN
  ABBREV_TAC `b = ring_pow r (a:A) k` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G /\ (e:A->B->B) a (e b m) IN q ==> e b m IN q`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:B`) THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    MODULE_ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPECL
   [`group_setmul G q (IMAGE ((e:A->B->B) b) (group_carrier G))`;
    `module_span r (G:B group,e:A->B->B) (x INSERT q)`]) THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (IMAGE (e b) (group_carrier G))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(e:A->B->B) b`] SUBMODULE_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; group_image];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN] THEN
  SUBGOAL_THEN `(x:B) IN module_span r (G:B group,e:A->B->B) (x INSERT q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x:B) INSERT q`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `(e:A->B->B) b m`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; MODULE_SMUL];
      ASM_MESON_TAC[]]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
  REWRITE_TAC[IN_INTER] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[MODULE_SMUL_ID; GROUP_ID; GROUP_MUL_RID; SUBSET];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x:B) INSERT q`]
        MODULE_SPAN_SUPERSET) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]]]] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w1:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) MP_TAC) THEN
  UNDISCH_TAC `(y:B) IN IMAGE ((e:A->B->B) b) (group_carrier G)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w2:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w1:B) IN group_carrier G /\ (w2:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) a (e b m) IN q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `q:B->bool`; `(e:A->B->B) a w1`;
                   `(e:A->B->B) a (e b m)`] lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[submodule]; MODULE_ASM_SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) a w1) (e a (e b m)) =
      e a (group_mul G w1 (e b m))`
    SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    MODULE_ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[submodule; MODULE_SMUL_SMUL_SYM];
      ASM_SMT_TAC[submodule]];
    ASM_SMT_TAC[IN_SUBGROUP_MUL]]);;

let NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ noetherian_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_submodule r M q) /\
                INTERS s = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`]
    NOETHERIAN_MODULE_IRREDUCIBLE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_MESON_TAC[IRREDUCIBLE_IMP_PRIMARY_SUBMODULE]);;

let FINITELY_GENERATED_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        submodule r M n /\ ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_submodule r M q) /\
                INTERS s = n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION THEN
  ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]);;

let NOETHERIAN_RING_PRIMARY_DECOMPOSITION = prove
 (`!r j:A->bool.
        noetherian_ring r /\ proper_ideal r j
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_ideal r q) /\
                INTERS s = j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`; `j:A->bool`]
    NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE;
                  SUBMODULE_RING_MODULE; PRIMARY_SUBMODULE_RING_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FST_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_MESON_TAC[proper_ideal; PSUBSET_IRREFL]);;

let NOETHERIAN_MODULE_MINIMAL_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ noetherian_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M))
        ==> ?Q. FINITE Q /\ ~(Q = {}) /\
                (!q. q IN Q ==> primary_submodule r M q) /\
                INTERS Q = n /\
                (!q. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q)) /\
                (!q q'. q IN Q /\ q' IN Q /\
                        radical r
                         (module_annihilator r (quotient_module M q)) =
                        radical r
                         (module_annihilator r (quotient_module M q'))
                        ==> q = q')`,
  let irred = prove
   (`!s:(B->bool)->bool.
        FINITE s
        ==> ?u. u SUBSET s /\ INTERS u = INTERS s /\
                !q. q IN u ==> ~(INTERS(u DELETE q) SUBSET q)`,
    GEN_TAC THEN WF_INDUCT_TAC `CARD(s:(B->bool)->bool)` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `!q:B->bool. q IN s ==> ~(INTERS(s DELETE q) SUBSET q)`
    THENL
     [EXISTS_TAC `s:(B->bool)->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s DELETE (q:B->bool)`) THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; CARD_EQ_0;
                 ARITH_RULE `n - 1 < n <=> ~(n = 0)`] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:(B->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `s = (q:B->bool) INSERT (s DELETE q)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; REWRITE_TAC[INTERS_INSERT] THEN ASM SET_TAC[]]) in
  let lemma = prove
   (`!(R:(B->bool)->bool) (P:(B->bool)->C) s.
        FINITE s /\ (!q. q IN s ==> R q) /\
        (!u p. FINITE u /\ ~(u = {}) /\ (!q. q IN u ==> R q /\ P q = p)
               ==> R(INTERS u) /\ P(INTERS u) = p)
        ==> ?t. FINITE t /\ (!q. q IN t ==> R q) /\ INTERS t = INTERS s /\
                (!q. q IN t ==> ~(INTERS(t DELETE q) SUBSET q)) /\
                (!q q'. q IN t /\ q' IN t /\ P q = P q' ==> q = q')`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `f = \a:B->bool.
            INTERS {q:B->bool | q IN s /\ (P:(B->bool)->C) q = P a}` THEN
    SUBGOAL_THEN
     `(!a. a IN s
           ==> (R:(B->bool)->bool) (f a) /\ (P:(B->bool)->C) (f a) = P a) /\
      (!a b. a IN s /\ b IN s /\ P a = P b ==> f a:B->bool = f b) /\
      INTERS (IMAGE f s) = INTERS s`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM SET_TAC[];
        SIMP_TAC[];
        REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (f:(B->bool)->(B->bool)) s` irred) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(B->bool)->bool` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (f:(B->bool)->(B->bool)) s` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM_REWRITE_TAC[SUBSET; IN_IMAGE];
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "sub" (MP_TAC o SPEC `q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`q:B->bool`; `q':B->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      REMOVE_THEN "sub" (fun th ->
        MP_TAC(SPEC `q':B->bool` th) THEN MP_TAC(SPEC `q:B->bool` th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`]
    NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`primary_submodule r (M:B group#(A->B->B))`;
    `\q:B->bool. radical r
       (module_annihilator r (quotient_module (M:B group#(A->B->B)) q))`;
    `s:(B->bool)->bool`] lemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PRIMARY_SUBMODULE_INTERS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:(B->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `INTERS {} = (n:B->bool)` THEN REWRITE_TAC[INTERS_0] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[submodule; SUBGROUP_OF_IMP_SUBSET]
   `submodule r (M:B group#(A->B->B)) s
    ==> s SUBSET group_carrier(FST M)`)) THEN
  ASM SET_TAC[]);;

let NOETHERIAN_RING_MINIMAL_PRIMARY_DECOMPOSITION = prove
 (`!r j:A->bool.
        noetherian_ring r /\ proper_ideal r j
        ==> ?Q. FINITE Q /\ ~(Q = {}) /\
                (!q. q IN Q ==> primary_ideal r q) /\
                INTERS Q = j /\
                (!q. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q)) /\
                (!q q'. q IN Q /\ q' IN Q /\ radical r q = radical r q'
                        ==> q = q')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`; `j:A->bool`]
    NOETHERIAN_MODULE_MINIMAL_PRIMARY_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE;
                  SUBMODULE_RING_MODULE; PRIMARY_SUBMODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[proper_ideal; PSUBSET_IRREFL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:(A->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`q:A->bool`; `q':A->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_RING; PRIMARY_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* A primary submodule q has Ass(M/q) = {p}, with p the radical of the       *)
(* annihilator of M/q, over a Noetherian ring.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASSOCIATED_PRIMES_QUOTIENT_PRIMARY = prove
 (`!r (M:B group#(A->B->B)) q.
        noetherian_ring r /\ module r M /\ primary_submodule r M q
        ==> module_associated_primes r (quotient_module M q) =
            {radical r (module_annihilator r (quotient_module M q))}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMARY_SUBMODULE_IMP_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
    PRIMARY_SUBMODULE_COLON) THEN
  ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; FST; SND] THEN
  ABBREV_TAC
   `c = {a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> (e:A->B->B) a x IN q}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal r (c:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[primary_ideal; PROPER_IMP_RING_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `primary_submodule r (G:B group,e:A->B->B) q` THEN
  REWRITE_TAC[primary_submodule; FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(q:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!s a:C. ~(s = {}) /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) q`]
      MODULE_ASSOCIATED_PRIMES_EQ_EMPTY) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES] THEN X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ d = right_coset G q x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:B->bool) IN
      group_carrier(FST(quotient_module (G:B group,e:A->B->B) q))` THEN
    REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `x:B`]
    MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `~((x:B) IN q)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 r IN (P:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
      MODULE_ASM_SIMP_TAC[];
      ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  ASM_SIMP_TAC[RADICAL_ALT] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    EXPAND_TAC "c" THEN SIMP_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `{a | a IN ring_carrier r /\
                                   (e:A->B->B) a x IN q}`; `a:A`; `k:num`]
    RING_POW_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_pow r a k) x IN q`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `ring_pow r a k IN (c:A->bool)` THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The associated primes of M/n are the prime ideals among the conductors    *)
(* (n : x) = {a | a x IN n} of the elements x of M. Over a Noetherian ring,  *)
(* for every x outside n in a submodule s there is a y outside n in s whose  *)
(* conductor is prime and contains the conductor of x.                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASSOCIATED_PRIMES_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module_associated_primes r (quotient_module M n) =
            {p | prime_ideal r p /\
                 ?x. x IN group_carrier(FST M) /\
                     {a | a IN ring_carrier r /\ SND M a x IN n} = p}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
    MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_MODULE_ASSOCIATED_PRIMES; IN_ELIM_THM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(quotient_module (G:B group,e:A->B->B) n)) =
    IMAGE (right_coset G n) (group_carrier G)`
  SUBST1_TAC THENL
   [REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_SIMP_TAC[]);;

let PRIME_CONDUCTOR_EXISTS = prove
 (`!r (M:B group#(A->B->B)) n s x.
        noetherian_ring r /\ module r M /\ submodule r M n /\
        submodule r M s /\ x IN s /\ ~(x IN n)
        ==> ?y. y IN s /\ ~(y IN n) /\
                prime_ideal r {a | a IN ring_carrier r /\ SND M a y IN n} /\
                {a | a IN ring_carrier r /\ SND M a x IN n} SUBSET
                {a | a IN ring_carrier r /\ SND M a y IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `s:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> ring_ideal r {a | a IN ring_carrier r /\ (e:A->B->B) a y IN n}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `y:B`]
      RING_IDEAL_MODULE_CONDUCTOR) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{{a | a IN ring_carrier r /\ (e:A->B->B) a y IN n} | y |
     y IN s /\ ~(y IN n) /\
     {a | a IN ring_carrier r /\ e a x IN n} SUBSET
     {a | a IN ring_carrier r /\ e a y IN n}}` o
   GEN_REWRITE_RULE I [NOETHERIAN_RING_EQ_MAXIMAL]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n}` THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "max"))) THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(e:A->B->B) b y IN n` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `(e:A->B->B) b y`) THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier r /\ (e:A->B->B) c y IN n} SUBSET
    {c | c IN ring_carrier r /\ e c (e b y) IN n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[submodule];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[submodule]; ASM_SMT_TAC[SUBSET_TRANS]];
    ALL_TAC] THEN
  REWRITE_TAC[PSUBSET] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. (a:A) IN s`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a (e b y) = e (ring_mul r a b) y` SUBST1_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first uniqueness theorem: for an irredundant primary decomposition    *)
(* n = INTERS Q the primes rad(q : M) are exactly Ass(M/n). For an ideal j   *)
(* of r they are the radicals of the components                              *)
(* (MODULE_ASSOCIATED_PRIMES_QUOTIENT_RING_PRIMARY_DECOMPOSITION). The proof *)
(* uses that for x outside a primary submodule q the conductor (q : x) has   *)
(* the same radical as (q : M).                                              *)
(* ------------------------------------------------------------------------- *)

let PRIMARY_SUBMODULE_CONDUCTOR_RADICAL = prove
 (`!r (M:B group#(A->B->B)) q x.
        module r M /\ primary_submodule r M q /\
        x IN group_carrier(FST M) /\ ~(x IN q)
        ==> radical r {a | a IN ring_carrier r /\ SND M a x IN q} =
            radical r (module_annihilator r (quotient_module M q))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMARY_SUBMODULE_IMP_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) q`]
    RING_IDEAL_MODULE_ANNIHILATOR) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_ANNIHILATOR_QUOTIENT_MODULE;
               FST; SND] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RADICAL_ALT] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[RING_POW] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    UNDISCH_TAC `primary_submodule r (G:B group,e:A->B->B) q` THEN
    REWRITE_TAC[primary_submodule; FST; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow r (a:A) k`; `x:B`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN MESON_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[]]);;

let MODULE_ASSOCIATED_PRIMES_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n Q.
        noetherian_ring r /\ module r M /\ FINITE Q /\ ~(Q = {}) /\
        (!q. q IN Q ==> primary_submodule r M q) /\ INTERS Q = n /\
        (!q. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q))
        ==> module_associated_primes r (quotient_module M n) =
            IMAGE (\q. radical r (module_annihilator r (quotient_module M q)))
                  Q`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
    `Q:(B->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:B->bool. q IN Q ==> submodule r (G:B group,e:A->B->B) q /\
                           q SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[primary_submodule; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:B->bool.
        q IN Q
        ==> module_annihilator r (quotient_module (G:B group,e:A->B->B) q) =
            {a | a IN ring_carrier r /\
                 !x. x IN group_carrier G ==> e a x IN q}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
      MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\q. radical r (module_annihilator r
                 (quotient_module (G:B group,e:A->B->B) q))) Q =
    IMAGE (\q. radical r {a | a IN ring_carrier r /\
                              !x. x IN group_carrier G ==> e a x IN q}) Q`
  SUBST1_TAC THENL [MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
    MATCH_MP_TAC SUBMODULE_INTERS THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ASSOCIATED_PRIMES_QUOTIENT_MODULE; FST; SND] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier r /\ y IN group_carrier G
          ==> ((e:A->B->B) a y IN n <=> !q. q IN Q ==> e a y IN q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
    REWRITE_TAC[IN_INTERS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((x:B) IN n)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_1 r IN (P:A->bool)` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
        REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[];
        ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q:B->bool. q IN Q /\ ~(x IN q)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((x:B) IN n)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
        check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
      REWRITE_TAC[IN_INTERS] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `{{a | a IN ring_carrier r /\ (e:A->B->B) a x IN q} | q |
        q IN Q /\ ~(x IN q)}`] INTERS_SUBSET_PRIME_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_RESTRICT];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `q1:B->bool` THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q1:B->bool`;
                       `x:B`] RING_IDEAL_MODULE_CONDUCTOR) THEN
        ASM_SIMP_TAC[FST; SND]];
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE)] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
        check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(x:B) IN q'` THENL
       [ASM_SMT_TAC[submodule]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q0:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q0:B->bool`; `x:B`]
      PRIMARY_SUBMODULE_CONDUCTOR_RADICAL) THEN
    ASM_SIMP_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q0:B->bool`; `x:B`]
      RING_IDEAL_MODULE_CONDUCTOR) THEN
    ASM_SIMP_TAC[FST; SND; RADICAL_ALT] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
      EXISTS_TAC `1` THEN ASM_SIMP_TAC[RING_POW_1; IN_ELIM_THM] THEN
      UNDISCH_TAC `(a:A) IN P` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
        check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:num`)) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `a:A`; `k:num`]
        RING_POW_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
      UNDISCH_TAC
       `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN q0} SUBSET P` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC
   `p = radical r {a | a IN ring_carrier r /\
                       !x. x IN group_carrier G ==> (e:A->B->B) a x IN q}` THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC PRIMARY_IDEAL_RADICAL_PRIME THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
      PRIMARY_SUBMODULE_COLON) THEN
    ASM_SIMP_TAC[FST; SND];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `s = INTERS(group_carrier G INSERT (Q DELETE (q:B->bool)))` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; IN_DELETE] THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN s /\ ~(x IN q)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[INTERS_INSERT; IN_INTER] THEN
    ASM_CASES_TAC `Q DELETE (q:B->bool) = {}` THENL
     [ASM_REWRITE_TAC[INTERS_0; IN_UNIV] THEN
      SUBGOAL_THEN
       `~(q = group_carrier G) /\ (q:B->bool) SUBSET group_carrier G`
      MP_TAC THENL
       [ASM_SMT_TAC[primary_submodule; FST]; SET_TAC[]];
      UNDISCH_TAC
       `!q:B->bool. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q)` THEN
      DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(Q DELETE (q:B->bool) = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DELETE] THEN
      DISCH_THEN(X_CHOOSE_THEN `q':B->bool` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(y:B) IN INTERS (Q DELETE q)` THEN
      REWRITE_TAC[IN_INTERS; IN_DELETE] THEN
      DISCH_THEN(MP_TAC o SPEC `q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN s ==> y IN group_carrier G /\
                                 !q'. q' IN Q /\ ~(q' = q) ==> y IN q'`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; IN_DELETE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`;
                 `s:B->bool`; `x:B`] PRIME_CONDUCTOR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> rand(concl th) = `n:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:B` THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G /\ ~(y IN q)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((y:B) IN n)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> rand(concl th) = `n:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ (e:A->B->B) a y IN n} =
    {a | a IN ring_carrier r /\ e a y IN q}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[] THEN
    EQ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q':B->bool = q` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) q'` MP_TAC THENL
     [ASM_SIMP_TAC[PRIMARY_SUBMODULE_IMP_SUBMODULE]; ALL_TAC] THEN
    REWRITE_TAC[SUBMODULE_PAIR] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `prime_ideal r {a | a IN ring_carrier r /\ (e:A->B->B) a y IN n}` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RADICAL_PRIME_IDEAL) THEN
  EXPAND_TAC "p" THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `y:B`]
    PRIMARY_SUBMODULE_CONDUCTOR_RADICAL) THEN
  ASM_SIMP_TAC[FST; SND]);;

let MODULE_ASSOCIATED_PRIMES_QUOTIENT_RING_PRIMARY_DECOMPOSITION = prove
 (`!r (j:A->bool) Q.
        noetherian_ring r /\ FINITE Q /\ ~(Q = {}) /\
        (!q. q IN Q ==> primary_ideal r q) /\ INTERS Q = j /\
        (!q. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q))
        ==> module_associated_primes r (quotient_module (ring_module r) j) =
            IMAGE (radical r) Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`; `j:A->bool`;
                 `Q:(A->bool)->bool`]
    MODULE_ASSOCIATED_PRIMES_PRIMARY_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; PRIMARY_SUBMODULE_RING_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MODULE_ANNIHILATOR_QUOTIENT_RING THEN
  ASM_SIMP_TAC[PRIMARY_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The primary component at an isolated prime p, minimal among the radicals  *)
(* and belonging to no other component, is determined by n and p: it is the  *)
(* set of the x with s x IN n for some s outside p.                          *)
(* ------------------------------------------------------------------------- *)

let PRIMARY_DECOMPOSITION_ISOLATED_COMPONENT = prove
 (`!r (M:B group#(A->B->B)) n Q q p.
        module r M /\ FINITE Q /\
        (!q. q IN Q ==> primary_submodule r M q) /\ INTERS Q = n /\
        q IN Q /\
        radical r (module_annihilator r (quotient_module M q)) = p /\
        (!q'. q' IN Q /\ ~(q' = q)
              ==> ~(radical r (module_annihilator r (quotient_module M q'))
                    SUBSET p))
        ==> q = {x | x IN group_carrier(FST M) /\
                     ?s. s IN ring_carrier r /\ ~(s IN p) /\ SND M s x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `Q:(B->bool)->bool`;
    `q:B->bool`; `p:A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q':B->bool.
        q' IN Q
        ==> module_annihilator r (quotient_module (G:B group,e:A->B->B) q') =
            {a | a IN ring_carrier r /\
                 !x. x IN group_carrier G ==> e a x IN q'}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q':B->bool`]
      MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[FST; SND; PRIMARY_SUBMODULE_IMP_SUBMODULE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!q'. q' IN Q /\ ~(q' = q)
         ==> ~(radical r (module_annihilator r
                 (quotient_module (G:B group,e:A->B->B) q')) SUBSET p)` THEN
  UNDISCH_TAC
   `radical r (module_annihilator r
      (quotient_module (G:B group,e:A->B->B) q)) = p` THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!q':B->bool. q' IN Q
                 ==> ring_ideal r {a | a IN ring_carrier r /\
                                       !x. x IN group_carrier G
                                           ==> (e:A->B->B) a x IN q'}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) q'`]
      RING_IDEAL_MODULE_ANNIHILATOR) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; PRIMARY_SUBMODULE_IMP_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
    MATCH_MP_TAC PRIMARY_IDEAL_RADICAL_PRIME THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
      PRIMARY_SUBMODULE_COLON) THEN
    ASM_SIMP_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier r /\ ~(s IN p) /\
        !q'. q' IN Q /\ ~(q' = q)
             ==> !x. x IN group_carrier G ==> (e:A->B->B) s x IN q'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`;
      `ring_carrier r INSERT
       {{a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> (e:A->B->B) a x IN q'} | q' |
        q' IN Q /\ ~(q' = q)}`] INTERS_SUBSET_PRIME_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT; RING_IDEAL_CARRIER] THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_RESTRICT];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE)] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; INTERS_INSERT; IN_INTER; INTERS_GSPEC;
                  IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[EXISTS_IN_INSERT; EXISTS_IN_GSPEC] THEN STRIP_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_1; SUBSET];
        UNDISCH_TAC
         `!q'. q' IN Q /\ ~(q' = q)
               ==> ~(radical r {a | a IN ring_carrier r /\
                                    !x. x IN group_carrier G
                                        ==> (e:A->B->B) a x IN q'}
                     SUBSET p)` THEN
        DISCH_THEN(MP_TAC o SPEC `q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `radical r (p:A->bool)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RADICAL_MONO THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RADICAL_PRIME_IDEAL; SUBSET_REFL]]]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[primary_submodule; SUBMODULE_IMP_SUBSET; SUBSET];
      ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q':B->bool = q` THENL
     [ASM_SMT_TAC[primary_submodule; submodule]; ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((t:A) IN p)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
    ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM; RING_POW] THEN
    SUBGOAL_THEN `primary_submodule r (G:B group,e:A->B->B) q` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[primary_submodule; FST; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:A`; `x:B`] o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(e:A->B->B) t x IN n` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[]]);;
