(* ========================================================================= *)
(* Cup products in the cohomology of groups.                                 *)
(*                                                                           *)
(* The coefficients of a cup product are paired by a map, not by a tensor    *)
(* product: for G-modules M, N and P over a ring r, a pairing is an          *)
(* r-bilinear map b from M x N to P with b (g x) (g y) = g (b x y)           *)
(* (group_module_pairing r G (M,N,P) (act1,act2,act3) b). For a pairing b,   *)
(* group_cup_cochain G act2 b p q f h is the cup product of a p-cochain f    *)
(* and a q-cochain h, and group_cup_product G P act3 act2 b p q x y is the   *)
(* cup product in H^(p+q)(G,P) of classes x in H^p(G,M) and y in H^q(G,N),   *)
(* the cohomology modules of Algebra/group_cohomology.ml                     *)
(* (Neukirch-Schmidt-Wingberg, Cohomology of Number Fields; Brown,           *)
(* Cohomology of Groups). The file has the Leibniz rule, the bilinearity of  *)
(* the cup product (GROUP_CUP_PRODUCT), its naturality in the coefficients,  *)
(* the rules for restriction, inflation and connecting homomorphisms,        *)
(* associativity (GROUP_CUP_PRODUCT_ASSOC) and graded commutativity          *)
(* (GROUP_CUP_PRODUCT_COMM). The groups of cochains and of classes are       *)
(* written multiplicatively, as in Algebra/modules.ml, and the comments      *)
(* write them additively: a sign (-1)^p of a formula appears in a statement  *)
(* as a distinction of the cases EVEN p, with group_inv in the other case.   *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/group_modules.ml";;
needs "Algebra/group_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Pairings of G-modules. A pairing of G-modules M and N to P is a map b     *)
(* from M x N to P that is r-bilinear and G-equivariant,                     *)
(* b (g x) (g y) = g (b x y) (group_module_pairing). The swapped map         *)
(* (y,x) |-> b x y is a pairing again, and so is a pairing composed with a   *)
(* homomorphism of G-modules into its first argument and one out of its      *)
(* values. Pairings restrict to subgroups and pull back along homomorphisms  *)
(* of groups; for N normal in G a pairing restricts to the N-invariants and  *)
(* is a pairing of modules for G/N there; and for any action of G that makes *)
(* the ring r, as a module over itself, a G-module, evaluation (m,f) |-> f m *)
(* is a pairing of a G-module and its dual module to r.                      *)
(* ------------------------------------------------------------------------- *)

let group_module_pairing = new_definition
 `group_module_pairing (r:A ring) (G:K group)
        (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
        (act1:K->B->B,act2:K->C->C,act3:K->D->D) (b:B->C->D) <=>
        group_module r G M act1 /\ group_module r G N act2 /\
        group_module r G P act3 /\ module_bilinear r (M,N,P) b /\
        (!g x y. g IN group_carrier G /\ x IN group_carrier(FST M) /\
                 y IN group_carrier(FST N)
                 ==> b (act1 g x) (act2 g y) = act3 g (b x y))`;;

let GROUP_MODULE_PAIRING = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 (b:B->C->D).
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> group_module r G M act1 /\ group_module r G N act2 /\
            group_module r G P act3 /\
            (!y. y IN group_carrier(FST N)
                 ==> group_homomorphism (FST M,FST P) (\x. b x y)) /\
            (!x. x IN group_carrier(FST M)
                 ==> group_homomorphism (FST N,FST P) (b x)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> b x y IN group_carrier(FST P)) /\
            (!x x' y. x IN group_carrier(FST M) /\
                      x' IN group_carrier(FST M) /\
                      y IN group_carrier(FST N)
                      ==> b (group_mul (FST M) x x') y =
                          group_mul (FST P) (b x y) (b x' y)) /\
            (!x y y'. x IN group_carrier(FST M) /\
                      y IN group_carrier(FST N) /\
                      y' IN group_carrier(FST N)
                      ==> b x (group_mul (FST N) y y') =
                          group_mul (FST P) (b x y) (b x y')) /\
            (!a x y. a IN ring_carrier r /\ x IN group_carrier(FST M) /\
                     y IN group_carrier(FST N)
                     ==> b (SND M a x) y = SND P a (b x y)) /\
            (!a x y. a IN ring_carrier r /\ x IN group_carrier(FST M) /\
                     y IN group_carrier(FST N)
                     ==> b x (SND N a y) = SND P a (b x y)) /\
            (!g x y. g IN group_carrier G /\ x IN group_carrier(FST M) /\
                     y IN group_carrier(FST N)
                     ==> b (act1 g x) (act2 g y) = act3 g (b x y))`,
  REWRITE_TAC[group_module_pairing; module_bilinear; module_homomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:B`);
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C`);
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`)] THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_PAIRING_SWAP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> group_module_pairing r G (N,M,P) (act2,act1,act3) (\y x. b x y)`,
  REWRITE_TAC[group_module_pairing; module_bilinear] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ETA_AX]);;

let GROUP_MODULE_PAIRING_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (M':E group#(A->E->E)) (P':F group#(A->F->F))
    (act1:K->B->B) act2 act3 (act1':K->E->E) (act3':K->F->F) b g j.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_module r G M' act1' /\ group_module r G P' act3' /\
        group_module_homomorphism r G (M',M) (act1',act1) g /\
        group_module_homomorphism r G (P,P') (act3,act3') j
        ==> group_module_pairing r G (M',N,P') (act1',act2,act3')
              (\m n. j(b (g m) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_bilinear] o
    GEN_REWRITE_RULE I [group_module_pairing]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_module_homomorphism])) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M':E group#(A->E->E)))
        ==> (g:E->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_pairing; module_bilinear] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M':E group#(A->E->E)`; `M:B group#(A->B->B)`;
      `P:D group#(A->D->D)`; `g:E->B`; `\x:B. (b:B->C->D) x y`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M':E group#(A->E->E)`; `P:D group#(A->D->D)`;
      `P':F group#(A->F->F)`; `\x:E. (b:B->C->D) ((g:E->B) x) y`; `j:D->F`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
      `P':F group#(A->F->F)`; `(b:B->C->D) ((g:E->B) x)`; `j:D->F`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:K`; `x:E`; `y:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_PAIRING_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> group_module_pairing r (subgroup_generated G h) (M,N,P)
                                 (act1,act2,act3) b`,
  REWRITE_TAC[group_module_pairing; module_bilinear] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* The pairing pulled back along a homomorphism iv from G' to G. The action  *)
(* of G' on P can be any action act3' that agrees with g |-> act3 (iv g) on  *)
(* the carrier of P.                                                         *)
let GROUP_MODULE_PAIRING_PULLBACK = prove
 (`!r G (G':L group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 act3' (iv:L->K) b.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_homomorphism (G',G) iv /\ group_module r G' P act3' /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST P)
               ==> act3 (iv g) x = act3' g x)
        ==> group_module_pairing r G' (M,N,P)
              ((\g. act1(iv g)),(\g. act2(iv g)),act3') b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_module_pairing; module_bilinear] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN EXISTS_TAC `G:K group` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN EXISTS_TAC `G:K group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:L`; `x:B`; `y:C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(iv:L->K) g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->C->D) x y IN group_carrier(FST(P:D group#(A->D->D)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      try let t = snd(strip_forall(concl th)) in
          is_imp t &&
          name_of(fst(strip_comb(rand t))) = "module_homomorphism" &&
          rand(rand t) = `(b:B->C->D) x`
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_PAIRING_QUOTIENT_GROUP = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b N.
        group_module_pairing r G (M1,M2,P) (act1,act2,act3) b /\
        N normal_subgroup_of G
        ==> group_module_pairing r (quotient_group G N)
             (module_on M1
               (group_invariants (subgroup_generated G N) M1 act1),
              module_on M2
               (group_invariants (subgroup_generated G N) M2 act2),
              module_on P
               (group_invariants (subgroup_generated G N) P act3))
             (group_quotient_action act1,group_quotient_action act2,
              group_quotient_action act3) b`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_module_pairing; module_bilinear] o
    check (fun th -> rand(concl th) = `b:B->C->D`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `!x y. x IN group_invariants (subgroup_generated (G:K group) N)
                                   (M1:B group#(A->B->B)) (act1:K->B->B) /\
          y IN group_invariants (subgroup_generated G N)
                                (M2:C group#(A->C->C)) (act2:K->C->C)
          ==> (b:B->C->D) x y IN
              group_invariants (subgroup_generated G N)
                               (P:D group#(A->D->D)) (act3:K->D->D)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act3:K->D->D) g (b x y) = b ((act1:K->B->B) g x) ((act2:K->C->C) g y)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(act1:K->B->B) g x = x /\ (act2:K->C->C) g y = y`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants (subgroup_generated (G:K group) N)
      (M1:B group#(A->B->B)) (act1:K->B->B) subgroup_of FST M1 /\
    group_invariants (subgroup_generated G N)
      (M2:C group#(A->C->C)) (act2:K->C->C) subgroup_of FST M2 /\
    group_invariants (subgroup_generated G N)
      (P:D group#(A->D->D)) (act3:K->D->D) subgroup_of FST P`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(M1:B group#(A->B->B))`; `SND(M1:B group#(A->B->B))`]
       SUBMODULE_IMP_SUBGROUP));
      MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(M2:C group#(A->C->C))`; `SND(M2:C group#(A->C->C))`]
       SUBMODULE_IMP_SUBGROUP));
      MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(P:D group#(A->D->D))`; `SND(P:D group#(A->D->D))`]
       SUBMODULE_IMP_SUBGROUP))] THEN
    MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_pairing; module_bilinear] THEN
  ASM_SIMP_TAC[REWRITE_RULE[module_on] GROUP_MODULE_QUOTIENT_GROUP; FST; SND;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC
     (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(y:C) IN group_invariants (subgroup_generated (G:K group) N)
                                  (M2:C group#(A->C->C)) (act2:K->C->C)` THEN
      SIMP_TAC[group_invariants; IN_ELIM_THM];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FST;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC
     (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(x:B) IN group_invariants (subgroup_generated (G:K group) N)
                                  (M1:B group#(A->B->B)) (act1:K->B->B)` THEN
      SIMP_TAC[group_invariants; IN_ELIM_THM];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FST;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `x:B`; `y:C`] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`; `N:K->bool`; `k:K`; `(b:B->C->D) x y`]
                  GROUP_QUOTIENT_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`; `N:K->bool`; `k:K`; `y:C`]
                  GROUP_QUOTIENT_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                   `act1:K->B->B`; `N:K->bool`; `k:K`; `x:B`]
                  GROUP_QUOTIENT_ACTION) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_invariants; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_PAIRING_DUAL_EVAL = prove
 (`!r G (M:D group#(A->D->D)) (act:K->D->D) (act':K->A->A).
        group_module r G M act /\ group_module r G (ring_module r) act'
        ==> group_module_pairing r G
             (M,dual_module r M,ring_module r)
             (act,hom_module_action G M act act',act')
             (\(m:D) (f:D->A). f m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->D->D`)) THEN
  REWRITE_TAC[group_module_pairing; module_bilinear] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[dual_module] THEN
    MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:D->A` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:K`; `x:D`; `f:D->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[hom_module_action; RESTRICTION] THEN
    SUBGOAL_THEN `(act:K->D->D) (group_inv G g) (act g x) = x`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV]]);;

(* ------------------------------------------------------------------------- *)
(* The product of a tuple. group_tuple_product G n t is the product          *)
(* t_0 ... t_(n-1) of the first n entries of t: the iterated product         *)
(* (group_product) over the indices below n in their natural order. Merging  *)
(* two adjacent entries (group_tuple_merge) does not change the product; the *)
(* product of a (p+q)-tuple is the product of those of its two parts; the    *)
(* product over a subgroup is the one over G; a homomorphism preserves tuple *)
(* products, and the product modulo a normal subgroup depends only on the    *)
(* cosets of the entries.                                                    *)
(* ------------------------------------------------------------------------- *)

let group_tuple_product = define
 `group_tuple_product (G:K group) 0 (t:num->K) = group_id G /\
  group_tuple_product G (SUC n) t =
        group_mul G (group_tuple_product G n t) (t n)`;;

let GROUP_TUPLE_PRODUCT = prove
 (`!G n (t:num->K).
        (!i. i < n ==> t i IN group_carrier G)
        ==> group_tuple_product G n t IN group_carrier G`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[group_tuple_product; GROUP_ID] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let GROUP_TUPLE_PRODUCT_AS_GROUP_PRODUCT = prove
 (`!G n (t:num->K).
        (!i. i < n ==> t i IN group_carrier G)
        ==> group_tuple_product G n t = group_product G (<=) {i | i < n} t`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[group_tuple_product; LT; EMPTY_GSPEC; GROUP_PRODUCT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[group_tuple_product] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(t:num->K) n IN group_carrier G` MP_TAC THENL
   [ASM_MESON_TAC[LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. {i | i < SUC m} = 0..m` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM(K ALL_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[GROUP_PRODUCT_CLAUSES_NUMSEG; LT; EMPTY_GSPEC;
                  GROUP_PRODUCT_CLAUSES; LE_0] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

let IN_RIGHT_COSET_GROUP_TUPLE_PRODUCT = prove
 (`!G u n (s:num->K) t.
        u normal_subgroup_of G /\
        (!i:num. i < n
                 ==> s i IN group_carrier G /\ t i IN right_coset G u (s i))
        ==> group_tuple_product G n t IN
            right_coset G u (group_tuple_product G n s)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_tuple_product] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; GROUP_ID];
    MATCH_MP_TAC(MESON[GROUP_SETMUL_RIGHT_COSET; IN_GROUP_SETMUL]
     `!G u x y a b:K.
        u normal_subgroup_of G /\
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN right_coset G u a /\ y IN right_coset G u b
        ==> group_mul G x y IN right_coset G u (group_mul G a b)`) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT THEN
      ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`];
      ASM_SIMP_TAC[ARITH_RULE `n < SUC n`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`];
      ASM_SIMP_TAC[ARITH_RULE `n < SUC n`]]]);;

let GROUP_TUPLE_PRODUCT_LE = prove
 (`!G m n (t:num->K).
        m <= n /\ t IN group_tuples G n
        ==> group_tuple_product G m t IN group_carrier G`,
  REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_TUPLE_PRODUCT THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLE_PRODUCT_AGREE = prove
 (`!G n (s:num->K) t.
        (!i. i < n ==> s i = t i)
        ==> group_tuple_product G n s = group_tuple_product G n t`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[group_tuple_product] THEN
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let GROUP_TUPLE_PRODUCT_SUC_LEFT = prove
 (`!G n (t:num->K).
        (!i. i < SUC n ==> t i IN group_carrier G)
        ==> group_tuple_product G (SUC n) t =
            group_mul G (t 0) (group_tuple_product G n (t o SUC))`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[group_tuple_product] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; LT_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  ONCE_REWRITE_TAC[group_tuple_product] THEN ASM_REWRITE_TAC[o_THM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_TUPLE_PRODUCT) THEN
  REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLE_PRODUCT_MERGE = prove
 (`!G n k (t:num->K).
        k < n /\ (!i. i < SUC n ==> t i IN group_carrier G)
        ==> group_tuple_product G n (group_tuple_merge G k t) =
            group_tuple_product G (SUC n) t`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[group_tuple_product] THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `group_tuple_product G n (group_tuple_merge G n (t:num->K)) =
      group_tuple_product G n t`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_AGREE THEN
      SIMP_TAC[group_tuple_merge];
      ALL_TAC] THEN
    REWRITE_TAC[group_tuple_merge; LT_REFL] THEN
    ONCE_REWRITE_TAC[group_tuple_product] THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_TUPLE_PRODUCT) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `t:num->K`]) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[group_tuple_merge] THEN
  SUBGOAL_THEN `~(n < k) /\ ~(n:num = k)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let GROUP_TUPLE_PRODUCT_ADD = prove
 (`!G m n (t:num->K).
        (!i. i < m + n ==> t i IN group_carrier G)
        ==> group_tuple_product G (m + n) t =
            group_mul G (group_tuple_product G m t)
                        (group_tuple_product G n (\i. t(m + i)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; group_tuple_product] THEN REPEAT STRIP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    MATCH_MP_TAC GROUP_TUPLE_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_TUPLE_PRODUCT) THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let GROUP_TUPLE_PRODUCT_SUBGROUP_GENERATED = prove
 (`!G h n (t:num->K).
        group_tuple_product (subgroup_generated G h) n t =
        group_tuple_product G n t`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_tuple_product; CONJUNCT2 SUBGROUP_GENERATED]);;

let GROUP_TUPLE_PRODUCT_HOMOMORPHISM = prove
 (`!G H (u:K->L) n t.
        group_homomorphism (G,H) u /\ (!i. i < n ==> t i IN group_carrier G)
        ==> group_tuple_product H n (u o t) = u(group_tuple_product G n t)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_tuple_product] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_homomorphism]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TUPLE_PRODUCT THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cup product of cochains. For a p-cochain f and a q-cochain h it is    *)
(* the (p+q)-cochain (group_cup_cochain)                                     *)
(*                                                                           *)
(*   (f u h)(t) = b (f(t_0,...,t_(p-1))) ((t_0...t_(p-1)) h(t_p,...)),       *)
(*                                                                           *)
(* the inhomogeneous form of the product a(s_0,...,s_p) b(s_p,...,s_(p+q))   *)
(* of homogeneous cochains, with no sign. With a coboundary                  *)
(* (du)(x) = (-1)^(n+1) u(dx) the bar formula takes a sign (-1)^(pq); with   *)
(* the coboundary of Algebra/group_cohomology.ml, which has no such sign,    *)
(* the product without sign satisfies the Leibniz rule. The cup product of   *)
(* cochains is r-bilinear.                                                   *)
(* ------------------------------------------------------------------------- *)

let group_cup_cochain = new_definition
 `group_cup_cochain (G:K group) (act:K->C->C) (b:B->C->D) p q
                    (f:(num->K)->B) (h:(num->K)->C) =
        RESTRICTION (group_tuples G (p + q))
         (\t. b (f t) (act (group_tuple_product G p t) (h (\i. t(p + i)))))`;;

let GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_carrier(FST(group_cochains G M p)) /\
        h IN group_carrier(FST(group_cochains G N q))
        ==> group_cup_cochain G act2 b p q f h IN
            group_carrier(FST(group_cochains G P (p + q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cup_cochain] THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN CONJ_TAC THENL
   [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
    SUBGOAL_THEN `group_tuple_product G p (t:num->K) IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `p + q:num` THEN
      ASM_REWRITE_TAC[LE_ADD];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`s:num->K`; `t:num->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:(num->K)->B) s = f t /\
      group_tuple_product G p (s:num->K) = group_tuple_product G p t /\
      (h:(num->K)->C) (\i. s(p + i)) = h (\i. t(p + i))`
     (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC;
      MATCH_MP_TAC GROUP_TUPLE_PRODUCT_AGREE;
      FIRST_X_ASSUM MATCH_MP_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        h IN group_carrier(FST(group_cochains G N q))
        ==> module_homomorphism r
             (group_cochains G M p,group_cochains G P (p + q))
             (\f. group_cup_cochain G act2 b p q f h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  MP_TAC(ISPECL [`G:K group`; `P:D group#(A->D->D)`;
                 `p + q:num`] GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `p:num`] GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; group_cup_cochain; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_TUPLE_PRODUCT_LE o
              CONJ (ARITH_RULE `p:num <= p + q`)) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_carrier(FST(group_cochains G M p))
        ==> module_homomorphism r
             (group_cochains G N q,group_cochains G P (p + q))
             (group_cup_cochain G act2 b p q f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  MP_TAC(ISPECL [`G:K group`; `P:D group#(A->D->D)`;
                 `p + q:num`] GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`G:K group`; `N:C group#(A->C->C)`;
                 `q:num`] GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; group_cup_cochain; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_TUPLE_PRODUCT_LE o
              CONJ (ARITH_RULE `p:num <= p + q`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Leibniz rule:                                                         *)
(*                                                                           *)
(*   d(f u h) = df u h + (-1)^p f u dh,                                      *)
(*                                                                           *)
(* written in the group of cochains as d(f u h) = (df u h) (f u dh) for even *)
(* p and (df u h) (f u dh)^-1 for odd p. Both sides are evaluated at a tuple *)
(* t. The first term of d(f u h) is                                          *)
(* b (t_0 f(t_1,...)) (t_0...t_p h(t_(p+1),...)). The sum over the merged    *)
(* tuples splits at p: the merges at k < p give the terms of df u h, and     *)
(* those at k = p + j give the terms of f u dh with the signs shifted by p;  *)
(* in the expansions of df u h and f u dh at t, the last term of df cancels  *)
(* the first term of f u dh. So the cup of two cocycles is a cocycle, and    *)
(* the cup of a coboundary and a cocycle, in either order, is a coboundary.  *)
(* ------------------------------------------------------------------------- *)

let GROUP_COBOUNDARY_CUP_COCHAIN = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_carrier(FST(group_cochains G M p)) /\
        h IN group_carrier(FST(group_cochains G N q))
        ==> group_coboundary G P act3 (p + q)
             (group_cup_cochain G act2 b p q f h) =
            group_mul (FST(group_cochains G P (SUC(p + q))))
             (group_cup_cochain G act2 b (SUC p) q
               (group_coboundary G M act1 p f) h)
             (if EVEN p
              then group_cup_cochain G act2 b p (SUC q) f
                    (group_coboundary G N act2 q h)
              else group_inv (FST(group_cochains G P (SUC(p + q))))
                    (group_cup_cochain G act2 b p (SUC q) f
                      (group_coboundary G N act2 q h)))`,
  let lemma1 = prove
   (`!G e a s s' b c c':A.
          abelian_group G /\
          a IN group_carrier G /\ s IN group_carrier G /\
          b IN group_carrier G /\ c IN group_carrier G /\
          s' = s /\ c' = (if e then c else group_inv G c)
          ==> group_mul G a (group_mul G s' c') =
              group_mul G
               (group_mul G a (group_mul G s (if e then group_inv G b else b)))
               (if e then group_mul G b c else group_inv G (group_mul G b c))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `e:bool` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G a (group_mul G s c) =
        group_mul G (group_mul G a (group_mul G s (group_inv G b)))
                    (group_mul G b (c:A))`);
      SUBGOAL_THEN `group_mul G b c = group_mul G c (b:A)` SUBST1_TAC THENL
       [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul G a (group_mul G s (group_inv G c)) =
        group_mul G (group_mul G a (group_mul G s b))
                    (group_inv G (group_mul G c (b:A)))`)] THEN
    ASM_REWRITE_TAC[]) in
  let lemma2 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
      (act1:K->B->B) act2 act3 b p q f h t.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          f IN group_carrier(FST(group_cochains G M p)) /\
          h IN group_carrier(FST(group_cochains G N q)) /\
          t IN group_tuples G (SUC(p + q))
          ==> act3 (t 0) (group_cup_cochain G act2 b p q f h (t o SUC)) =
              b (act1 (t 0) (f(t o SUC)))
                (act2 (group_tuple_product G (SUC p) t)
                      (h (\i. t(SUC(p + i)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_TUPLE_PRODUCT_LE o
                CONJ (ARITH_RULE `p:num <= p + q`)) THEN
    ASM_REWRITE_TAC[group_cup_cochain; RESTRICTION] THEN
    SUBGOAL_THEN
     `group_tuple_product G (SUC p) (t:num->K) =
      group_mul G (t 0) (group_tuple_product G p (t o SUC))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_SUC_LEFT THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC(p + q))` THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\i. (t:num->K)(SUC(p + i))) = (\i. (t o SUC)(p + i))`
    SUBST1_TAC THENL [REWRITE_TAC[o_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[]) in
  let lemma3 = prove
   (`!G (act:K->C->C) (b:B->C->D) p q f h t k.
          t IN group_tuples G (SUC(p + q)) /\ k < p
          ==> group_cup_cochain G act b p q f h (group_tuple_merge G k t) =
              b (f(group_tuple_merge G k t))
                (act (group_tuple_product G (SUC p) t)
                     (h (\i. t(SUC(p + i)))))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[group_cup_cochain; RESTRICTION;
                 GROUP_TUPLE_MERGE_IN_GROUP_TUPLES] THEN
    AP_TERM_TAC THEN BINOP_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_MERGE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC(p + q))` THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; group_tuple_merge] THEN
      X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN `~(p + i < k) /\ ~(p + i:num = k)`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC]) in
  let lemma4 = prove
   (`!G (M:B group#(A->B->B)) (act:K->C->C) (b:B->C->D) p q f h t j.
          f IN group_carrier(FST(group_cochains G M p)) /\
          t IN group_tuples G (SUC(p + q))
          ==> group_cup_cochain G act b p q f h
               (group_tuple_merge G (p + j) t) =
              b (f t) (act (group_tuple_product G p t)
                           (h (group_tuple_merge G j (\i. t(p + i)))))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[group_cup_cochain; RESTRICTION;
                 GROUP_TUPLE_MERGE_IN_GROUP_TUPLES] THEN
    SUBGOAL_THEN `!i. i < p ==> group_tuple_merge G (p + j) t i = (t:num->K) i`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_tuple_merge] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `i:num < p + j` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    BINOP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_AGREE THEN FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; group_tuple_merge; LT_ADD_LCANCEL;
                  EQ_ADD_LCANCEL; ADD_CLAUSES]]) in
  let lemma5 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
      (act1:K->B->B) act2 act3 b p q f h t.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          f IN group_carrier(FST(group_cochains G M p)) /\
          h IN group_carrier(FST(group_cochains G N q)) /\
          t IN group_tuples G (SUC(p + q))
          ==> group_cup_cochain G act2 b (SUC p) q
                (group_coboundary G M act1 p f) h t =
              group_mul (FST P)
               (b (act1 (t 0) (f(t o SUC)))
                  (act2 (group_tuple_product G (SUC p) t)
                        (h (\i. t(SUC(p + i))))))
               (group_mul (FST P)
                 (group_sum (FST P) {k | k < p}
                   (\k. if EVEN k
                        then group_inv (FST P)
                              (b (f(group_tuple_merge G k t))
                                 (act2 (group_tuple_product G (SUC p) t)
                                       (h (\i. t(SUC(p + i))))))
                        else b (f(group_tuple_merge G k t))
                               (act2 (group_tuple_product G (SUC p) t)
                                     (h (\i. t(SUC(p + i)))))))
                 (if EVEN p
                  then group_inv (FST P)
                        (b (f t) (act2 (group_tuple_product G (SUC p) t)
                                       (h (\i. t(SUC(p + i))))))
                  else b (f t) (act2 (group_tuple_product G (SUC p) t)
                                     (h (\i. t(SUC(p + i)))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    SUBGOAL_THEN
     `abelian_group(FST(M:B group#(A->B->B))) /\
      abelian_group(FST(P:D group#(A->D->D)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    MP_TAC(ISPECL [`G:K group`; `SUC p`; `q:num`; `t:num->K`]
                  GROUP_TUPLES_ADD) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC] o
      check (fun th -> concl th = `(t:num->K) IN group_tuples G (SUC p)`)) THEN
    SUBGOAL_THEN `group_tuple_product G (SUC p) (t:num->K) IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `SUC p` THEN
      ASM_REWRITE_TAC[LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[group_cup_cochain; RESTRICTION; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY; GROUP_SUM] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`FST(M:B group#(A->B->B))`; `FST(P:D group#(A->D->D))`; `p:num`;
      `\x. (b:B->C->D) x
            (act2 (group_tuple_product G (SUC p) t)
                  ((h:(num->K)->C) (\i. (t:num->K)(SUC(p + i)))))`;
      `\k. (f:(num->K)->B)(group_tuple_merge (G:K group) k t)`]
     ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_RIGHT o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN TRY(MATCH_MP_TAC GROUP_INV) THEN
      ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
    SUBGOAL_THEN `(f:(num->K)->B)(group_tuple_merge G p t) = f t`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[group_tuple_merge]) in
  let lemma6 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
      (act1:K->B->B) act2 act3 b p q f h t.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          f IN group_carrier(FST(group_cochains G M p)) /\
          h IN group_carrier(FST(group_cochains G N q)) /\
          t IN group_tuples G (SUC(p + q))
          ==> group_cup_cochain G act2 b p (SUC q) f
                (group_coboundary G N act2 q h) t =
              group_mul (FST P)
               (b (f t) (act2 (group_tuple_product G (SUC p) t)
                              (h (\i. t(SUC(p + i))))))
               (group_sum (FST P) (0..q)
                 (\j. if EVEN j
                      then group_inv (FST P)
                            (b (f t)
                               (act2 (group_tuple_product G p t)
                                     (h (group_tuple_merge G j
                                          (\i. t(p + i))))))
                      else b (f t)
                             (act2 (group_tuple_product G p t)
                                   (h (group_tuple_merge G j
                                        (\i. t(p + i)))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    SUBGOAL_THEN
     `abelian_group(FST(N:C group#(A->C->C))) /\
      abelian_group(FST(P:D group#(A->D->D)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> group_homomorphism (FST(N:C group#(A->C->C)),FST N)
                                 ((act2:K->C->C) g)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_module (r:A ring) (G:K group) (N:C group#(A->C->C))
                                (act2:K->C->C)` THEN
      SIMP_TAC[group_module; module_homomorphism];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    MP_TAC(ISPECL [`G:K group`; `SUC p`; `q:num`; `t:num->K`]
                  GROUP_TUPLES_ADD) THEN
    MP_TAC(ISPECL [`G:K group`; `p:num`; `SUC q`; `t:num->K`]
                  GROUP_TUPLES_ADD) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:num->K) p IN group_carrier G /\
      group_tuple_product G p t IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC(p + q))` THEN
        REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN
        ARITH_TAC;
        MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B))) /\
      (act2:K->C->C) (group_tuple_product G p t)
       (act2 ((t:num->K) p) ((h:(num->K)->C) (\i. t(SUC(p + i))))) IN
      group_carrier(FST(N:C group#(A->C->C)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_cup_cochain; RESTRICTION; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY] THEN
    REWRITE_TAC[o_DEF; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`FST(N:C group#(A->C->C))`; `FST(N:C group#(A->C->C))`; `q:num`;
      `(act2:K->C->C) (group_tuple_product G p t)`;
      `\k. (h:(num->K)->C)
            (group_tuple_merge (G:K group) k (\i. (t:num->K)(p + i)))`]
     ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`FST(N:C group#(A->C->C))`; `FST(P:D group#(A->D->D))`; `q:num`;
      `(b:B->C->D) ((f:(num->K)->B) t)`;
      `\k. (act2:K->C->C) (group_tuple_product G p t)
            ((h:(num->K)->C)
             (group_tuple_merge (G:K group) k (\i. (t:num->K)(p + i))))`]
     ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CONJUNCT2 group_tuple_product] THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN `abelian_group(FST(P:D group#(A->D->D)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`]
   GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN
  MP_TAC(ASSUME
   `(h:(num->K)->C) IN
    group_carrier(FST(group_cochains G (N:C group#(A->C->C)) q))`) THEN
  MP_TAC(ASSUME
   `(f:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) p))`) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `P:D group#(A->D->D)`;
                 `SUC(p + q)`] GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [group_coboundary] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  REWRITE_TAC[COND_RATOR; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC] o
    check (fun th ->
      concl th = `(t:num->K) IN group_tuples G (SUC(p + q))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD o
    check (fun th ->
      concl th = `((t:num->K) o SUC) IN group_tuples G (p + q)`)) THEN
  MP_TAC(ISPECL [`G:K group`; `SUC p`; `q:num`; `t:num->K`]
                GROUP_TUPLES_ADD) THEN
  MP_TAC(ISPECL [`G:K group`; `p:num`; `SUC q`; `t:num->K`]
                GROUP_TUPLES_ADD) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_tuple_product G p (t:num->K) IN group_carrier G /\
    group_tuple_product G (SUC p) t IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN
    EXISTS_TAC `SUC(p + q)` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B))) /\
    act1 ((t:num->K) 0) (f(t o SUC)) IN group_carrier(FST M) /\
    (act2:K->C->C) (group_tuple_product G (SUC p) t)
     ((h:(num->K)->C) (\i. t(SUC(p + i)))) IN
    group_carrier(FST(N:C group#(A->C->C))) /\
    (!k. h (group_tuple_merge G k (\i. t(p + i))) IN group_carrier(FST N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`;
    `t:num->K`] lemma2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`;
    `t:num->K`] lemma5) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`;
    `t:num->K`] lemma6) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_ADD o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
  MATCH_MP_TAC lemma1 THEN
  REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[GROUP_SUM] THEN NO_TAC) THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[lemma3];
    MP_TAC(ISPECL
     [`G:K group`; `M:B group#(A->B->B)`; `act2:K->C->C`;
      `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`;
      `t:num->K`] lemma4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_SIGNED_OFFSET THEN ASM_SIMP_TAC[]]);;

let GROUP_CUP_COCHAIN_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_cocycles G M act1 p /\ h IN group_cocycles G N act2 q
        ==> group_cup_cochain G act2 b p q f h IN
            group_cocycles G P act3 (p + q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`; `f:(num->K)->B`; `h:(num->K)->C`]
   GROUP_COBOUNDARY_CUP_COCHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `SUC p`; `q:num`; `h:(num->K)->C`]
   MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `SUC q`; `f:(num->K)->B`]
   MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT) THEN
  ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_CLAUSES; GROUP_INV_ID; COND_ID] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let GROUP_CUP_COCHAIN_COBOUNDARIES_LEFT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_coboundaries G M act1 p /\ h IN group_cocycles G N act2 q
        ==> group_cup_cochain G act2 b p q f h IN
            group_coboundaries G P act3 (p + q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  UNDISCH_TAC
   `(h:(num->K)->C) IN group_cocycles G (N:C group#(A->C->C)) act2 q` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
   (SPEC `p:num` num_CASES) THENL
   [UNDISCH_TAC
     `(f:(num->K)->B) IN
      group_coboundaries G (M:B group#(A->B->B)) (act1:K->B->B) 0` THEN
    REWRITE_TAC[group_coboundaries; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `0`; `q:num`;
      `h:(num->K)->C`] MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    EXISTS_TAC `r:A ring` THEN
    EXISTS_TAC
     `SND(group_cochains (G:K group) (P:D group#(A->D->D)) (0 + q))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_GROUP_COBOUNDARIES THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:(num->K)->B) IN
    group_coboundaries G (M:B group#(A->B->B)) (act1:K->B->B) (SUC n)` THEN
  REWRITE_TAC[group_coboundaries; group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(num->K)->B`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ADD_CLAUSES; group_coboundaries; group_image; IN_IMAGE] THEN
  EXISTS_TAC `group_cup_cochain G (act2:K->C->C) (b:B->C->D) n q g h` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `n:num`; `q:num`; `g:(num->K)->B`; `h:(num->K)->C`]
   GROUP_COBOUNDARY_CUP_COCHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `n:num`; `SUC q`; `g:(num->K)->B`]
   MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT) THEN
  ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_CLAUSES; GROUP_INV_ID; COND_ID] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
  REWRITE_TAC[ARITH_RULE `SUC(n + q) = SUC n + q`] THEN
  MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `act1:K->B->B`; `act3:K->D->D`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
  ASM_SMT_TAC[]);;

let GROUP_CUP_COCHAIN_COBOUNDARIES_RIGHT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_cocycles G M act1 p /\ h IN group_coboundaries G N act2 q
        ==> group_cup_cochain G act2 b p q f h IN
            group_coboundaries G P act3 (p + q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  UNDISCH_TAC
   `(f:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B)) act1 p` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
   (SPEC `q:num` num_CASES) THENL
   [UNDISCH_TAC
     `(h:(num->K)->C) IN
      group_coboundaries G (N:C group#(A->C->C)) (act2:K->C->C) 0` THEN
    REWRITE_TAC[group_coboundaries; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `0`;
      `f:(num->K)->B`] MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    EXISTS_TAC `r:A ring` THEN
    EXISTS_TAC
     `SND(group_cochains (G:K group) (P:D group#(A->D->D)) (p + 0))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_GROUP_COBOUNDARIES THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(h:(num->K)->C) IN
    group_coboundaries G (N:C group#(A->C->C)) (act2:K->C->C) (SUC n)` THEN
  REWRITE_TAC[group_coboundaries; group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(num->K)->C`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `group_coboundaries G P (act3:K->D->D) (SUC(p + n)) subgroup_of
    FST(group_cochains (G:K group) (P:D group#(A->D->D)) (SUC(p + n)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN EXISTS_TAC `r:A ring` THEN
    EXISTS_TAC
     `SND(group_cochains (G:K group) (P:D group#(A->D->D)) (SUC(p + n)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_GROUP_COBOUNDARIES THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coboundary G P (act3:K->D->D) (p + n)
     (group_cup_cochain G (act2:K->C->C) (b:B->C->D) p n f k) IN
    group_coboundaries G (P:D group#(A->D->D)) act3 (SUC(p + n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_coboundaries; group_image] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C) (b:B->C->D) p (SUC n) f
     (group_coboundary G (N:C group#(A->C->C)) act2 n k) IN
    group_carrier(FST(group_cochains G (P:D group#(A->D->D)) (SUC(p + n))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC(p + n) = p + SUC n`] THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`; `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `n:num`; `f:(num->K)->B`; `k:(num->K)->C`]
   GROUP_COBOUNDARY_CUP_COCHAIN) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `SUC p`; `n:num`; `k:(num->K)->C`]
   MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT) THEN
  ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_CASES_TAC `EVEN p` THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV] THEN
  DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `group_inv (FST(group_cochains (G:K group) (P:D group#(A->D->D))
                                    (SUC(p + n))))`) THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cup product on cohomology. By the Leibniz rule the class [f u h]      *)
(* depends only on the classes x of f and y of h; it is                      *)
(* x u y = group_cup_product G P act3 act2 b p q x y, defined with chosen    *)
(* elements of x and y, where P with act3 is the module of the values of b   *)
(* and act2 is the action on N. With one argument fixed it is the map        *)
(* induced on quotients by the cup product of cochains with a fixed cocycle; *)
(* so it is r-linear in each argument, with [f] u [h] = [f u h] for cocycles *)
(* f and h.                                                                  *)
(* ------------------------------------------------------------------------- *)

let group_cup_product = new_definition
 `group_cup_product (G:K group) (P:D group#(A->D->D)) (act3:K->D->D)
                    (act2:K->C->C) (b:B->C->D) p q
                    (x:((num->K)->B)->bool) (y:((num->K)->C)->bool) =
        group_cohomology_class G P act3 (p + q)
         (group_cup_cochain G act2 b p q (@f. f IN x) (@h. h IN y))`;;

let GROUP_CUP_PRODUCT_LEFT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        h IN group_cocycles G N act2 q
        ==> module_homomorphism r
             (group_cohomology G M act1 p,group_cohomology G P act3 (p + q))
             (\x. group_cohomology_class G P act3 (p + q)
                   (group_cup_cochain G act2 b p q (@f. f IN x) h)) /\
            !f. f IN group_cocycles G M act1 p
                ==> group_cohomology_class G P act3 (p + q)
                     (group_cup_cochain G act2 b p q
                       (@f'. f' IN group_cohomology_class G M act1 p f) h) =
                    group_cohomology_class G P act3 (p + q)
                     (group_cup_cochain G act2 b p q f h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  REWRITE_TAC[group_cohomology; module_on; GROUP_COHOMOLOGY_CLASS_ALT] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST(group_cochains (G:K group) (M:B group#(A->B->B))
                                            p))
                        (group_cocycles G M (act1:K->B->B) p)`;
    `SND(group_cochains (G:K group) (M:B group#(A->B->B)) p)`;
    `group_coboundaries (G:K group) (M:B group#(A->B->B)) (act1:K->B->B) p`;
    `subgroup_generated (FST(group_cochains (G:K group) (P:D group#(A->D->D))
                                            (p + q)))
                        (group_cocycles G P (act3:K->D->D) (p + q))`;
    `SND(group_cochains (G:K group) (P:D group#(A->D->D)) (p + q))`;
    `group_coboundaries (G:K group) (P:D group#(A->D->D)) (act3:K->D->D)
                        (p + q)`;
    `\f. group_cup_cochain (G:K group) (act2:K->C->C) (b:B->C->D) p q f
                           (h:(num->K)->C)`]
   MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `p:num` o MATCH_MP SUBGROUP_GROUP_COCYCLES o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[module_on]
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated
           (FST(group_cochains (G:K group) (M:B group#(A->B->B)) p))
           (group_cocycles G M (act1:K->B->B) p),
          SND(group_cochains (G:K group) (M:B group#(A->B->B)) p))`;
        `group_cochains (G:K group) (P:D group#(A->D->D)) (p + q)`;
        `group_cocycles (G:K group) (P:D group#(A->D->D)) (act3:K->D->D)
                        (p + q)`;
        `\f. group_cup_cochain (G:K group) (act2:K->C->C) (b:B->C->D) p q f
                               (h:(num->K)->C)`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC
          (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT THEN
        MAP_EVERY EXISTS_TAC
         [`N:C group#(A->C->C)`; `act1:K->B->B`; `act3:K->D->D`] THEN
        UNDISCH_TAC `(h:(num->K)->C) IN group_cocycles G
                       (N:C group#(A->C->C)) act2 q` THEN
        ASM_SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
          `act1:K->B->B`] THEN
        ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_CUP_COCHAIN_COBOUNDARIES_LEFT THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `act1:K->B->B`] THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_CUP_PRODUCT_RIGHT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q f.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_cocycles G M act1 p
        ==> module_homomorphism r
             (group_cohomology G N act2 q,group_cohomology G P act3 (p + q))
             (\y. group_cohomology_class G P act3 (p + q)
                   (group_cup_cochain G act2 b p q f (@h. h IN y))) /\
            !h. h IN group_cocycles G N act2 q
                ==> group_cohomology_class G P act3 (p + q)
                     (group_cup_cochain G act2 b p q f
                       (@h'. h' IN group_cohomology_class G N act2 q h)) =
                    group_cohomology_class G P act3 (p + q)
                     (group_cup_cochain G act2 b p q f h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  REWRITE_TAC[group_cohomology; module_on; GROUP_COHOMOLOGY_CLASS_ALT] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST(group_cochains (G:K group) (N:C group#(A->C->C))
                                            q))
                        (group_cocycles G N (act2:K->C->C) q)`;
    `SND(group_cochains (G:K group) (N:C group#(A->C->C)) q)`;
    `group_coboundaries (G:K group) (N:C group#(A->C->C)) (act2:K->C->C) q`;
    `subgroup_generated (FST(group_cochains (G:K group) (P:D group#(A->D->D))
                                            (p + q)))
                        (group_cocycles G P (act3:K->D->D) (p + q))`;
    `SND(group_cochains (G:K group) (P:D group#(A->D->D)) (p + q))`;
    `group_coboundaries (G:K group) (P:D group#(A->D->D)) (act3:K->D->D)
                        (p + q)`;
    `group_cup_cochain (G:K group) (act2:K->C->C) (b:B->C->D) p q
                       (f:(num->K)->B)`]
   MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `q:num` o MATCH_MP SUBGROUP_GROUP_COCYCLES o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[module_on]
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated
           (FST(group_cochains (G:K group) (N:C group#(A->C->C)) q))
           (group_cocycles G N (act2:K->C->C) q),
          SND(group_cochains (G:K group) (N:C group#(A->C->C)) q))`;
        `group_cochains (G:K group) (P:D group#(A->D->D)) (p + q)`;
        `group_cocycles (G:K group) (P:D group#(A->D->D)) (act3:K->D->D)
                        (p + q)`;
        `group_cup_cochain (G:K group) (act2:K->C->C) (b:B->C->D) p q
                           (f:(num->K)->B)`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC
          (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT THEN
        MAP_EVERY EXISTS_TAC
         [`M:B group#(A->B->B)`; `act1:K->B->B`; `act3:K->D->D`] THEN
        UNDISCH_TAC `(f:(num->K)->B) IN group_cocycles G
                       (M:B group#(A->B->B)) act1 p` THEN
        ASM_SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
          `act1:K->B->B`] THEN
        ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_CUP_COCHAIN_COBOUNDARIES_RIGHT THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `act1:K->B->B`] THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_CUP_PRODUCT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> (!y. y IN group_carrier(FST(group_cohomology G N act2 q))
                 ==> module_homomorphism r
                      (group_cohomology G M act1 p,
                       group_cohomology G P act3 (p + q))
                      (\x. group_cup_product G P act3 act2 b p q x y)) /\
            (!x. x IN group_carrier(FST(group_cohomology G M act1 p))
                 ==> module_homomorphism r
                      (group_cohomology G N act2 q,
                       group_cohomology G P act3 (p + q))
                      (\y. group_cup_product G P act3 act2 b p q x y)) /\
            (!f h. f IN group_cocycles G M act1 p /\
                   h IN group_cocycles G N act2 q
                   ==> group_cup_product G P act3 act2 b p q
                        (group_cohomology_class G M act1 p f)
                        (group_cohomology_class G N act2 q h) =
                       group_cohomology_class G P act3 (p + q)
                        (group_cup_cochain G act2 b p q f h))`,
  let representative =
    (GEN_ALL o DISCH_ALL o CONJUNCT1 o UNDISCH o SPEC_ALL)
    GROUP_COHOMOLOGY_REPRESENTATIVE in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  REWRITE_TAC[group_cup_product] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:((num->K)->C)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`;
      `@h:(num->K)->C. h IN y`] GROUP_CUP_PRODUCT_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC representative THEN
      ASM_SMT_TAC[];
      SIMP_TAC[]];
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`;
      `@f:(num->K)->B. f IN x`] GROUP_CUP_PRODUCT_RIGHT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC representative THEN
      ASM_SMT_TAC[];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:(num->K)->B`; `h:(num->K)->C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`;
      `@h':(num->K)->C.
          h' IN group_cohomology_class (G:K group) (N:C group#(A->C->C))
                 (act2:K->C->C) q h`]
     GROUP_CUP_PRODUCT_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC representative THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
        check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `h:(num->K)->C` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th])] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`;
      `f:(num->K)->B`] GROUP_CUP_PRODUCT_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th])]);;

let GROUP_CUP_PRODUCT_IN_GROUP_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q x y.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        x IN group_carrier(FST(group_cohomology G M act1 p)) /\
        y IN group_carrier(FST(group_cohomology G N act2 q))
        ==> group_cup_product G P act3 act2 b p q x y IN
            group_carrier(FST(group_cohomology G P act3 (p + q)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:((num->K)->C)->bool` o CONJUNCT1 o
    SPECL [`p:num`; `q:num`] o MATCH_MP GROUP_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
             MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Naturality in the coefficients, and degree 0. The cup product commutes    *)
(* with the maps induced by homomorphisms of G-modules u from M to M', v     *)
(* from N to N' and w from P to P' with w (b x y) = b' (u x) (v y): on       *)
(* cochains, and on cohomology, w_*(x u y) = u_* x u v_* y. In degree 0 a    *)
(* class is that of a constant cochain with an invariant value, and the cup  *)
(* product is b applied pointwise: m u h = (t |-> b m (h t)) and             *)
(* f u n = (t |-> b (f t) n) on cochains, the same for classes, and          *)
(* (m,n) |-> b m n from H^0 x H^0 to H^0.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_COCHAIN_MAP_CUP_COCHAIN = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (N':F group#(A->F->F)) (act1:K->B->B) act2 act3 act2' b (b':E->F->H)
    u v w p q f h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_module_homomorphism r G (N,N') (act2,act2') v /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> w(b x y) = b' (u x) (v y)) /\
        f IN group_carrier(FST(group_cochains G M p)) /\
        h IN group_carrier(FST(group_cochains G N q))
        ==> group_cochain_map G (p + q) w
             (group_cup_cochain G act2 b p q f h) =
            group_cup_cochain G act2' b' p q
             (group_cochain_map G p u f) (group_cochain_map G q v h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b:B->C->D`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_module_homomorphism; IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  REWRITE_TAC[group_cochain_map; group_cup_cochain; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_TUPLE_PRODUCT_LE o
              CONJ (ARITH_RULE `p:num <= p + q`)) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let GROUP_COHOMOLOGY_MAP_CUP_PRODUCT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (M':E group#(A->E->E)) (N':F group#(A->F->F)) (P':H group#(A->H->H))
    (act1:K->B->B) act2 act3 (act1':K->E->E) act2' act3' b b' u v w
    p q x y.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_module_pairing r G (M',N',P') (act1',act2',act3') b' /\
        group_module_homomorphism r G (M,M') (act1,act1') u /\
        group_module_homomorphism r G (N,N') (act2,act2') v /\
        group_module_homomorphism r G (P,P') (act3,act3') w /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> w(b x y) = b' (u x) (v y)) /\
        x IN group_carrier(FST(group_cohomology G M act1 p)) /\
        y IN group_carrier(FST(group_cohomology G N act2 q))
        ==> group_cohomology_map G P' act3' (p + q) w
             (group_cup_product G P act3 act2 b p q x y) =
            group_cup_product G P' act3' act2' b' p q
             (group_cohomology_map G M' act1' p u x)
             (group_cohomology_map G N' act2' q v y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b:B->C->D`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b':E->F->H`)) THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_cohomology G (M:B group#(A->B->B)) act1 p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->C)->bool) IN
    group_carrier(FST(group_cohomology G (N:C group#(A->C->C)) act2 q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C) (b:B->C->D) p q f h IN
    group_cocycles G (P:D group#(A->D->D)) (act3:K->D->D) (p + q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cochain_map (G:K group) p (u:B->E) (f:(num->K)->B) IN
    group_cocycles G (M':E group#(A->E->E)) (act1':K->E->E) p /\
    group_cochain_map G q (v:C->F) (h:(num->K)->C) IN
    group_cocycles G (N':F group#(A->F->F)) (act2':K->F->F) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_COCHAIN_MAP_COCYCLES THENL
     [MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `act1:K->B->B`];
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `N:C group#(A->C->C)`; `act2:K->C->C`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`] GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M':E group#(A->E->E)`;
    `N':F group#(A->F->F)`; `P':H group#(A->H->H)`; `act1':K->E->E`;
    `act2':K->F->F`; `act3':K->H->H`; `b':E->F->H`; `p:num`; `q:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act1:K->B->B`;
    `M':E group#(A->E->E)`; `act1':K->E->E`; `u:B->E`; `p:num`]
   GROUP_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act2:K->C->C`;
    `N':F group#(A->F->F)`; `act2':K->F->F`; `v:C->F`; `q:num`]
   GROUP_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`; `act3:K->D->D`;
    `P':H group#(A->H->H)`; `act3':K->H->H`; `w:D->H`; `p + q:num`]
   GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_COCHAIN_MAP_CUP_COCHAIN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `N':F group#(A->F->F)`; `act1:K->B->B`;
    `act3:K->D->D`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_cocycles; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CUP_COCHAIN_0_LEFT = prove
 (`!r G (N:C group#(A->C->C)) (act:K->C->C) (b:B->C->D) q m h.
        group_module r G N act /\
        h IN group_carrier(FST(group_cochains G N q))
        ==> group_cup_cochain G act b 0 q (\t. m) h =
            RESTRICTION (group_tuples G q) (\t. b m (h t))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN STRIP_TAC THEN
  REWRITE_TAC[group_cup_cochain; ADD_CLAUSES; group_tuple_product; ETA_AX;
              RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[]);;

let GROUP_CUP_COCHAIN_0_RIGHT = prove
 (`!G (N:C group#(A->C->C)) (act:K->C->C) (b:B->C->D) p f n.
        n IN group_invariants G N act
        ==> group_cup_cochain G act b p 0 f (\t. n) =
            RESTRICTION (group_tuples G p) (\t. b (f t) n)`,
  REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cup_cochain; ADD_CLAUSES; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[LE_REFL]);;

let GROUP_CUP_PRODUCT_0 = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> (!m h. m IN group_invariants G M act1 /\
                   h IN group_cocycles G N act2 q
                   ==> group_cup_product G P act3 act2 b 0 q
                        (group_cohomology_class G M act1 0 (\t. m))
                        (group_cohomology_class G N act2 q h) =
                       group_cohomology_class G P act3 q
                        (RESTRICTION (group_tuples G q) (\t. b m (h t)))) /\
            (!f n. f IN group_cocycles G M act1 p /\
                   n IN group_invariants G N act2
                   ==> group_cup_product G P act3 act2 b p 0
                        (group_cohomology_class G M act1 p f)
                        (group_cohomology_class G N act2 0 (\t. n)) =
                       group_cohomology_class G P act3 p
                        (RESTRICTION (group_tuples G p) (\t. b (f t) n))) /\
            (!m n. m IN group_invariants G M act1 /\
                   n IN group_invariants G N act2
                   ==> group_cup_product G P act3 act2 b 0 0
                        (group_cohomology_class G M act1 0 (\t. m))
                        (group_cohomology_class G N act2 0 (\t. n)) =
                       group_cohomology_class G P act3 0 (\t. b m n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `(!m. m IN group_invariants G M act1
         ==> (\t:num->K. m) IN
             group_cocycles G (M:B group#(A->B->B)) (act1:K->B->B) 0) /\
    (!n. n IN group_invariants G N act2
         ==> (\t:num->K. n) IN
             group_cocycles G (N:C group#(A->C->C)) (act2:K->C->C) 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act1:K->B->B`; `\t:num->K. (z:B)`] GROUP_COCYCLES_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                     `act2:K->C->C`; `\t:num->K. (z:C)`] GROUP_COCYCLES_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q m h. m IN group_invariants G (M:B group#(A->B->B)) (act1:K->B->B) /\
            h IN group_cocycles G (N:C group#(A->C->C)) (act2:K->C->C) q
            ==> group_cup_product G (P:D group#(A->D->D)) (act3:K->D->D)
                                  act2 (b:B->C->D) 0 q
                 (group_cohomology_class G M act1 0 (\t. m))
                 (group_cohomology_class G N act2 q h) =
                group_cohomology_class G P act3 q
                 (RESTRICTION (group_tuples G q) (\t. b m (h t)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `m:B`; `h:(num->K)->C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `0`; `n:num`]
     GROUP_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`\t:num->K. (m:B)`; `h:(num->K)->C`] o
               CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD_CLAUSES] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_0_LEFT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `N:C group#(A->C->C)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(h:(num->K)->C) IN group_cocycles G (N:C group#(A->C->C)) act2 n` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:(num->K)->B`; `n:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `0`]
     GROUP_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:(num->K)->B`; `\t:num->K. (n:C)`] o
               CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD_CLAUSES] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_0_RIGHT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`m:B`; `n:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction and inflation. Restriction commutes with the cup product, on  *)
(* cochains and on cohomology: res(x u y) = res x u res y. For N normal in   *)
(* G, with the pairing of the modules of N-invariants, inflation commutes    *)
(* with the cup product: inf(x u y) = inf x u inf y.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_CUP_COCHAIN_RESTRICTION = prove
 (`!G h (act:K->C->C) (b:B->C->D) p q f g.
        RESTRICTION (group_tuples (subgroup_generated G h) (p + q))
                    (group_cup_cochain G act b p q f g) =
        group_cup_cochain (subgroup_generated G h) act b p q
         (RESTRICTION (group_tuples (subgroup_generated G h) p) f)
         (RESTRICTION (group_tuples (subgroup_generated G h) q) g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_cup_cochain; RESTRICTION_EXTENSION;
              GROUP_TUPLE_PRODUCT_SUBGROUP_GENERATED] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  SUBGOAL_THEN `(t:num->K) IN group_tuples G (p + q)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:num->K) IN group_tuples (subgroup_generated G h) (p + q)` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ASM_REWRITE_TAC[RESTRICTION]]);;

let GROUP_CUP_PRODUCT_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b h p q x y.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        x IN group_carrier(FST(group_cohomology G M act1 p)) /\
        y IN group_carrier(FST(group_cohomology G N act2 q))
        ==> group_cohomology_restriction G h P act3 (p + q)
             (group_cup_product G P act3 act2 b p q x y) =
            group_cup_product (subgroup_generated G h) P act3 act2 b p q
             (group_cohomology_restriction G h M act1 p x)
             (group_cohomology_restriction G h N act2 q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_cohomology G (M:B group#(A->B->B)) act1 p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->C)->bool) IN
    group_carrier(FST(group_cohomology G (N:C group#(A->C->C)) act2 q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C) (b:B->C->D) p q f k IN
    group_cocycles G (P:D group#(A->D->D)) (act3:K->D->D) (p + q) /\
    RESTRICTION (group_tuples (subgroup_generated G h) p) f IN
    group_cocycles (subgroup_generated G h) (M:B group#(A->B->B)) act1 p /\
    RESTRICTION (group_tuples (subgroup_generated G h) q) k IN
    group_cocycles (subgroup_generated G h) (N:C group#(A->C->C)) act2 q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `act1:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_COCYCLES_RESTRICTION THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_COCYCLES_RESTRICTION THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `b:B->C->D`; `p:num`; `q:num`] GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) h`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act1:K->B->B`;
    `h:K->bool`; `p:num`] GROUP_COHOMOLOGY_RESTRICTION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act2:K->C->C`;
    `h:K->bool`; `q:num`] GROUP_COHOMOLOGY_RESTRICTION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`; `act3:K->D->D`;
    `h:K->bool`; `p + q:num`] GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[GROUP_CUP_COCHAIN_RESTRICTION]);;

let GROUP_CUP_COCHAIN_INFLATION = prove
 (`!r G (M2:C group#(A->C->C)) (act2:K->C->C) (b:B->C->D) N p q f g.
        group_module r G M2 act2 /\ N normal_subgroup_of G /\
        (!t. t IN group_tuples (quotient_group G N) q
             ==> g t IN group_invariants (subgroup_generated G N) M2 act2)
        ==> RESTRICTION (group_tuples G (p + q))
             (\t. group_cup_cochain (quotient_group G N)
                    (group_quotient_action act2) b p q f g
                    (right_coset G N o t)) =
            group_cup_cochain G act2 b p q
             (RESTRICTION (group_tuples G p) (\t. f(right_coset G N o t)))
             (RESTRICTION (group_tuples G q) (\t. g(right_coset G N o t)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cup_cochain; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
  SUBGOAL_THEN
   `right_coset G N o (t:num->K) IN
    group_tuples (quotient_group G N) (p + q) /\
    right_coset G N o (\i. (t:num->K)(p + i)) IN
    group_tuples (quotient_group G N) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(\i. (right_coset G N o (t:num->K)) (p + i)) =
    right_coset G N o (\i. t(p + i))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `quotient_group (G:K group) N`;
                 `right_coset (G:K group) N`; `p:num`; `t:num->K`]
                GROUP_TUPLE_PRODUCT_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:num->K) IN group_tuples G p` THEN
    REWRITE_TAC[IN_GROUP_TUPLES];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M2:C group#(A->C->C)`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[LE_REFL]);;

let GROUP_CUP_PRODUCT_INFLATION = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b N p q x y.
        group_module_pairing r G (M1,M2,P) (act1,act2,act3) b /\
        N normal_subgroup_of G /\
        x IN group_carrier(FST(group_cohomology (quotient_group G N)
               (module_on M1
                 (group_invariants (subgroup_generated G N) M1 act1))
               (group_quotient_action act1) p)) /\
        y IN group_carrier(FST(group_cohomology (quotient_group G N)
               (module_on M2
                 (group_invariants (subgroup_generated G N) M2 act2))
               (group_quotient_action act2) q))
        ==> group_cohomology_inflation G N P act3 (p + q)
             (group_cup_product (quotient_group G N)
               (module_on P
                 (group_invariants (subgroup_generated G N) P act3))
               (group_quotient_action act3) (group_quotient_action act2) b
               p q x y) =
            group_cup_product G P act3 act2 b p q
             (group_cohomology_inflation G N M1 act1 p x)
             (group_cohomology_inflation G N M2 act2 q y)`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[module_on] GROUP_MODULE_PAIRING_QUOTIENT_GROUP) o
    CONJ (ASSUME `group_module_pairing r G
           (M1:B group#(A->B->B),M2:C group#(A->C->C),P:D group#(A->D->D))
           (act1:K->B->B,act2:K->C->C,act3:K->D->D) (b:B->C->D)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b:B->C->D` &&
                     rand(rator(rator(rator(concl th)))) = `G:K group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b:B->C->D` &&
                     rand(rator(rator(rator(concl th)))) =
                     `quotient_group (G:K group) N`)) THEN
  UNDISCH_TAC
   `(x:((num->(K->bool))->B)->bool) IN
    group_carrier(FST(group_cohomology (quotient_group G N)
      (subgroup_generated (FST(M1:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) N) M1
                          (act1:K->B->B)),SND M1)
      (group_quotient_action act1) p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th ->
      rand(concl th) = `group_quotient_action (act1:K->B->B)`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->(K->bool))->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->(K->bool))->C)->bool) IN
    group_carrier(FST(group_cohomology (quotient_group G N)
      (subgroup_generated (FST(M2:C group#(A->C->C)))
        (group_invariants (subgroup_generated (G:K group) N) M2
                          (act2:K->C->C)),SND M2)
      (group_quotient_action act2) q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th ->
      rand(concl th) = `group_quotient_action (act2:K->C->C)`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(num->(K->bool))->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain (quotient_group G N)
     (group_quotient_action (act2:K->C->C)) (b:B->C->D) p q f g IN
    group_cocycles (quotient_group G N)
     (subgroup_generated (FST(P:D group#(A->D->D)))
       (group_invariants (subgroup_generated G N) P (act3:K->D->D)),SND P)
     (group_quotient_action act3) (p + q) /\
    RESTRICTION (group_tuples G p) (\t. f(right_coset G N o t)) IN
    group_cocycles G (M1:B group#(A->B->B)) (act1:K->B->B) p /\
    RESTRICTION (group_tuples G q) (\t. g(right_coset G N o t)) IN
    group_cocycles G (M2:C group#(A->C->C)) act2 q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`;
        `(subgroup_generated (FST(M1:B group#(A->B->B)))
           (group_invariants (subgroup_generated (G:K group) N) M1
                             (act1:K->B->B)),SND M1)`;
        `(subgroup_generated (FST(M2:C group#(A->C->C)))
           (group_invariants (subgroup_generated (G:K group) N) M2
                             (act2:K->C->C)),SND M2)`;
        `group_quotient_action (act1:K->B->B)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[module_on] GROUP_COCYCLES_INFLATION) THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[module_on] GROUP_COCYCLES_INFLATION) THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M1:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M1
                         (act1:K->B->B)),SND M1)`;
    `(subgroup_generated (FST(M2:C group#(A->C->C)))
       (group_invariants (subgroup_generated (G:K group) N) M2
                         (act2:K->C->C)),SND M2)`;
    `(subgroup_generated (FST(P:D group#(A->D->D)))
       (group_invariants (subgroup_generated (G:K group) N) P
                         (act3:K->D->D)),SND P)`;
    `group_quotient_action (act1:K->B->B)`;
    `group_quotient_action (act2:K->C->C)`;
    `group_quotient_action (act3:K->D->D)`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
    `M2:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `N:K->bool`; `p:num`]
                GROUP_COHOMOLOGY_INFLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `N:K->bool`; `q:num`]
                GROUP_COHOMOLOGY_INFLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `N:K->bool`; `p + q:num`]
                GROUP_COHOMOLOGY_INFLATION) THEN
  ASM_REWRITE_TAC[module_on] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_CUP_COCHAIN_INFLATION THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M2:C group#(A->C->C)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M2:C group#(A->C->C))`; `SND(M2:C group#(A->C->C))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M2:C group#(A->C->C)) (act2:K->C->C)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC
   `(g:(num->(K->bool))->C) IN group_cocycles (quotient_group G N)
     (subgroup_generated (FST(M2:C group#(A->C->C)))
       (group_invariants (subgroup_generated (G:K group) N) M2
                         (act2:K->C->C)),SND M2)
     (group_quotient_action act2) q` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Connecting homomorphisms. Given short exact sequences                     *)
(* 0 -> M1 -> M2 -> M3 -> 0 and 0 -> P1 -> P2 -> P3 -> 0 with compatible     *)
(* pairings of the Mi and N to the Pi, the connecting homomorphisms delta    *)
(* satisfy delta(x u y) = delta x u y for x in H^p(M3) and y in H^q(N). For  *)
(* short exact sequences in the second argument,                             *)
(* delta(x u y) = (-1)^p x u delta y.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONNECTING_MAP_CUP_LEFT = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (N:E group#(A->E->E)) (P1:F group#(A->F->F)) (P2:H group#(A->H->H))
    (P3:L group#(A->L->L)) (act1:K->B->B) act2 act3 actn actp1 actp2 actp3
    u v u' v' b1 b2 b3 p q x y.
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (P1,P2) (actp1,actp2) u' /\
        group_module_homomorphism r G (P2,P3) (actp2,actp3) v' /\
        short_exact_module_sequence r (P1,P2,P3) (u',v') /\
        group_module_pairing r G (M1,N,P1) (act1,actn,actp1) b1 /\
        group_module_pairing r G (M2,N,P2) (act2,actn,actp2) b2 /\
        group_module_pairing r G (M3,N,P3) (act3,actn,actp3) b3 /\
        (!m n. m IN group_carrier(FST M1) /\ n IN group_carrier(FST N)
               ==> u'(b1 m n) = b2 (u m) n) /\
        (!m n. m IN group_carrier(FST M2) /\ n IN group_carrier(FST N)
               ==> v'(b2 m n) = b3 (v m) n) /\
        x IN group_carrier(FST(group_cohomology G M3 act3 p)) /\
        y IN group_carrier(FST(group_cohomology G N actn q))
        ==> group_connecting_map G (P1,P2) (actp1,actp2) (u',v') (p + q)
             (group_cup_product G P3 actp3 actn b3 p q x y) =
            group_cup_product G P1 actp1 actn b1 (SUC p) q
             (group_connecting_map G (M1,M2) (act1,act2) (u,v) p x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_PAIRING o check (fun th -> rand(concl th) = t)))
   [`b1:B->E->F`; `b2:C->E->H`; `b3:D->E->L`] THEN
  UNDISCH_TAC
   `(x:((num->K)->D)->bool) IN
    group_carrier(FST(group_cohomology G (M3:D group#(A->D->D)) act3 p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act3:K->D->D`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K)->D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->E)->bool) IN
    group_carrier(FST(group_cohomology G (N:E group#(A->E->E)) actn q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `actn:K->E->E`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->E`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `u:B->C`; `v:C->D`; `p:num`; `z:(num->K)->D`]
   GROUP_CONNECTING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->K)->B` (X_CHOOSE_THEN `c:(num->K)->C`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a:(num->K)->B) IN group_cocycles G (M1:B group#(A->B->B)) act1 (SUC p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CONNECTING_LIFT_COCYCLE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`;
      `c:(num->K)->C`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[short_exact_module_sequence];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(num->K)->E) IN group_carrier(FST(group_cochains G N q)) /\
    group_coboundary G N actn q h =
    group_id(FST(group_cochains G (N:E group#(A->E->E)) (SUC q)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(h:(num->K)->E) IN group_cocycles G (N:E group#(A->E->E)) actn q` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `u:B->C`; `v:C->D`; `p:num`] GROUP_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`z:(num->K)->D`; `a:(num->K)->B`; `c:(num->K)->C`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `N:E group#(A->E->E)`;
    `P1:F group#(A->F->F)`; `act1:K->B->B`; `actn:K->E->E`;
    `actp1:K->F->F`; `b1:B->E->F`; `SUC p`; `q:num`] GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`;
    `P3:L group#(A->L->L)`; `act3:K->D->D`; `actn:K->E->E`;
    `actp3:K->L->L`; `b3:D->E->L`; `p:num`; `q:num`] GROUP_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P1:F group#(A->F->F)`; `actp1:K->F->F`;
    `P2:H group#(A->H->H)`; `actp2:K->H->H`; `P3:L group#(A->L->L)`;
    `actp3:K->L->L`; `u':F->H`; `v':H->L`; `p + q:num`]
   GROUP_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_cup_cochain G (actn:K->E->E) (b3:D->E->L) p q z h`;
    `group_cup_cochain G (actn:K->E->E) (b1:B->E->F) (SUC p) q a h`;
    `group_cup_cochain G (actn:K->E->E) (b2:C->E->H) p q c h`] o
    CONJUNCT2) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`;
      `act3:K->D->D`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `SUC(p + q) = SUC p + q`] THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M1:B group#(A->B->B)`; `N:E group#(A->E->E)`;
      `act1:K->B->B`; `actp1:K->F->F`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M2:C group#(A->C->C)`; `N:E group#(A->E->E)`;
      `act2:K->C->C`; `actp2:K->H->H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
      `N:E group#(A->E->E)`; `P2:H group#(A->H->H)`;
      `N:E group#(A->E->E)`; `act2:K->C->C`; `actn:K->E->E`;
      `actp2:K->H->H`; `actn:K->E->E`;
      `b2:C->E->H`; `b3:D->E->L`; `v:C->D`; `\y:E. y`; `v':H->L`;
      `p:num`; `q:num`; `c:(num->K)->C`; `h:(num->K)->E`]
     GROUP_COCHAIN_MAP_CUP_COCHAIN) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_COCHAIN_MAP_ID THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
      `N:E group#(A->E->E)`; `P1:F group#(A->F->F)`;
      `N:E group#(A->E->E)`; `act1:K->B->B`; `actn:K->E->E`;
      `actp1:K->F->F`; `actn:K->E->E`;
      `b1:B->E->F`; `b2:C->E->H`; `u:B->C`; `\y:E. y`; `u':F->H`;
      `SUC p`; `q:num`; `a:(num->K)->B`; `h:(num->K)->E`]
     GROUP_COCHAIN_MAP_CUP_COCHAIN) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_cochain_map G q (\y:E. y) h = (h:(num->K)->E)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_COCHAIN_MAP_ID THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
      `N:E group#(A->E->E)`; `P2:H group#(A->H->H)`; `act2:K->C->C`;
      `actn:K->E->E`; `actp2:K->H->H`; `b2:C->E->H`; `p:num`; `q:num`;
      `c:(num->K)->C`; `h:(num->K)->E`] GROUP_COBOUNDARY_CUP_COCHAIN) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
      `N:E group#(A->E->E)`; `P2:H group#(A->H->H)`; `act2:K->C->C`;
      `actn:K->E->E`; `actp2:K->H->H`; `b2:C->E->H`; `p:num`; `SUC q`;
      `c:(num->K)->C`] MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_RIGHT) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; GROUP_INV_ID; COND_ID] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    REWRITE_TAC[ARITH_RULE `SUC(p + q) = SUC p + q`] THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M2:C group#(A->C->C)`; `N:E group#(A->E->E)`;
      `act2:K->C->C`; `actp2:K->H->H`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    ASM_SMT_TAC[]]);;

let GROUP_CONNECTING_MAP_CUP_RIGHT = prove
 (`!r G (M:B group#(A->B->B)) (N1:C group#(A->C->C)) (N2:D group#(A->D->D))
    (N3:E group#(A->E->E)) (P1:F group#(A->F->F)) (P2:H group#(A->H->H))
    (P3:L group#(A->L->L)) (actm:K->B->B) actn1 actn2 actn3 actp1 actp2 actp3
    u v u' v' b1 b2 b3 p q x y.
        group_module_homomorphism r G (N1,N2) (actn1,actn2) u /\
        group_module_homomorphism r G (N2,N3) (actn2,actn3) v /\
        short_exact_module_sequence r (N1,N2,N3) (u,v) /\
        group_module_homomorphism r G (P1,P2) (actp1,actp2) u' /\
        group_module_homomorphism r G (P2,P3) (actp2,actp3) v' /\
        short_exact_module_sequence r (P1,P2,P3) (u',v') /\
        group_module_pairing r G (M,N1,P1) (actm,actn1,actp1) b1 /\
        group_module_pairing r G (M,N2,P2) (actm,actn2,actp2) b2 /\
        group_module_pairing r G (M,N3,P3) (actm,actn3,actp3) b3 /\
        (!m n. m IN group_carrier(FST M) /\ n IN group_carrier(FST N1)
               ==> u'(b1 m n) = b2 m (u n)) /\
        (!m n. m IN group_carrier(FST M) /\ n IN group_carrier(FST N2)
               ==> v'(b2 m n) = b3 m (v n)) /\
        x IN group_carrier(FST(group_cohomology G M actm p)) /\
        y IN group_carrier(FST(group_cohomology G N3 actn3 q))
        ==> group_connecting_map G (P1,P2) (actp1,actp2) (u',v') (p + q)
             (group_cup_product G P3 actp3 actn3 b3 p q x y) =
            if EVEN p
            then group_cup_product G P1 actp1 actn1 b1 p (SUC q) x
                  (group_connecting_map G (N1,N2) (actn1,actn2) (u,v) q y)
            else group_inv (FST(group_cohomology G P1 actp1 (SUC(p + q))))
                  (group_cup_product G P1 actp1 actn1 b1 p (SUC q) x
                    (group_connecting_map G (N1,N2) (actn1,actn2) (u,v) q y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_PAIRING o check (fun th -> rand(concl th) = t)))
   [`b1:B->C->F`; `b2:B->D->H`; `b3:B->E->L`] THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_cohomology G (M:B group#(A->B->B)) actm p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `actm:K->B->B`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->E)->bool) IN
    group_carrier(FST(group_cohomology G (N3:E group#(A->E->E)) actn3 q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `actn3:K->E->E`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K)->E`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N1:C group#(A->C->C)`;
    `N2:D group#(A->D->D)`; `actn2:K->D->D`; `N3:E group#(A->E->E)`;
    `actn3:K->E->E`; `u:C->D`; `v:D->E`; `q:num`; `z:(num->K)->E`]
   GROUP_CONNECTING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->K)->C` (X_CHOOSE_THEN `c:(num->K)->D`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a:(num->K)->C) IN
    group_cocycles G (N1:C group#(A->C->C)) actn1 (SUC q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N1:C group#(A->C->C)`; `actn1:K->C->C`;
      `N2:D group#(A->D->D)`; `actn2:K->D->D`; `u:C->D`; `q:num`;
      `a:(num->K)->C`; `c:(num->K)->D`] GROUP_CONNECTING_LIFT_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[short_exact_module_sequence];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) IN group_carrier(FST(group_cochains G M p)) /\
    group_coboundary G M actm p f =
    group_id(FST(group_cochains G (M:B group#(A->B->B)) (SUC p)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B)) actm p` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cochain_map G p (\m:B. m) f = (f:(num->K)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COCHAIN_MAP_ID THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N1:C group#(A->C->C)`; `actn1:K->C->C`;
    `N2:D group#(A->D->D)`; `actn2:K->D->D`; `N3:E group#(A->E->E)`;
    `actn3:K->E->E`; `u:C->D`; `v:D->E`; `q:num`] GROUP_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`z:(num->K)->E`; `a:(num->K)->C`; `c:(num->K)->D`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N1:C group#(A->C->C)`;
    `P1:F group#(A->F->F)`; `actm:K->B->B`; `actn1:K->C->C`;
    `actp1:K->F->F`; `b1:B->C->F`; `p:num`; `SUC q`] GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N3:E group#(A->E->E)`;
    `P3:L group#(A->L->L)`; `actm:K->B->B`; `actn3:K->E->E`;
    `actp3:K->L->L`; `b3:B->E->L`; `p:num`; `q:num`] GROUP_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ABBREV_TAC
   `X = group_cup_cochain G (actn1:K->C->C) (b1:B->C->F) p (SUC q) f a` THEN
  SUBGOAL_THEN
   `(X:(num->K)->F) IN
    group_cocycles (G:K group) (P1:F group#(A->F->F)) actp1 (SUC(p + q)) /\
    X IN group_carrier(FST(group_cochains G P1 (SUC(p + q))))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[ARITH_RULE `SUC(p + q) = p + SUC q`] THEN
      MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `N1:C group#(A->C->C)`;
        `actm:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P1:F group#(A->F->F)`; `actp1:K->F->F`;
    `SUC(p + q)`; `X:(num->K)->F`] GROUP_COHOMOLOGY_CLASS_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_cochain_map G (SUC(p + q)) (u':F->H) X =
    group_cup_cochain G (actn2:K->D->D) (b2:B->D->H) p (SUC q) f
     (group_coboundary G (N2:D group#(A->D->D)) actn2 q c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N1:C group#(A->C->C)`; `P1:F group#(A->F->F)`;
      `N2:D group#(A->D->D)`; `actm:K->B->B`; `actn1:K->C->C`;
      `actp1:K->F->F`; `actn2:K->D->D`;
      `b1:B->C->F`; `b2:B->D->H`; `\m:B. m`; `u:C->D`; `u':F->H`;
      `p:num`; `SUC q`; `f:(num->K)->B`; `a:(num->K)->C`]
     GROUP_COCHAIN_MAP_CUP_COCHAIN) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cochain_map G (p + q) (v':H->L)
     (group_cup_cochain G (actn2:K->D->D) (b2:B->D->H) p q f c) =
    group_cup_cochain G (actn3:K->E->E) (b3:B->E->L) p q f z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N2:D group#(A->D->D)`; `P2:H group#(A->H->H)`;
      `N3:E group#(A->E->E)`; `actm:K->B->B`; `actn2:K->D->D`;
      `actp2:K->H->H`; `actn3:K->E->E`;
      `b2:B->D->H`; `b3:B->E->L`; `\m:B. m`; `v:D->E`; `v':H->L`;
      `p:num`; `q:num`; `f:(num->K)->B`; `c:(num->K)->D`]
     GROUP_COCHAIN_MAP_CUP_COCHAIN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coboundary G P2 actp2 (p + q)
     (group_cup_cochain G (actn2:K->D->D) (b2:B->D->H) p q f c) =
    if EVEN p
    then group_cochain_map G (SUC(p + q)) (u':F->H) X
    else group_inv (FST(group_cochains G (P2:H group#(A->H->H)) (SUC(p + q))))
          (group_cochain_map G (SUC(p + q)) u' X)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N2:D group#(A->D->D)`; `P2:H group#(A->H->H)`; `actm:K->B->B`;
      `actn2:K->D->D`; `actp2:K->H->H`; `b2:B->D->H`; `p:num`; `q:num`;
      `f:(num->K)->B`; `c:(num->K)->D`] GROUP_COBOUNDARY_CUP_COCHAIN) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N2:D group#(A->D->D)`; `P2:H group#(A->H->H)`; `actm:K->B->B`;
      `actn2:K->D->D`; `actp2:K->H->H`; `b2:B->D->H`; `SUC p`; `q:num`;
      `c:(num->K)->D`] MODULE_HOMOMORPHISM_GROUP_CUP_COCHAIN_LEFT) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    COND_CASES_TAC THEN TRY(MATCH_MP_TAC GROUP_INV) THEN
    REWRITE_TAC[ARITH_RULE `SUC(p + q) = p + SUC q`] THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N2:D group#(A->D->D)`;
      `actm:K->B->B`; `actp2:K->H->H`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P1:F group#(A->F->F)`; `actp1:K->F->F`;
    `P2:H group#(A->H->H)`; `actp2:K->H->H`; `P3:L group#(A->L->L)`;
    `actp3:K->L->L`; `u':F->H`; `v':H->L`; `p + q:num`]
   GROUP_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ONCE_REWRITE_TAC[GSYM COND_RAND] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC
   `group_cup_cochain G (actn2:K->D->D) (b2:B->D->H) p q f c` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N3:E group#(A->E->E)`;
      `actm:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    MATCH_MP_TAC GROUP_CUP_COCHAIN_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N2:D group#(A->D->D)`;
      `actm:K->B->B`; `actp2:K->H->H`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `P1:F group#(A->F->F)`;
      `P2:H group#(A->H->H)`; `SUC(p + q)`; `u':F->H`]
     MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `group_module_homomorphism r G
         (P1:F group#(A->F->F),P2:H group#(A->H->H))
         (actp1:K->F->F,actp2:K->H->H) (u':F->H)` THEN
      SIMP_TAC[group_module_homomorphism];
      ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Associativity. For pairings b12 from M1 x M2 to P12 and b23 from M2 x M3  *)
(* to P23, and maps c1 and c2 with c1 (b12 x y) z = c2 x (b23 y z),          *)
(* (f u g) u h = f u (g u h) on cochains; if c1 from P12 x M3 to P and c2    *)
(* from M1 x P23 to P are pairings too, then (x u y) u z = x u (y u z) on    *)
(* cohomology.                                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_CUP_COCHAIN_ASSOC = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (P12:E group#(A->E->E)) (P23:F group#(A->F->F))
    (act1:K->B->B) act2 act3 a12 a23 b12 b23 (c1:E->D->H) c2 p q n f g h.
        group_module_pairing r G (M1,M2,P12) (act1,act2,a12) b12 /\
        group_module_pairing r G (M2,M3,P23) (act2,act3,a23) b23 /\
        (!x y z. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M2) /\
                 z IN group_carrier(FST M3)
                 ==> c1 (b12 x y) z = c2 x (b23 y z)) /\
        f IN group_carrier(FST(group_cochains G M1 p)) /\
        g IN group_carrier(FST(group_cochains G M2 q)) /\
        h IN group_carrier(FST(group_cochains G M3 n))
        ==> group_cup_cochain G act3 c1 (p + q) n
             (group_cup_cochain G act2 b12 p q f g) h =
            group_cup_cochain G a23 c2 p (q + n) f
             (group_cup_cochain G act3 b23 q n g h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_PAIRING o check (fun th -> rand(concl th) = t)))
   [`b12:B->C->E`; `b23:C->D->F`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act3:K->D->D`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  REWRITE_TAC[group_cup_cochain; ADD_ASSOC; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  MP_TAC(ISPECL [`G:K group`; `p:num`; `q + n:num`; `t:num->K`]
                GROUP_TUPLES_ADD) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD o
    check (fun th -> concl th = `(t:num->K) IN group_tuples G (p + q)`)) THEN
  ASM_REWRITE_TAC[RESTRICTION; ADD_ASSOC] THEN
  SUBGOAL_THEN
   `group_tuple_product G p (t:num->K) IN group_carrier G /\
    group_tuple_product G q (\i. t(p + i)) IN group_carrier G /\
    group_tuple_product G (p + q) t =
    group_mul G (group_tuple_product G p t)
                (group_tuple_product G q (\i. t(p + i)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN
      EXISTS_TAC `(p + q) + n:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `q + n:num` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC GROUP_TUPLE_PRODUCT_ADD THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples G (p + q)` THEN
      REWRITE_TAC[IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) t IN group_carrier(FST(M1:B group#(A->B->B))) /\
    (g:(num->K)->C) (\i. t(p + i)) IN
    group_carrier(FST(M2:C group#(A->C->C))) /\
    (h:(num->K)->D) (\i. t((p + q) + i)) IN
    group_carrier(FST(M3:D group#(A->D->D))) /\
    (act2:K->C->C) (group_tuple_product G p t) (g (\i. t(p + i))) IN
    group_carrier(FST M2) /\
    (act3:K->D->D) (group_tuple_product G q (\i. t(p + i)))
      (h (\i. t((p + q) + i))) IN group_carrier(FST M3)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GROUP_CUP_PRODUCT_ASSOC = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (P12:E group#(A->E->E)) (P23:F group#(A->F->F)) (P:H group#(A->H->H))
    (act1:K->B->B) act2 act3 a12 a23 ap b12 b23 c1 c2 p q n x y z.
        group_module_pairing r G (M1,M2,P12) (act1,act2,a12) b12 /\
        group_module_pairing r G (M2,M3,P23) (act2,act3,a23) b23 /\
        group_module_pairing r G (P12,M3,P) (a12,act3,ap) c1 /\
        group_module_pairing r G (M1,P23,P) (act1,a23,ap) c2 /\
        (!x y z. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M2) /\
                 z IN group_carrier(FST M3)
                 ==> c1 (b12 x y) z = c2 x (b23 y z)) /\
        x IN group_carrier(FST(group_cohomology G M1 act1 p)) /\
        y IN group_carrier(FST(group_cohomology G M2 act2 q)) /\
        z IN group_carrier(FST(group_cohomology G M3 act3 n))
        ==> group_cup_product G P ap act3 c1 (p + q) n
             (group_cup_product G P12 a12 act2 b12 p q x y) z =
            group_cup_product G P ap a23 c2 p (q + n) x
             (group_cup_product G P23 a23 act3 b23 q n y z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_PAIRING o check (fun th -> rand(concl th) = t)))
   [`b12:B->C->E`; `b23:C->D->F`] THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_cohomology G (M1:B group#(A->B->B)) act1 p))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->C)->bool) IN
    group_carrier(FST(group_cohomology G (M2:C group#(A->C->C)) act2 q))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(z:((num->K)->D)->bool) IN
    group_carrier(FST(group_cohomology G (M3:D group#(A->D->D)) act3 n))` THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act3:K->D->D`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C) (b12:B->C->E) p q f g IN
    group_cocycles G (P12:E group#(A->E->E)) (a12:K->E->E) (p + q) /\
    group_cup_cochain G (act3:K->D->D) (b23:C->D->F) q n g h IN
    group_cocycles G (P23:F group#(A->F->F)) (a23:K->F->F) (q + n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_CUP_COCHAIN_COCYCLES THENL
     [MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
        `act1:K->B->B`];
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
        `act2:K->C->C`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
    `M2:C group#(A->C->C)`; `P12:E group#(A->E->E)`; `act1:K->B->B`;
    `act2:K->C->C`; `a12:K->E->E`; `b12:B->C->E`; `p:num`; `q:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `P23:F group#(A->F->F)`; `act2:K->C->C`;
    `act3:K->D->D`; `a23:K->F->F`; `b23:C->D->F`; `q:num`; `n:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P12:E group#(A->E->E)`;
    `M3:D group#(A->D->D)`; `P:H group#(A->H->H)`; `a12:K->E->E`;
    `act3:K->D->D`; `ap:K->H->H`; `c1:E->D->H`; `p + q:num`; `n:num`]
   GROUP_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
    `P23:F group#(A->F->F)`; `P:H group#(A->H->H)`; `act1:K->B->B`;
    `a23:K->F->F`; `ap:K->H->H`; `c2:B->F->H`; `p:num`; `q + n:num`]
   GROUP_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ADD_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_CUP_COCHAIN_ASSOC THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `P12:E group#(A->E->E)`;
    `P23:F group#(A->F->F)`; `act1:K->B->B`; `a12:K->E->E`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_cocycles; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pairings under dimension shifting. A pairing b from M x N to P induces a  *)
(* pairing of Coind M and N to Coind P, the modules co-induced from the      *)
(* trivial subgroup, by (f,n) |-> (x |-> b (f x) (x n))                      *)
(* (group_coinduced_pairing), and, if b maps s x N into t for G-submodules s *)
(* and t, a pairing of M/s and N to P/t through representatives              *)
(* (group_module_quotient_pairing). Together they give a pairing of the      *)
(* dimension shifts M_1 and N to P_1 that is compatible with the maps of the *)
(* two shifting sequences (group_dimension_shift_pairing).                   *)
(* ------------------------------------------------------------------------- *)

let group_coinduced_pairing = new_definition
 `group_coinduced_pairing (G:K group) (act2:K->C->C) (b:B->C->D) (f:K->B) n =
        RESTRICTION (group_carrier G) (\x. b (f x) (act2 x n))`;;

let GROUP_MODULE_PAIRING_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> group_module_pairing r G
             (group_coinduced G {group_id G} M (\g:K x:B. x),N,
              group_coinduced G {group_id G} P (\g:K x:D. x))
             (group_coinduced_action G,act2,group_coinduced_action G)
             (group_coinduced_pairing G act2 b) /\
            (!m n. m IN group_carrier(FST M) /\ n IN group_carrier(FST N)
                   ==> group_coinduced_pairing G act2 b
                        (group_coinduced_embedding G act1 m) n =
                       group_coinduced_embedding G act3 (b m n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_ACTION o check (fun th -> rand(concl th) = t)))
   [`act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`]
         GROUP_COINDUCED_TRIVIAL_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`]
         GROUP_COINDUCED_TRIVIAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_pairing; group_coinduced_embedding;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION]] THEN
  ASM_REWRITE_TAC[group_module_pairing; module_bilinear] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_coinduced_pairing; group_coinduced_action;
              RESTRICTION_EXTENSION; RESTRICTION_IN_EXTENSIONAL;
    MESON[IN] `!s (f:K->D). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  REWRITE_TAC[MESON[IN] `!s (f:K->B). f IN EXTENSIONAL s <=> EXTENSIONAL s f`]
  THEN SIMP_TAC[RESTRICTION; GROUP_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]);;

let group_module_quotient_pairing = new_definition
 `group_module_quotient_pairing (P:D group#(A->D->D)) t (b:B->C->D)
                               (X:B->bool) y =
        right_coset (FST P) t (b (@x. x IN X) y)`;;

let GROUP_MODULE_PAIRING_QUOTIENT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b s t.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_submodule r G M act1 s /\ group_submodule r G P act3 t /\
        (!x y. x IN s /\ y IN group_carrier(FST N) ==> b x y IN t)
        ==> group_module_pairing r G
             (quotient_module M s,N,quotient_module P t)
             (group_module_quotient_action M s act1,act2,
              group_module_quotient_action P t act3)
             (group_module_quotient_pairing P t b) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> group_module_quotient_pairing P t b
                        (right_coset (FST M) s x) y =
                       right_coset (FST P) t (b x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_MODULE_ACTION o check (fun th -> rand(concl th) = t)))
   [`act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_submodule] o
    check (fun th -> rand(concl th) = t)))
   [`s:B->bool`; `t:D->bool`] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(P:D group#(A->D->D))`;
                 `SND(P:D group#(A->D->D))`; `t:D->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(P:D group#(A->D->D))`;
                 `SND(P:D group#(A->D->D))`; `t:D->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:B->bool) normal_subgroup_of FST(M:B group#(A->B->B)) /\
    (t:D->bool) normal_subgroup_of FST(P:D group#(A->D->D))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act1:K->B->B`] GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`] GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST(N:C group#(A->C->C)))
          ==> group_module_quotient_pairing P t (b:B->C->D)
               (right_coset (FST M) s x) y =
              right_coset (FST(P:D group#(A->D->D))) t (b x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_quotient_pairing] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `s:B->bool`; `x:B`]
                  RIGHT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z = @z. z IN right_coset (FST(M:B group#(A->B->B))) s x` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(P:D group#(A->D->D))`;
                   `\x:B. (b:B->C->D) x y`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:B`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[group_div];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST(N:C group#(A->C->C)))
          ==> right_coset (FST(P:D group#(A->D->D))) t ((b:B->C->D) x y) IN
              {right_coset (FST P) t z | z | z IN group_carrier(FST P)}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(b:B->C->D) x y` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `s:B->bool`]
                GROUP_MODULE_QUOTIENT_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `t:D->bool`]
                GROUP_MODULE_QUOTIENT_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `s:B->bool`]
                GROUP_MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `t:D->bool`]
                GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[group_module_pairing; module_bilinear] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; GROUP_MUL]);;

let group_dimension_shift_pairing = new_definition
 `group_dimension_shift_pairing (G:K group) (P:D group#(A->D->D))
                                (act2:K->C->C) (act3:K->D->D) (b:B->C->D) =
        group_module_quotient_pairing
         (group_coinduced G {group_id G} P (\g:K x:D. x))
         (group_image (FST P,FST(group_coinduced G {group_id G} P
                                                 (\g:K x:D. x)))
                      (group_coinduced_embedding G act3))
         (group_coinduced_pairing G act2 b)`;;

let GROUP_DIMENSION_SHIFT_PAIRING = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b
        ==> group_module_pairing r G
             (group_coinduced G {group_id G} M (\g:K x:B. x),N,
              group_coinduced G {group_id G} P (\g:K x:D. x))
             (group_coinduced_action G,act2,group_coinduced_action G)
             (group_coinduced_pairing G act2 b) /\
            group_module_pairing r G
             (group_dimension_shift G M act1,N,group_dimension_shift G P act3)
             (group_dimension_shift_action G M act1,act2,
              group_dimension_shift_action G P act3)
             (group_dimension_shift_pairing G P act2 act3 b) /\
            (!m n. m IN group_carrier(FST M) /\ n IN group_carrier(FST N)
                   ==> group_coinduced_embedding G act3 (b m n) =
                       group_coinduced_pairing G act2 b
                        (group_coinduced_embedding G act1 m) n) /\
            (!f n. f IN group_carrier
                         (FST(group_coinduced G {group_id G} M
                                              (\g:K x:B. x))) /\
                   n IN group_carrier(FST N)
                   ==> group_dimension_shift_projection G P act3
                        (group_coinduced_pairing G act2 b f n) =
                       group_dimension_shift_pairing G P act2 act3 b
                        (group_dimension_shift_projection G M act1 f) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING_COINDUCED) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_COINDUCED_EMBEDDING o
    check (fun th -> rand(concl th) = t)))
   [`act1:K->B->B`; `act3:K->D->D`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `act1:K->B->B`; `group_coinduced_action G:K->(K->B)->(K->B)`;
    `group_coinduced_embedding G (act1:K->B->B)`]
   GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
    `group_coinduced G {group_id G} (P:D group#(A->D->D)) (\g:K x:D. x)`;
    `act3:K->D->D`; `group_coinduced_action G:K->(K->D)->(K->D)`;
    `group_coinduced_embedding G (act3:K->D->D)`]
   GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `N:C group#(A->C->C)`;
    `group_coinduced G {group_id G} (P:D group#(A->D->D)) (\g:K x:D. x)`;
    `group_coinduced_action G:K->(K->B)->(K->B)`; `act2:K->C->C`;
    `group_coinduced_action G:K->(K->D)->(K->D)`;
    `group_coinduced_pairing G (act2:K->C->C) (b:B->C->D)`;
    `group_image (FST(M:B group#(A->B->B)),
                  FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
                 (group_coinduced_embedding G (act1:K->B->B))`;
    `group_image (FST(P:D group#(A->D->D)),
                  FST(group_coinduced G {group_id G} P (\g:K x:D. x)))
                 (group_coinduced_embedding G (act3:K->D->D))`]
   GROUP_MODULE_PAIRING_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[group_image; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(b:B->C->D) x y` THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th ->
      REWRITE_TAC[group_dimension_shift; group_dimension_shift_action;
                  group_dimension_shift_projection;
                  group_dimension_shift_pairing] THEN
      ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Graded commutativity:                                                     *)
(*                                                                           *)
(*   x u y = (-1)^(pq) y u' x                                                *)
(*                                                                           *)
(* for x in H^p(M) and y in H^q(N), where u' is the cup product of the       *)
(* swapped pairing. For 1-cocycles f and g,                                  *)
(*                                                                           *)
(*   f u g + g u' f = -d(t |-> b (f t) (g t)),                               *)
(*                                                                           *)
(* the homotopy behind the sign for p = q = 1. In general the rules for the  *)
(* connecting homomorphisms carry the statement from the shifted pairing in  *)
(* degrees (p,q) to the pairing itself in degrees (p+1,q); the induction on  *)
(* p starts at p = 0, where both sides are the class of t |-> b m (h t), and *)
(* runs over the modules with the carrier types (num->K)->B and (num->K)->D, *)
(* where the dimension shifts have isomorphic copies, and a pairing of       *)
(* modules of any types is carried there and back along isomorphisms.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CUP_COCHAIN_SKEW_1 = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b f g.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        f IN group_cocycles G M act1 1 /\ g IN group_cocycles G N act2 1
        ==> RESTRICTION (group_tuples G 1) (\t. b (f t) (g t)) IN
            group_carrier(FST(group_cochains G P 1)) /\
            group_inv (FST(group_cochains G P 2))
             (group_mul (FST(group_cochains G P 2))
               (group_cup_cochain G act2 b 1 1 f g)
               (group_cup_cochain G act1 (\y x. b x y) 1 1 g f)) =
            group_coboundary G P act3 1
             (RESTRICTION (group_tuples G 1) (\t. b (f t) (g t)))`,
  REWRITE_TAC[ARITH_RULE `2 = 1 + 1`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act3:K->D->D`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `f:(num->K)->B`]
                GROUP_COCYCLES_1_CROSSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `g:(num->K)->C`]
                GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1)) /\
    (g:(num->K)->C) IN
    group_carrier(FST(group_cochains G (N:C group#(A->C->C)) 1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B)) act1 1` THEN
    UNDISCH_TAC
     `(g:(num->K)->C) IN group_cocycles G (N:C group#(A->C->C)) act2 1` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G 1)
     (\t. (b:B->C->D) ((f:(num->K)->B) t) ((g:(num->K)->C) t)) IN
    group_carrier(FST(group_cochains G (P:D group#(A->D->D)) 1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      BETA_TAC THEN BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `P:D group#(A->D->D)`; `2`]
                GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `tp:num->K` THEN
  ASM_CASES_TAC `(tp:num->K) IN group_tuples G 2` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[RESTRICTION; group_coboundary;
                    ARITH_RULE `SUC 1 = 2`]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`; `act3:K->D->D`;
    `RESTRICTION (group_tuples G 1)
      (\t. (b:B->C->D) ((f:(num->K)->B) t) ((g:(num->K)->C) t))`;
    `tp:num->K`] GROUP_COBOUNDARY_1_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; group_cup_cochain; ARITH_RULE `1 + 1 = 2`] THEN
  ABBREV_TAC `s = (tp:num->K) 0` THEN ABBREV_TAC `t = (tp:num->K) 1` THEN
  SUBGOAL_THEN `(s:K) IN group_carrier G /\ (t:K) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    UNDISCH_TAC `(tp:num->K) IN group_tuples G 2` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN(fun th ->
      CONJ_TAC THEN MATCH_MP_TAC th THEN ARITH_TAC);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) tp = f (\i. s) /\ (g:(num->K)->C) tp = g (\i. s) /\
    f (\i. tp(1 + i)) = f (\i. t) /\ g (\i. tp(1 + i)) = g (\i. t) /\
    group_tuple_product G 1 tp = s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
         REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN
         SIMP_TAC[ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN NO_TAC)) THEN
    REWRITE_TAC[ONE; group_tuple_product] THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:K. u IN group_carrier G ==> (\i:num. u) IN group_tuples G 1`
  ASSUME_TAC THENL [SIMP_TAC[IN_GROUP_TUPLES]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) (\i. s) IN group_carrier(FST(M:B group#(A->B->B))) /\
    f (\i. t) IN group_carrier(FST M) /\
    (g:(num->K)->C) (\i. s) IN group_carrier(FST(N:C group#(A->C->C))) /\
    g (\i. t) IN group_carrier(FST N) /\
    (act1:K->B->B) s (f (\i. t)) IN group_carrier(FST M) /\
    (act2:K->C->C) s (g (\i. t)) IN group_carrier(FST N)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_inv G (group_mul G x2 x3) =
    group_mul G (x4:A)
     (group_mul G
       (group_inv G (group_mul G (group_mul G x1 x2) (group_mul G x3 x4)))
       x1)`) THEN
  ASM_SIMP_TAC[]);;

let GROUP_CUP_PRODUCT_COMM = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b p q x y.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        x IN group_carrier(FST(group_cohomology G M act1 p)) /\
        y IN group_carrier(FST(group_cohomology G N act2 q))
        ==> group_cup_product G P act3 act2 b p q x y =
            if EVEN(p * q)
            then group_cup_product G P act3 act1 (\y x. b x y) q p y x
            else group_inv (FST(group_cohomology G P act3 (p + q)))
                  (group_cup_product G P act3 act1 (\y x. b x y) q p y x)`,
  let degree_0 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
      (act1:K->B->B) act2 act3 b q x y.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          x IN group_carrier(FST(group_cohomology G M act1 0)) /\
          y IN group_carrier(FST(group_cohomology G N act2 q))
          ==> group_cup_product G P act3 act2 b 0 q x y =
              group_cup_product G P act3 act1 (\y x. b x y) q 0 y x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING_SWAP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
      check (fun th -> rand(concl th) = `b:B->C->D`)) THEN
    UNDISCH_TAC
     `(x:((num->K)->B)->bool) IN
      group_carrier(FST(group_cohomology G (M:B group#(A->B->B)) act1 0))` THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
      check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    UNDISCH_TAC
     `(y:((num->K)->C)->bool) IN
      group_carrier(FST(group_cohomology G (N:C group#(A->C->C)) act2 q))` THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
      check (fun th -> rand(concl th) = `act2:K->C->C`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->C`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act1:K->B->B`; `f:(num->K)->B`] GROUP_COCYCLES_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
      `b:B->C->D`; `0`; `q:num`] GROUP_CUP_PRODUCT_0) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `P:D group#(A->D->D)`; `act2:K->C->C`; `act1:K->B->B`; `act3:K->D->D`;
      `\y x. (b:B->C->D) x y`; `q:num`; `0`] GROUP_CUP_PRODUCT_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`h:(num->K)->C`; `m:B`] o CONJUNCT1 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`m:B`; `h:(num->K)->C`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]) in
  let lemma1 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
       (M':E group#(A->E->E)) (P':F group#(A->F->F))
       (act1:K->B->B) act2 act3 (act1':K->E->E) (act3':K->F->F) b b' u w p q.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          group_module_pairing r G (M',N,P') (act1',act2,act3') b' /\
          group_module_homomorphism r G (M,M') (act1,act1') u /\
          group_module_homomorphism r G (P,P') (act3,act3') w /\
          module_isomorphism r (P,P') w /\
          (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                 ==> w(b x y) = b' (u x) y) /\
          (!x' y. x' IN group_carrier(FST(group_cohomology G M' act1' p)) /\
                  y IN group_carrier(FST(group_cohomology G N act2 q))
                  ==> group_cup_product G P' act3' act2 b' p q x' y =
                      if EVEN(p * q)
                      then group_cup_product G P' act3' act1' (\y x. b' x y)
                            q p y x'
                      else group_inv (FST(group_cohomology G P' act3' (p + q)))
                            (group_cup_product G P' act3' act1' (\y x. b' x y)
                              q p y x'))
          ==> !x y. x IN group_carrier(FST(group_cohomology G M act1 p)) /\
                    y IN group_carrier(FST(group_cohomology G N act2 q))
                    ==> group_cup_product G P act3 act2 b p q x y =
                        if EVEN(p * q)
                        then group_cup_product G P act3 act1 (\y x. b x y)
                              q p y x
                        else group_inv (FST(group_cohomology G P act3 (p + q)))
                              (group_cup_product G P act3 act1 (\y x. b x y)
                                q p y x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC
     [`x:((num->K)->B)->bool`; `y:((num->K)->C)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_module r G (M:B group#(A->B->B)) (act1:K->B->B) /\
      group_module r G (N:C group#(A->C->C)) (act2:K->C->C) /\
      group_module r G (P:D group#(A->D->D)) (act3:K->D->D) /\
      group_module r G (M':E group#(A->E->E)) (act1':K->E->E) /\
      group_module r G (P':F group#(A->F->F)) (act3':K->F->F)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t ->
        FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_PAIRING o
          check (fun th -> rand(concl th) = t)))
       [`b:B->C->D`; `b':E->C->F`] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module_pairing r G (N:C group#(A->C->C),M:B group#(A->B->B),
                                P:D group#(A->D->D)) (act2:K->C->C,act1,act3)
                               (\y x. (b:B->C->D) x y) /\
      group_module_pairing r G (N,M':E group#(A->E->E),P':F group#(A->F->F))
                               (act2,act1',act3') (\y x. (b':E->C->F) x y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_MODULE_PAIRING_SWAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_cup_product G (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D)
        p q x y IN group_carrier(FST(group_cohomology G P act3 (p + q))) /\
      group_cup_product G P act3 (act1:K->B->B) (\y x. b x y) q p y x IN
      group_carrier(FST(group_cohomology G P act3 (q + p))) /\
      group_cohomology_map G (M':E group#(A->E->E)) (act1':K->E->E) p
        (u:B->E) x IN
      group_carrier(FST(group_cohomology G M' act1' p))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_CUP_PRODUCT_IN_GROUP_COHOMOLOGY THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
          `act1:K->B->B`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_CUP_PRODUCT_IN_GROUP_COHOMOLOGY THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
          `act2:K->C->C`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                       `act1:K->B->B`; `M':E group#(A->E->E)`;
                       `act1':K->E->E`; `u:B->E`; `p:num`]
              GROUP_COHOMOLOGY_MAP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`; `P':F group#(A->F->F)`; `act3':K->F->F`;
                   `w:D->F`; `p + q:num`]
          MODULE_ISOMORPHISM_GROUP_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM th) THEN
      MP_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM th)) THEN
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    POP_ASSUM(fun wh -> ASSUME_TAC wh THEN
                        ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV wh)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `q + p:num = p + q`]) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `P:D group#(A->D->D)`; `M':E group#(A->E->E)`; `N:C group#(A->C->C)`;
      `P':F group#(A->F->F)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
      `act1':K->E->E`; `act2:K->C->C`; `act3':K->F->F`; `b:B->C->D`;
      `b':E->C->F`; `u:B->E`; `\y:C. y`; `w:D->F`; `p:num`; `q:num`;
      `x:((num->K)->B)->bool`; `y:((num->K)->C)->bool`]
     GROUP_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID; GROUP_COHOMOLOGY_MAP_ID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `P:D group#(A->D->D)`; `N:C group#(A->C->C)`; `M':E group#(A->E->E)`;
      `P':F group#(A->F->F)`; `act2:K->C->C`; `act1:K->B->B`; `act3:K->D->D`;
      `act2:K->C->C`; `act1':K->E->E`; `act3':K->F->F`;
      `\y:C x:B. (b:B->C->D) x y`; `\y:C x:E. (b':E->C->F) x y`;
      `\y:C. y`; `u:B->E`; `w:D->F`; `q:num`; `p:num`;
      `y:((num->K)->C)->bool`; `x:((num->K)->B)->bool`]
     GROUP_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID; GROUP_COHOMOLOGY_MAP_ID] THEN
    REWRITE_TAC[ARITH_RULE `q + p:num = p + q`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`group_cohomology_map G (M':E group#(A->E->E)) (act1':K->E->E) p
         (u:B->E) x`;
      `y:((num->K)->C)->bool`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `EVEN(p * q)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]) in
  let lemma2 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
       (act1:K->B->B) act2 act3 b p q.
          group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
          (!x' y. x' IN group_carrier(FST(group_cohomology G
                         (group_dimension_shift G M act1)
                         (group_dimension_shift_action G M act1) p)) /\
                  y IN group_carrier(FST(group_cohomology G N act2 q))
                  ==> group_cup_product G (group_dimension_shift G P act3)
                       (group_dimension_shift_action G P act3) act2
                       (group_dimension_shift_pairing G P act2 act3 b)
                       p q x' y =
                      if EVEN(p * q)
                      then group_cup_product G (group_dimension_shift G P act3)
                            (group_dimension_shift_action G P act3)
                            (group_dimension_shift_action G M act1)
                            (\y x. group_dimension_shift_pairing G P act2 act3
                                     b x y)
                            q p y x'
                      else group_inv
                            (FST(group_cohomology G
                                  (group_dimension_shift G P act3)
                                  (group_dimension_shift_action G P act3)
                                  (p + q)))
                            (group_cup_product G
                              (group_dimension_shift G P act3)
                              (group_dimension_shift_action G P act3)
                              (group_dimension_shift_action G M act1)
                              (\y x. group_dimension_shift_pairing G P act2
                                       act3 b x y)
                              q p y x'))
          ==> !x y. x IN group_carrier
                          (FST(group_cohomology G M act1 (SUC p))) /\
                    y IN group_carrier(FST(group_cohomology G N act2 q))
                    ==> group_cup_product G P act3 act2 b (SUC p) q x y =
                        if EVEN(SUC p * q)
                        then group_cup_product G P act3 act1 (\y x. b x y)
                              q (SUC p) y x
                        else group_inv
                              (FST(group_cohomology G P act3 (SUC p + q)))
                              (group_cup_product G P act3 act1 (\y x. b x y)
                                q (SUC p) y x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
    MAP_EVERY X_GEN_TAC
     [`x:((num->K)->B)->bool`; `y:((num->K)->C)->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP GROUP_DIMENSION_SHIFT_PAIRING) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act1:K->B->B`] GROUP_DIMENSION_SHIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act1:K->B->B`]
      GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?x'. x' IN group_carrier(FST(group_cohomology G
                  (group_dimension_shift G (M:B group#(A->B->B))
                                         (act1:K->B->B))
                  (group_dimension_shift_action G M act1) p)) /\
           x = group_connecting_map G
                (M,group_coinduced G {group_id G} M (\g:K x:B. x))
                (act1,group_coinduced_action G)
                (group_coinduced_embedding G act1,
                 group_dimension_shift_projection G M act1) p x'`
    (X_CHOOSE_THEN `x':((num->K)->(K->B)->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
        try fst(dest_const(fst(strip_comb(snd(dest_forall(concl th)))))) =
            "module_epimorphism"
        with Failure _ -> false)) THEN
      REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
                 GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`] GROUP_DIMENSION_SHIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`]
      GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
        MATCH_MP GROUP_MODULE_PAIRING_SWAP o
        check (fun th ->
          (try fst(dest_const(fst(strip_comb(concl th)))) =
               "group_module_pairing"
           with Failure _ -> false) && rand(concl th) = t)))
     [`b:B->C->D`; `group_coinduced_pairing G (act2:K->C->C) (b:B->C->D)`;
      `group_dimension_shift_pairing G (P:D group#(A->D->D)) (act2:K->C->C)
                                     (act3:K->D->D) (b:B->C->D)`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_dimension_shift G (M:B group#(A->B->B)) (act1:K->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
      `group_coinduced G {group_id G} (P:D group#(A->D->D)) (\g:K x:D. x)`;
      `group_dimension_shift G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `act1:K->B->B`; `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act1:K->B->B)`;
      `act2:K->C->C`; `act3:K->D->D`;
      `group_coinduced_action G:K->(K->D)->(K->D)`;
      `group_dimension_shift_action G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `group_coinduced_embedding G (act1:K->B->B)`;
      `group_dimension_shift_projection G (M:B group#(A->B->B))
                                        (act1:K->B->B)`;
      `group_coinduced_embedding G (act3:K->D->D)`;
      `group_dimension_shift_projection G (P:D group#(A->D->D))
                                        (act3:K->D->D)`;
      `b:B->C->D`; `group_coinduced_pairing G (act2:K->C->C) (b:B->C->D)`;
      `group_dimension_shift_pairing G (P:D group#(A->D->D)) (act2:K->C->C)
                                     (act3:K->D->D) (b:B->C->D)`;
      `p:num`; `q:num`; `x':((num->K)->(K->B)->bool)->bool`;
      `y:((num->K)->C)->bool`]
     GROUP_CONNECTING_MAP_CUP_LEFT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ih" (MP_TAC o SPECL
     [`x':((num->K)->(K->B)->bool)->bool`; `y:((num->K)->C)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_dimension_shift G (M:B group#(A->B->B)) (act1:K->B->B)`;
      `P:D group#(A->D->D)`;
      `group_coinduced G {group_id G} (P:D group#(A->D->D)) (\g:K x:D. x)`;
      `group_dimension_shift G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `act2:K->C->C`; `act1:K->B->B`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act1:K->B->B)`;
      `act3:K->D->D`; `group_coinduced_action G:K->(K->D)->(K->D)`;
      `group_dimension_shift_action G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `group_coinduced_embedding G (act1:K->B->B)`;
      `group_dimension_shift_projection G (M:B group#(A->B->B))
                                        (act1:K->B->B)`;
      `group_coinduced_embedding G (act3:K->D->D)`;
      `group_dimension_shift_projection G (P:D group#(A->D->D))
                                        (act3:K->D->D)`;
      `\y:C x:B. (b:B->C->D) x y`;
      `\y:C x:K->B. group_coinduced_pairing G (act2:K->C->C) (b:B->C->D) x y`;
      `\y:C x:(K->B)->bool.
         group_dimension_shift_pairing G (P:D group#(A->D->D)) (act2:K->C->C)
                                       (act3:K->D->D) (b:B->C->D) x y`;
      `q:num`; `p:num`; `y:((num->K)->C)->bool`;
      `x':((num->K)->(K->B)->bool)->bool`]
     GROUP_CONNECTING_MAP_CUP_RIGHT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_cup_product G (group_dimension_shift G (P:D group#(A->D->D)) act3)
        (group_dimension_shift_action G P act3)
        (group_dimension_shift_action G (M:B group#(A->B->B)) (act1:K->B->B))
        (\y x. group_dimension_shift_pairing G P (act2:K->C->C) act3
                 (b:B->C->D) x y)
        q p y x' IN
      group_carrier(FST(group_cohomology G (group_dimension_shift G P act3)
                          (group_dimension_shift_action G P act3) (q + p))) /\
      group_cup_product G (P:D group#(A->D->D)) act3 (act1:K->B->B)
        (\y x. (b:B->C->D) x y) q (SUC p) y
        (group_connecting_map G
          (M,group_coinduced G {group_id G} (M:B group#(A->B->B))
                               (\g:K x:B. x))
          (act1,group_coinduced_action G)
          (group_coinduced_embedding G act1,
           group_dimension_shift_projection G M act1) p x') IN
      group_carrier(FST(group_cohomology G P act3 (q + SUC p)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_CUP_PRODUCT_IN_GROUP_COHOMOLOGY THENL
       [MAP_EVERY EXISTS_TAC
         [`r:A ring`; `N:C group#(A->C->C)`;
          `group_dimension_shift G (M:B group#(A->B->B)) (act1:K->B->B)`;
          `act2:K->C->C`] THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
          `act2:K->C->C`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`; `act3:K->D->D`;
      `group_coinduced G {group_id G} (P:D group#(A->D->D)) (\g:K x:D. x)`;
      `group_coinduced_action G:K->(K->D)->(K->D)`;
      `group_dimension_shift G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `group_dimension_shift_action G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `group_coinduced_embedding G (act3:K->D->D)`;
      `group_dimension_shift_projection G (P:D group#(A->D->D))
                                        (act3:K->D->D)`; `p + q:num`]
     GROUP_CONNECTING_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ARITH_RULE `q + p:num = p + q`;
                ARITH_RULE `q + SUC p = SUC(p + q)`;
                ARITH_RULE `SUC p + q = SUC(p + q)`;
                EVEN_MULT; EVEN] THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `EVEN q` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `EVEN p` THEN ASM_SIMP_TAC[GROUP_INV_INV]) in
  let lemma3 = prove
   (`!r G (N:C group#(A->C->C)) (act2:K->C->C) p q
       (iB:(K->B)->B) (iD:(K->D)->D).
          (!f g. iB f = iB g ==> f = g) /\ (!f g. iD f = iD g ==> f = g) /\
          (!(M:B group#(A->B->B)) (P:D group#(A->D->D)) act1 act3 b.
              group_module_pairing r G (M,N,P) (act1,act2,act3) b
              ==> !x y. x IN group_carrier(FST(group_cohomology G M act1 p)) /\
                        y IN group_carrier(FST(group_cohomology G N act2 q))
                        ==> group_cup_product G P act3 act2 b p q x y =
                            if EVEN(p * q)
                            then group_cup_product G P act3 act1
                                  (\y x. b x y) q p y x
                            else group_inv
                                  (FST(group_cohomology G P act3 (p + q)))
                                  (group_cup_product G P act3 act1
                                    (\y x. b x y) q p y x))
          ==> !(M:B group#(A->B->B)) (P:D group#(A->D->D)) act1 act3 b.
                  group_module_pairing r G (M,N,P) (act1,act2,act3) b
                  ==> !x y. x IN group_carrier
                                  (FST(group_cohomology G M act1 (SUC p))) /\
                            y IN group_carrier
                                  (FST(group_cohomology G N act2 q))
                            ==> group_cup_product G P act3 act2 b (SUC p) q
                                 x y =
                                if EVEN(SUC p * q)
                                then group_cup_product G P act3 act1
                                      (\y x. b x y) q (SUC p) y x
                                else group_inv
                                      (FST(group_cohomology G P act3
                                            (SUC p + q)))
                                      (group_cup_product G P act3 act1
                                        (\y x. b x y) q (SUC p) y x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    MAP_EVERY X_GEN_TAC
     [`M:B group#(A->B->B)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act3:K->D->D`; `b:B->C->D`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC lemma2 THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP GROUP_DIMENSION_SHIFT_PAIRING) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act1:K->B->B`; `iB:(K->B)->B`]
          GROUP_DIMENSION_SHIFT_ISOMORPHIC_COPY) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                   `act3:K->D->D`; `iD:(K->D)->D`]
          GROUP_DIMENSION_SHIFT_ISOMORPHIC_COPY) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY ABBREV_TAC
     [`M1 = group_dimension_shift G (M:B group#(A->B->B)) (act1:K->B->B)`;
      `a1 = group_dimension_shift_action G (M:B group#(A->B->B))
                                         (act1:K->B->B)`;
      `P1 = group_dimension_shift G (P:D group#(A->D->D)) (act3:K->D->D)`;
      `a3 = group_dimension_shift_action G (P:D group#(A->D->D))
                                         (act3:K->D->D)`;
      `b1 = group_dimension_shift_pairing G (P:D group#(A->D->D))
              (act2:K->C->C) (act3:K->D->D) (b:B->C->D)`] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`P2:D group#(A->D->D)`; `c3:K->D->D`; `jP:((K->D)->bool)->D`] THEN
    STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`M2:B group#(A->B->B)`; `c1:K->B->B`; `jM:((K->B)->bool)->B`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `M1:((K->B)->bool) group#(A->((K->B)->bool)->((K->B)->bool))`;
      `M2:B group#(A->B->B)`; `a1:K->((K->B)->bool)->((K->B)->bool)`;
      `c1:K->B->B`; `jM:((K->B)->bool)->B`]
     GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gM:B->((K->B)->bool)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `M1:((K->B)->bool) group#(A->((K->B)->bool)->((K->B)->bool))`;
      `N:C group#(A->C->C)`;
      `P1:((K->D)->bool) group#(A->((K->D)->bool)->((K->D)->bool))`;
      `M2:B group#(A->B->B)`; `P2:D group#(A->D->D)`;
      `a1:K->((K->B)->bool)->((K->B)->bool)`; `act2:K->C->C`;
      `a3:K->((K->D)->bool)->((K->D)->bool)`; `c1:K->B->B`; `c3:K->D->D`;
      `b1:((K->B)->bool)->C->((K->D)->bool)`; `gM:B->((K->B)->bool)`;
      `jP:((K->D)->bool)->D`]
     GROUP_MODULE_PAIRING_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE
     [`:(K->B)->bool`,`:B`; `:(K->D)->bool`,`:D`; `:B`,`:E`; `:D`,`:F`]
     lemma1) THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M2:B group#(A->B->B)`; `P2:D group#(A->D->D)`;
      `c1:K->B->B`; `c3:K->D->D`;
      `\(m:B) (n:C). (jP:((K->D)->bool)->D)
          ((b1:((K->B)->bool)->C->((K->D)->bool))
             ((gM:B->((K->B)->bool)) m) n)`;
      `jM:((K->B)->bool)->B`; `jP:((K->D)->bool)->D`] THEN
    ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`y:((num->K)->C)->bool`; `x:((num->K)->B)->bool`] THEN
  SUBGOAL_THEN
   `!p (M':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
       (P':((num->K)->D) group#(A->((num->K)->D)->((num->K)->D)))
       act1' act3' b'.
        group_module_pairing r G (M',N:C group#(A->C->C),P')
                             (act1',act2:K->C->C,act3') b'
        ==> !x y. x IN group_carrier(FST(group_cohomology G M' act1' p)) /\
                  y IN group_carrier(FST(group_cohomology G N act2 q))
                  ==> group_cup_product G P' act3' act2 b' p q x y =
                      if EVEN(p * q)
                      then group_cup_product G P' act3' act1' (\y x. b' x y)
                            q p y x
                      else group_inv
                            (FST(group_cohomology G P' act3' (p + q)))
                            (group_cup_product G P' act3' act1'
                              (\y x. b' x y) q p y x)`
  (LABEL_TAC "stable") THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[MULT_CLAUSES; EVEN] THEN
      MATCH_MP_TAC degree_0 THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`;
        `M':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
        `N:C group#(A->C->C)`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act2:K->C->C`;
        `p:num`; `q:num`;
        `\(f:K->(num->K)->B) (s:num->K). f (s 0) (\k. s(SUC k))`;
        `\(f:K->(num->K)->D) (s:num->K). f (s 0) (\k. s(SUC k))`]
       lemma3) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `t:num->K`] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `\k. if k = 0 then a else (t:num->K)(k - 1)`) THEN
      REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `\(x:B) (s:num->K). x`]
        GROUP_MODULE_ISOMORPHIC_COPY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `c1:K->((num->K)->B)->((num->K)->B)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `\(x:D) (s:num->K). x`]
        GROUP_MODULE_ISOMORPHIC_COPY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`P0:((num->K)->D) group#(A->((num->K)->D)->((num->K)->D))`;
    `c3:K->((num->K)->D)->((num->K)->D)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
    `M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `act1:K->B->B`; `c1:K->((num->K)->B)->((num->K)->B)`;
    `\(x:B) (s:num->K). x`]
   GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gM:((num->K)->B)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`;
    `M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `P0:((num->K)->D) group#(A->((num->K)->D)->((num->K)->D))`;
    `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `c1:K->((num->K)->B)->((num->K)->B)`;
    `c3:K->((num->K)->D)->((num->K)->D)`;
    `b:B->C->D`; `gM:((num->K)->B)->B`; `\(x:D) (s:num->K). x`]
   GROUP_MODULE_PAIRING_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:(num->K)->B`,`:E`; `:(num->K)->D`,`:F`]
                lemma1) THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `P0:((num->K)->D) group#(A->((num->K)->D)->((num->K)->D))`;
    `c1:K->((num->K)->B)->((num->K)->B)`;
    `c3:K->((num->K)->D)->((num->K)->D)`;
    `\(m:(num->K)->B) (n:C) (s:num->K).
        (b:B->C->D) ((gM:((num->K)->B)->B) m) n`;
    `\(x:B) (s:num->K). x`; `\(x:D) (s:num->K). x`] THEN
  ASM_SIMP_TAC[]);;
