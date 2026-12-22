(* ========================================================================= *)
(* The symmetric group, of permutations on a set under composition.          *)
(*                                                                           *)
(* Definition and basic properties, plus the key theorem that S_n is not     *)
(* solvable for n >= 5, following Stillwell's "Galois Theory for Beginners". *)
(* ========================================================================= *)

needs "Library/permutations.ml";;
needs "Library/grouptheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Basic definition and properties                                           *)
(* ------------------------------------------------------------------------- *)

let symmetric_group = new_definition
 `symmetric_group (s:A->bool) =
    group({p:A->A | p permutes s}, I:(A->A), (inverse:(A->A)->A->A), (o))`;;

let SYMMETRIC_GROUP = prove
 (`(!s:A->bool.
     group_carrier(symmetric_group s) = {p | p permutes s}) /\
   (!s:A->bool. group_id(symmetric_group s) = I) /\
   (!s:A->bool. group_inv(symmetric_group s) = (inverse:(A->A)->A->A)) /\
   (!s:A->bool. group_mul(symmetric_group s) = (o))`,
  REWRITE_TAC[AND_FORALL_THM; GSYM PAIR_EQ] THEN
  REWRITE_TAC[group_carrier; group_id; group_inv; group_mul] THEN
  REWRITE_TAC[symmetric_group; GSYM(CONJUNCT2 group_tybij)] THEN
  SIMP_TAC[o_ASSOC; I_O_ID; IN_ELIM_THM; PERMUTES_COMPOSE;
           PERMUTES_I; PERMUTES_INVERSE] THEN
  MESON_TAC[PERMUTES_INVERSES_o]);;

let FINITE_SYMMETRIC_GROUP = prove
 (`!s:A->bool. FINITE s ==> FINITE(group_carrier(symmetric_group s))`,
  SIMP_TAC[SYMMETRIC_GROUP; FINITE_PERMUTATIONS]);;

let CARD_SYMMETRIC_GROUP = prove
 (`!s:A->bool. FINITE s
    ==> CARD(group_carrier(symmetric_group s)) = FACT(CARD s)`,
  SIMP_TAC[SYMMETRIC_GROUP; CARD_PERMUTATIONS]);;

let SYMMETRIC_GROUP_MUL = prove
 (`!s (p:A->A) q. group_mul (symmetric_group s) p q = p o q`,
  REWRITE_TAC[SYMMETRIC_GROUP]);;

let SYMMETRIC_GROUP_INV = prove
 (`!s (p:A->A). group_inv (symmetric_group s) p = inverse p`,
  REWRITE_TAC[SYMMETRIC_GROUP]);;

let SYMMETRIC_GROUP_ID = prove
 (`!s:A->bool. group_id (symmetric_group s) = I`,
  REWRITE_TAC[SYMMETRIC_GROUP]);;

let SWAP_IN_SYMMETRIC_GROUP = prove
 (`!s a b:A. a IN s /\ b IN s
             ==> swap(a,b) IN group_carrier(symmetric_group s)`,
  SIMP_TAC[SYMMETRIC_GROUP; IN_ELIM_THM; PERMUTES_SWAP]);;

let THREE_CYCLE_IN_SYMMETRIC = prove
 (`!s a b c:A. a IN s /\ b IN s /\ c IN s /\
               ~(a = b) /\ ~(b = c) /\ ~(a = c)
               ==> three_cycle a b c IN
                   group_carrier(symmetric_group s)`,
  SIMP_TAC[SYMMETRIC_GROUP; IN_ELIM_THM; PERMUTES_THREE_CYCLE]);;

(* ------------------------------------------------------------------------- *)
(* Cayley's theorem: every group embeds into the symmetric group on          *)
(* its carrier via left multiplication                                       *)
(* ------------------------------------------------------------------------- *)

let CAYLEY_THEOREM_EXPLICIT = prove
 (`!G:A group.
        group_monomorphism (G,symmetric_group(group_carrier G))
                           (\a x. if x IN group_carrier G
                                  then group_mul G a x else x)`,
  GEN_TAC THEN REWRITE_TAC[GROUP_MONOMORPHISM_ALT; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; SYMMETRIC_GROUP] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; IN_ELIM_THM; I_THM] THEN
  SIMP_TAC[PERMUTES_INVERSE_FUNCTION; GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    MESON_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RID; GROUP_MUL; GROUP_ID]] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  EXISTS_TAC `group_mul G (group_inv G a:A)` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REPEAT STRIP_TAC THEN
  W(MATCH_MP_TAC o GROUP_RULE o snd) THEN ASM_REWRITE_TAC[]);;

let CAYLEY_THEOREM = prove
 (`!G:A group.
        ?h. h subgroup_of symmetric_group(group_carrier G) /\
            subgroup_generated (symmetric_group(group_carrier G)) h
            isomorphic_group G`,
  GEN_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  EXISTS_TAC
   `group_image ((G:A group),
                 symmetric_group(group_carrier (G:A group)))
                (\(a:A) (x:A). if x IN group_carrier G
                                then group_mul G a x else x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
    MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[CAYLEY_THEOREM_EXPLICIT];
    REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC
      `\(a:A) (x:A). if x IN group_carrier (G:A group)
                      then group_mul G a x else x` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE; CAYLEY_THEOREM_EXPLICIT]]);;

let SYMMETRIC_GROUP_ACTION = prove
 (`!s:A->bool. group_action (symmetric_group s) s (\f x. (f:A->A) x)`,
  GEN_TAC THEN REWRITE_TAC[group_action; SYMMETRIC_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[PERMUTES_IN_IMAGE];
    GEN_TAC THEN REWRITE_TAC[I_THM];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM]]);;

(* An action of a group on a set s gives a homomorphism to the symmetric     *)
(* group of s; equinumerous sets have isomorphic symmetric groups.           *)

let GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM = prove
 (`!G s (a:A->X->X).
        group_action G s a
        ==> group_homomorphism (G,symmetric_group s)
              (\g y. if y IN s then a g y else y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTES_INVERSE_FUNCTION] THEN
    EXISTS_TAC `(a:A->X->X) (group_inv G g)` THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    ASM_SMT_TAC[GROUP_ACTION_LINV; GROUP_ACTION_RINV];
    MAP_EVERY X_GEN_TAC [`g:A`; `h:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:X` THEN
    ASM_CASES_TAC `(y:X) IN s` THEN ASM_SIMP_TAC[]]);;

let ISOMORPHIC_SYMMETRIC_GROUPS = prove
 (`!(s:A->bool) (t:B->bool).
        s =_c t ==> symmetric_group s isomorphic_group symmetric_group t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EQ_C_BIJECTIONS; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:A->B`; `c:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_action (symmetric_group s) (t:B->bool) (\p y. b((p:A->A)(c y))) /\
    group_action (symmetric_group t) (s:A->bool) (\q x. c((q:B->B)(b x)))`
  MP_TAC THENL
   [REWRITE_TAC[group_action; SYMMETRIC_GROUP; IN_ELIM_THM; I_THM; o_THM] THEN
    ASM_MESON_TAC[PERMUTES_IN_IMAGE];
    DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE o
      MATCH_MP GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM))] THEN
  REWRITE_TAC[isomorphic_group; group_isomorphism] THEN
  EXISTS_TAC `\p:A->A y:B. if y IN t then b(p(c y):A) else y` THEN
  EXISTS_TAC `\q:B->B x:A. if x IN s then c(q(b x):B) else x` THEN
  ASM_REWRITE_TAC[group_isomorphisms; SYMMETRIC_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:A->A` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN ASM_SIMP_TAC[] THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ASM_MESON_TAC[permutes]];
    X_GEN_TAC `q:B->B` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN t` THEN ASM_SIMP_TAC[] THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ASM_MESON_TAC[permutes]]]);;

(* ------------------------------------------------------------------------- *)
(* S_n is not solvable for n >= 5                                            *)
(* ------------------------------------------------------------------------- *)

(* Stillwell p.26-27 (within proof of Theorem 3): "We use [the commutator   *)
(* fact] to prove by induction on i that, if n >= 5, each G_i contains all  *)
(* 3-cycles. [...] But G_k = {1} contains no 3-cycles, contradiction."      *)
(* Stillwell credits this argument to Milgram's appendix to Artin [1].       *)

(* Generalized chain step: works for any group with composition/inverse *)

let CHAIN_STEP_THREE_CYCLES_GEN = prove
 (`!s:A->bool (H:(A->A) group) (n:(A->A)->bool).
     5 <= CARD s /\ FINITE s /\
     n normal_subgroup_of H /\
     abelian_group(quotient_group H n) /\
     group_mul H = (o) /\ group_inv H = (inverse:(A->A)->A->A) /\
     (!a b c. a IN s /\ b IN s /\ c IN s /\
              ~(a = b) /\ ~(b = c) /\ ~(a = c)
              ==> three_cycle a b c IN group_carrier H)
     ==> (!a b c. a IN s /\ b IN s /\ c IN s /\
                   ~(a = b) /\ ~(b = c) /\ ~(a = c)
                   ==> three_cycle a b c IN n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d:A. d IN s /\ ~(d = a) /\ ~(d = b) /\ ~(d = c)`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
      `~(s SUBSET {a,b,c:A})
       ==> ?d. d IN s /\ ~(d = a) /\ ~(d = b) /\ ~(d = c)`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MP_TAC(ISPECL [`a:A`; `b:A`; `c:A`] CARD_LE_3) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?e:A. e IN s /\ ~(e = a) /\ ~(e = b) /\ ~(e = c) /\ ~(e = d)`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
      `~(s SUBSET {a,b,c,d:A})
       ==> ?e. e IN s /\ ~(e = a) /\ ~(e = b) /\ ~(e = c) /\ ~(e = d)`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    MP_TAC(ISPECL [`a:A`; `b:A`; `c:A`; `d:A`] CARD_LE_4) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->A) group`; `n:(A->A)->bool`;
                `three_cycle d a (c:A)`; `three_cycle c e (b:A)`]
    ABELIAN_QUOTIENT_COMMUTATOR) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `three_cycle a b (c:A) =
    inverse(three_cycle d a c) o
    (inverse(three_cycle c e b) o
    (three_cycle d a c o three_cycle c e b))` SUBST1_TAC THENL
   [MATCH_MP_TAC THREE_CYCLE_COMMUTATOR THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Stillwell p.26-27 (Theorem 3 proof, second half): S_n is not solvable   *)
(* for n >= 5. The proof shows that any solvability chain                  *)
(* G_0 > G_1 > ... > G_k = {1} must have all 3-cycles in every G_i,        *)
(* contradicting G_k = {1}.                                                *)

let NOT_SOLVABLE_SYMMETRIC_GROUP = prove
 (`!s:A->bool. FINITE s /\ 5 <= CARD s
               ==> ~(solvable_group(symmetric_group s))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [solvable_group]) THEN
  REWRITE_TAC[SYMMETRIC_GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `c:num->(A->A)->bool`
    STRIP_ASSUME_TAC)) THEN
  (* Induction: all 3-cycles are in c(i) for i <= k *)
  SUBGOAL_THEN
    `!i. i <= k
         ==> (c:num->(A->A)->bool) i subgroup_of symmetric_group (s:A->bool) /\
             (!a b c'. a IN s /\ b IN s /\ c' IN s /\
                       ~(a = b) /\ ~(b = c') /\ ~(a = c')
                       ==> three_cycle a b c' IN c i)`
    MP_TAC THENL
   [INDUCT_TAC THENL
     [(* Base case: i = 0 *)
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      SIMP_TAC[THREE_CYCLE_IN_SYMMETRIC];
      (* Inductive step: SUC i <= k *)
      DISCH_TAC THEN
      SUBGOAL_THEN `i <= (k:num)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i < (k:num)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `(c:num->(A->A)->bool) (SUC i) normal_subgroup_of
         subgroup_generated (symmetric_group (s:A->bool)) (c i) /\
         abelian_group(quotient_group
           (subgroup_generated (symmetric_group s) (c i)) (c(SUC i)))`
        STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      (* c(SUC i) subgroup_of subgroup_generated(sym s)(c i) *)
      SUBGOAL_THEN
        `(c:num->(A->A)->bool) (SUC i) subgroup_of
         subgroup_generated (symmetric_group (s:A->bool)) (c i)`
        ASSUME_TAC THENL
       [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
      (* c(SUC i) subgroup_of symmetric_group s and SUBSET c(i) *)
      SUBGOAL_THEN
        `(c:num->(A->A)->bool) (SUC i) subgroup_of
         symmetric_group (s:A->bool) /\
         c(SUC i) SUBSET c i`
        STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`symmetric_group (s:A->bool)`;
                        `(c:num->(A->A)->bool) (SUC i)`;
                        `(c:num->(A->A)->bool) i`]
          SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      (* All 3-cycles in c(SUC i) via generalized chain step *)
      MATCH_MP_TAC CHAIN_STEP_THREE_CYCLES_GEN THEN
      EXISTS_TAC `subgroup_generated (symmetric_group (s:A->bool))
                    ((c:num->(A->A)->bool) i)` THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBGROUP_GENERATED; SYMMETRIC_GROUP];
        REWRITE_TAC[SUBGROUP_GENERATED; SYMMETRIC_GROUP];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        ASM_REWRITE_TAC[]]];
    (* Specialize to i = k: 3-cycles in c(k) = {I}, contradiction *)
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN REWRITE_TAC[LE_REFL] THEN
    STRIP_TAC THEN
    (* Find 3 distinct elements in s *)
    SUBGOAL_THEN `?x:A. x IN s` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[CARD_CLAUSES]) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?y:A. y IN s /\ ~(y = x)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
        `~(s SUBSET {x:A}) ==> ?y. y IN s /\ ~(y = x)`) THEN
      DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      MP_TAC(ISPEC `x:A` CARD_SING) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?z:A. z IN s /\ ~(z = x) /\ ~(z = y)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
        `~(s SUBSET {x:A, y}) ==> ?z. z IN s /\ ~(z = x) /\ ~(z = y)`) THEN
      DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      MP_TAC(ISPECL [`x:A`; `y:A`] CARD_LE_2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`]) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`x:A`; `y:A`; `z:A`] THREE_CYCLE_NOT_I) THEN
    ASM_MESON_TAC[THREE_CYCLE_NOT_I]]);;

(* S_n is solvable for n <= 4, so exactly then: for n <= 3 by the order of   *)
(* the group, and for n = 4 because the even permutations form a normal      *)
(* subgroup of order 12 whose quotient has order 2.                          *)

let SOLVABLE_SYMMETRIC_GROUP = prove
 (`!s:A->bool.
        FINITE s ==> (solvable_group(symmetric_group s) <=> CARD s <= 4)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
    DISCH_TAC THEN MATCH_MP_TAC NOT_SOLVABLE_SYMMETRIC_GROUP THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `CARD(s:A->bool) <= 2 \/ CARD s = 3 \/ CARD s = 4`
  STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    SUBGOAL_THEN
     `CARD(group_carrier(symmetric_group(s:A->bool))) = 1 \/
      CARD(group_carrier(symmetric_group s)) = 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_SYMMETRIC_GROUP] THEN
      UNDISCH_TAC `CARD(s:A->bool) <= 2` THEN
      SPEC_TAC(`CARD(s:A->bool)`,`n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n <= 2 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC TRIVIAL_IMP_SOLVABLE_GROUP THEN
      ASM_SIMP_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE;
                   FINITE_SYMMETRIC_GROUP];
      MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
      MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
      MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
      ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; PRIME_2]];
    MATCH_MP_TAC GROUP_ORDER_6_SOLVABLE THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `n = {p:A->A | p permutes s /\ evenperm p}` THEN
  SUBGOAL_THEN `(n:(A->A)->bool) subgroup_of symmetric_group s`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[PERMUTES_I; EVENPERM_I; PERMUTES_INVERSE; PERMUTES_COMPOSE] THEN
    ASM_MESON_TAC[EVENPERM_INVERSE; EVENPERM_COMPOSE; PERMUTATION_PERMUTES];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(n:(A->A)->bool) /\ CARD n = 12` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(symmetric_group(s:A->bool))` THEN
      ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; SUBGROUP_OF_IMP_SUBSET];
      MP_TAC(ISPEC `s:A->bool` CARD_EVEN_PERMUTATIONS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:(A->A)->bool) normal_subgroup_of symmetric_group s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_INDEX_2_IMP_NORMAL THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_GROUP_COSETS; FINITE_SYMMETRIC_GROUP] THEN
    MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `n:(A->A)->bool`]
      LAGRANGE_THEOREM_GROUP_COSETS) THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
  EXISTS_TAC `n:(A->A)->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ORDER_12_SOLVABLE THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
    MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP; FINITE_SYMMETRIC_GROUP] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `n:(A->A)->bool`]
      CARD_QUOTIENT_GROUP) THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (ARITH_RULE
     `q * 12 = 24 ==> q = 2`)) THEN
    REWRITE_TAC[PRIME_2]]);;

(* ------------------------------------------------------------------------- *)
(* Transpositions and generators of the symmetric group                      *)
(* ------------------------------------------------------------------------- *)

(* Transpositions from a fixed point a generate all transpositions.  *)
(* If a subgroup h of S_s contains swap(a,x) for every x in s \ {a}, *)
(* then it contains swap(x,y) for all distinct x,y in s.             *)

let POINT_TRANSPOSITIONS_GENERATE_ALL = prove
 (`!s (a:A) h.
    a IN s /\
    h subgroup_of (symmetric_group s) /\
    (!x. x IN s /\ ~(x = a) ==> swap(a,x) IN h)
    ==> (!x y. x IN s /\ y IN s /\ ~(x = y) ==> swap(x,y) IN h)`,
  REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:A = a` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `y:A = a` THENL [ASM_MESON_TAC[SWAP_SYM]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = y` THENL [ASM_MESON_TAC[SWAP_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `swap(x:A,y) = swap(a,x) o swap(a,y) o swap(a,x)`
  SUBST1_TAC THEN ASM_MESON_TAC[SWAP_TRIPLE_ALT]);;

(* The restriction map is a group homomorphism from any subgroup of *)
(* symmetric_group s that preserves t, to symmetric_group t         *)

let RESTRICT_SYMMETRIC_GROUP_HOMOMORPHISM = prove
 (`!s t (h:(A->A)->bool).
    FINITE t /\ t SUBSET s /\
    h subgroup_of symmetric_group s /\
    (!f. f IN h ==> IMAGE f t = t)
    ==> group_homomorphism
         (subgroup_generated (symmetric_group s) h,
          symmetric_group t)
         (\f:A->A. \x:A. if x IN t then f x else x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `group_carrier(subgroup_generated (symmetric_group s) (h:(A->A)->bool)) = h`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:A->A. f IN h ==> f permutes s` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE
      [subgroup_of; SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; SYMMETRIC_GROUP] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   [(* IMAGE: restriction permutes t *)
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:A->bool`; `t:A->bool`; `f:A->A`]
      RESTRICT_PERMUTES_SUBSET) THEN
    ASM_SIMP_TAC[];
    (* Identity: restrict(I) = I *)
    REWRITE_TAC[RESTRICT_I];
    (* Inverse: restrict(inverse f) = inverse(restrict f) *)
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:A->bool`; `t:A->bool`; `f:A->A`]
      RESTRICT_INVERSE) THEN
    ASM_SIMP_TAC[];
    (* Multiplication: restrict(f o g) = restrict(f) o restrict(g) *)
    MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:A->bool`; `t:A->bool`; `f:A->A`; `g:A->A`]
      RESTRICT_COMPOSE) THEN
    ASM_SIMP_TAC[]]);;

(* Helper: restricting a subgroup of symmetric_group(s) to permutations of *)
(* a subset t gives a subgroup of symmetric_group(t).                      *)

let SUBGROUP_RESTRICT_PERMUTES = prove
 (`!s t (h:(A->A)->bool).
    t SUBSET s /\
    h subgroup_of (symmetric_group s)
    ==> (h INTER group_carrier(symmetric_group t)) subgroup_of
        (symmetric_group t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; INTER_SUBSET] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [(* I IN h *)
    ASM_MESON_TAC[subgroup_of; SYMMETRIC_GROUP];
    (* I permutes t *)
    REWRITE_TAC[PERMUTES_I];
    (* Closed under inverse *)
    X_GEN_TAC `p:A->A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(p:A->A) IN group_carrier(symmetric_group (s:A->bool))`
        ASSUME_TAC THENL
       [REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN
        MATCH_MP_TAC PERMUTES_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `inverse (p:A->A) =
         group_inv (symmetric_group (s:A->bool)) p` SUBST1_TAC THENL
       [REWRITE_TAC[SYMMETRIC_GROUP]; ALL_TAC] THEN
      ASM_MESON_TAC[IN_SUBGROUP_INV];
      MATCH_MP_TAC PERMUTES_INVERSE THEN ASM_REWRITE_TAC[]];
    (* Closed under composition *)
    MAP_EVERY X_GEN_TAC [`p:A->A`; `q:A->A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(p:A->A) IN group_carrier(symmetric_group (s:A->bool)) /\
                     (q:A->A) IN group_carrier(symmetric_group (s:A->bool))`
        STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN CONJ_TAC THEN
        MATCH_MP_TAC PERMUTES_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(p:A->A) o (q:A->A) =
         group_mul (symmetric_group (s:A->bool)) p q` SUBST1_TAC THENL
       [REWRITE_TAC[SYMMETRIC_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[]]]);;

(* Every permutation of a finite set is generated by transpositions.         *)
(* If a subgroup of S_s contains all transpositions, it contains all of S_s. *)

let ALL_TRANSPOSITIONS_GENERATE_SYMMETRIC = prove
 (`!s (h:(A->A)->bool).
    FINITE s /\
    h subgroup_of (symmetric_group s) /\
    (!a b. a IN s /\ b IN s /\ ~(a = b) ==> swap(a,b) IN h)
    ==> group_carrier(symmetric_group s) SUBSET h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM] THEN
  MATCH_MP_TAC PERMUTES_INDUCT_STRONG THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SYMMETRIC_GROUP] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Machinery for: transposition + p-cycle generates S_p                      *)
(* ------------------------------------------------------------------------- *)

(* group_pow in symmetric_group is independent of the underlying set *)

let SYMMETRIC_GROUP_POW = prove
 (`!s t (p:A->A) n.
     group_pow (symmetric_group s) p n =
     group_pow (symmetric_group t) p n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; SYMMETRIC_GROUP]);;

(* group_pow in symmetric_group preserves membership *)

let SYMMETRIC_GROUP_POW_IN = prove
 (`!s (p:A->A) n a.
     p permutes s /\ a IN s
     ==> group_pow (symmetric_group s) p n a IN s`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow; SYMMETRIC_GROUP; I_THM; o_THM] THENL
   [MESON_TAC[];
    ASM_MESON_TAC[PERMUTES_IN_IMAGE]]);;

(* An even power of a permutation is even, an odd power has the parity of    *)
(* the permutation.                                                          *)

let EVENPERM_GROUP_POW = prove
 (`!(p:A->A) s n.
        permutation p
        ==> (evenperm(group_pow (symmetric_group s) p n) <=>
             EVEN n \/ evenperm p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. permutation(group_pow (symmetric_group s) (p:A->A) n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; SYMMETRIC_GROUP; PERMUTATION_I;
                 PERMUTATION_COMPOSE];
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; SYMMETRIC_GROUP; EVENPERM_I; EVEN;
                 EVENPERM_COMPOSE] THEN
    CONV_TAC TAUT]);;

(* Element of prime order p in S_p has no fixed points *)

let PRIME_ORDER_PERM_NO_FIXPOINT = prove
 (`!s (f:A->A) a.
     FINITE s /\ prime(CARD s) /\
     f permutes s /\
     group_element_order (symmetric_group s) f = CARD s /\
     a IN s
     ==> ~(f a = a)`,
  REPEAT STRIP_TAC THEN
  (* f permutes s DELETE a *)
  SUBGOAL_THEN `(f:A->A) permutes (s DELETE (a:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC PERMUTES_SUPERSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_DIFF; IN_DELETE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) IN
    group_carrier(symmetric_group(s DELETE (a:A)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  (* f^(CARD s) = I in symmetric_group s *)
  SUBGOAL_THEN `group_pow (symmetric_group (s:A->bool))
    (f:A->A) (CARD s) = group_id(symmetric_group s)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ_ID; SYMMETRIC_GROUP; IN_ELIM_THM;
                 DIVIDES_REFL];
    ALL_TAC] THEN
  (* Transfer to symmetric_group(s DELETE a) *)
  SUBGOAL_THEN `group_pow (symmetric_group (s DELETE (a:A)))
    (f:A->A) (CARD(s:A->bool)) =
    group_id(symmetric_group(s DELETE a))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s DELETE (a:A)`; `s:A->bool`; `f:A->A`;
                    `CARD(s:A->bool)`] SYMMETRIC_GROUP_POW) THEN
    ASM_REWRITE_TAC[SYMMETRIC_GROUP];
    ALL_TAC] THEN
  (* group_element_order in symm(s DELETE a) divides CARD s *)
  SUBGOAL_THEN `group_element_order (symmetric_group(s DELETE (a:A)))
    (f:A->A) divides CARD(s:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  (* Since prime(CARD s), the order is 1 or CARD s *)
  SUBGOAL_THEN
    `group_element_order (symmetric_group(s DELETE (a:A)))
      (f:A->A) = 1 \/
     group_element_order (symmetric_group(s DELETE (a:A)))
      (f:A->A) = CARD(s:A->bool)` MP_TAC THENL
   [ASM_MESON_TAC[prime]; ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [(* Case: order = 1, so f = I *)
    MP_TAC(ISPECL [`symmetric_group(s DELETE (a:A))`; `f:A->A`]
      GROUP_ELEMENT_ORDER_EQ_1) THEN
    ASM_REWRITE_TAC[SYMMETRIC_GROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `symmetric_group(s:A->bool)` GROUP_ELEMENT_ORDER_ID) THEN
    REWRITE_TAC[SYMMETRIC_GROUP] THEN
    ASM_MESON_TAC[PRIME_1];
    (* Case: order = CARD s, so CARD s divides FACT(CARD s - 1) *)
    SUBGOAL_THEN `(CARD(s:A->bool)) divides FACT(CARD s - 1)` MP_TAC THENL
     [SUBGOAL_THEN
        `FINITE(group_carrier(symmetric_group(s DELETE (a:A))))`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; FINITE_DELETE]; ALL_TAC] THEN
      MP_TAC(ISPECL [`symmetric_group(s DELETE (a:A))`; `f:A->A`]
        GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CARD_SYMMETRIC_GROUP; FINITE_DELETE; CARD_DELETE];
      ASM_SIMP_TAC[DIVIDES_FACT_PRIME] THEN
      ASM_MESON_TAC[PRIME_0; PRIME_1;
        ARITH_RULE `~(p = 0) /\ ~(p = 1) ==> ~(p <= p - 1)`]]]);;

(* Helper: order of f^d is still CARD s when 0 < d < CARD s *)

let PRIME_ORDER_POW_PERM = prove
 (`!s (f:A->A) d.
     FINITE s /\ prime(CARD s) /\
     f permutes s /\
     group_element_order (symmetric_group s) f = CARD s /\
     0 < d /\ d < CARD s
     ==> group_element_order (symmetric_group s)
           (group_pow (symmetric_group s) f d) = CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `d:num`]
    GROUP_ELEMENT_ORDER_POW_GEN) THEN
  ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < d ==> ~(d = 0)`] THEN
  SUBGOAL_THEN `gcd(CARD(s:A->bool), d) = 1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COPRIME_GCD] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`CARD(s:A->bool)`; `d:num`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[DIV_1]]);;

(* Orbit of a prime-order permutation covers the whole set *)

let PRIME_ORDER_PERM_ORBIT = prove
 (`!s (f:A->A) a x.
     FINITE s /\ prime(CARD s) /\
     f permutes s /\
     group_element_order (symmetric_group s) f = CARD s /\
     a IN s /\ x IN s
     ==> ?k. k < CARD s /\
             group_pow (symmetric_group s) f k a = x`,
  REPEAT STRIP_TAC THEN
  (* Show IMAGE (\k. f^k a) {k | k < CARD s} = s *)
  SUBGOAL_THEN
    `IMAGE (\k. group_pow (symmetric_group (s:A->bool)) (f:A->A) k a)
           {k | k < CARD s} = s` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* IMAGE is a subset of s *)
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SYMMETRIC_GROUP_POW_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* CARD of IMAGE = CARD s by injectivity *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `CARD {k:num | k < CARD(s:A->bool)}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    (* Injectivity: f^i(a) = f^j(a) with i,j < p ==> i = j *)
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    (* Suffices to show: for any d with 0 < d < CARD s,
       f^d(a) <> a. Then i = j by contradiction. *)
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
    (* Derive a contradictory fixed point *)
    SUBGOAL_THEN `?d. 0 < d /\ d < CARD(s:A->bool) /\
      group_pow (symmetric_group s) (f:A->A) d a = a` MP_TAC THENL
     [ASM_CASES_TAC `i:num < j` THENL
       [EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        (* f^j(a) = (f^i o f^{j-i})(a), and
           f^j(a) = f^i(a) *)
        MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`;
                        `i:num`; `j - i:num`] GROUP_POW_ADD) THEN
        ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[ARITH_RULE `i < j ==> i + (j - i) = j:num`] THEN
        REWRITE_TAC[SYMMETRIC_GROUP; o_THM] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
          [`group_pow (symmetric_group (s:A->bool)) (f:A->A) i`;
           `s:A->bool`] PERMUTES_INJECTIVE) THEN
        ANTS_TAC THENL
         [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `i:num`]
            GROUP_POW) THEN
          ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
          ALL_TAC] THEN
        DISCH_THEN(fun th -> MP_TAC(fst(EQ_IMP_RULE(SPECL
          [`group_pow (symmetric_group (s:A->bool)) (f:A->A) (j - i) (a:A)`;
           `a:A`] th)))) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC
           `group_pow (symmetric_group (s:A->bool)) (f:A->A) j =
            group_pow (symmetric_group s) f i o
            group_pow (symmetric_group s) f (j - i)` THEN
          DISCH_THEN(fun th ->
            REWRITE_TAC[GSYM(REWRITE_RULE[o_THM] (AP_THM th `a:A`))]) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[]];
        (* i > j case: symmetric, use i - j *)
        EXISTS_TAC `i - j:num` THEN CONJ_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`;
                        `j:num`; `i - j:num`] GROUP_POW_ADD) THEN
        ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[ARITH_RULE
          `~(i < j) /\ ~(i:num = j) ==> j + (i - j) = i`] THEN
        REWRITE_TAC[SYMMETRIC_GROUP; o_THM] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
          [`group_pow (symmetric_group (s:A->bool)) (f:A->A) j`;
           `s:A->bool`] PERMUTES_INJECTIVE) THEN
        ANTS_TAC THENL
         [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `j:num`]
            GROUP_POW) THEN
          ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
          ALL_TAC] THEN
        DISCH_THEN(fun th -> MP_TAC(fst(EQ_IMP_RULE(SPECL
          [`group_pow (symmetric_group (s:A->bool)) (f:A->A) (i - j) (a:A)`;
           `a:A`] th)))) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC
           `group_pow (symmetric_group (s:A->bool)) (f:A->A) i =
            group_pow (symmetric_group s) f j o
            group_pow (symmetric_group s) f (i - j)` THEN
          DISCH_THEN(fun th ->
            REWRITE_TAC[GSYM(REWRITE_RULE[o_THM] (AP_THM th `a:A`))]) THEN
          FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]);
          REWRITE_TAC[]]];
      ALL_TAC] THEN
    (* Now we have d with 0 < d < CARD s and f^d(a) = a *)
    STRIP_TAC THEN
    SUBGOAL_THEN
      `group_pow (symmetric_group (s:A->bool)) (f:A->A) d
       permutes s` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `d:num`]
        GROUP_POW) THEN
      ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `group_element_order (symmetric_group (s:A->bool))
        (group_pow (symmetric_group s) (f:A->A) d) = CARD s`
      ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_ORDER_POW_PERM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A->bool`;
      `group_pow (symmetric_group (s:A->bool)) (f:A->A) d`;
      `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CARD_NUMSEG_LT]]);;

(* Helper: conjugate of swap(a,b) by f^k is swap(f^k a, f^k b) *)

let SWAP_CONJUGATE_IN_SUBGROUP = prove
 (`!s (f:A->A) a b h k.
     FINITE s /\
     h subgroup_of symmetric_group s /\
     f permutes s /\
     f IN h /\
     swap(a,b) IN h /\
     a IN s /\ b IN s
     ==> swap(group_pow (symmetric_group s) f k a,
              group_pow (symmetric_group s) f k b) IN h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `group_pow (symmetric_group (s:A->bool)) (f:A->A) k permutes s`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `k:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `swap(group_pow (symmetric_group (s:A->bool)) (f:A->A) k a,
          group_pow (symmetric_group s) f k b) =
     group_conjugation (symmetric_group s)
       (group_pow (symmetric_group s) f k) (swap(a:A,b))`
    SUBST1_TAC THENL
   [REWRITE_TAC[group_conjugation; SYMMETRIC_GROUP; o_ASSOC] THEN
    MP_TAC(ISPECL [`group_pow (symmetric_group (s:A->bool)) (f:A->A) k`;
                    `s:A->bool`; `a:A`; `b:A`] SWAP_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    REWRITE_TAC[o_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_POW THEN
  ASM_REWRITE_TAC[]);;

(* A transposition and a p-cycle generate S_p. The key step is showing that *)
(* swap(a,x) IN h for all x in s, by setting g = f^m where b = g(a)         *)
(* and inducting on k to get swap(a, g^k(a)) IN h using SWAP_TRIPLE.        *)

let TRANSPOSITION_PCYCLE_GENERATES = prove
 (`!s (f:A->A) a b h.
     FINITE s /\ prime(CARD s) /\
     h subgroup_of symmetric_group s /\
     f IN h /\
     group_element_order (symmetric_group s) f = CARD s /\
     swap(a,b) IN h /\
     a IN s /\ b IN s /\ ~(a = b)
     ==> group_carrier(symmetric_group s) SUBSET h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) permutes s` ASSUME_TAC THENL
   [MP_TAC(ISPEC `symmetric_group(s:A->bool)` SUBGROUP_OF_IMP_SUBSET) THEN
    DISCH_THEN(MP_TAC o SPEC `h:(A->A)->bool`) THEN
    ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Step 1: Show swap(x,y) IN h for all x,y IN s with x <> y *)
  MATCH_MP_TAC ALL_TRANSPOSITIONS_GENERATE_SYMMETRIC THEN
  ASM_REWRITE_TAC[] THEN
  (* Step 2: First show swap(a,x) IN h for all x IN s with x <> a *)
  SUBGOAL_THEN `!x:A. x IN s /\ ~(x = a) ==> swap(a,x) IN h`
    ASSUME_TAC THENL
   [ALL_TAC;
    (* Then derive swap(x,y) IN h for all x,y IN s *)
    MAP_EVERY X_GEN_TAC [`x':A`; `y':A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x':A) = a` THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(y':A) = a` THENL
     [ASM_REWRITE_TAC[SWAP_SYM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `swap(x':A,y') =
      group_mul (symmetric_group (s:A->bool))
        (swap(a,x'))
        (group_mul (symmetric_group s) (swap(a,y')) (swap(a:A,x')))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SYMMETRIC_GROUP] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SWAP_TRIPLE_ALT THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]] THEN
  (* Now prove: for all x IN s with x <> a, swap(a,x) IN h *)
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  (* b = f^m(a) for some m with 0 < m < p by orbit *)
  MP_TAC(ISPECL [`s:A->bool`; `f:A->A`; `a:A`; `b:A`]
    PRIME_ORDER_PERM_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[LT_NZ] THEN
    UNDISCH_TAC
     `group_pow (symmetric_group (s:A->bool)) (f:A->A) m a = b` THEN
    ASM_REWRITE_TAC[group_pow; SYMMETRIC_GROUP; I_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* Let g = f^m. g permutes s with order p, and g(a) = b *)
  ABBREV_TAC `g:A->A = group_pow (symmetric_group s) f m` THEN
  SUBGOAL_THEN `(g:A->A) permutes s` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `f:A->A`; `m:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order (symmetric_group (s:A->bool)) (g:A->A) =
                CARD s` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`s:A->bool`; `f:A->A`; `m:num`]
      PRIME_ORDER_POW_PERM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) a = b` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) IN h` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `swap(a:A,b) IN h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* c = g^n(a) for some n with 0 < n < p by orbit *)
  MP_TAC(ISPECL [`s:A->bool`; `g:A->A`; `a:A`; `c:A`]
    PRIME_ORDER_PERM_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[LT_NZ] THEN
    UNDISCH_TAC
     `group_pow (symmetric_group (s:A->bool)) (g:A->A) n a = c` THEN
    ASM_REWRITE_TAC[group_pow; SYMMETRIC_GROUP; I_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* Rewrite c back to g^n(a) so the induction result can match *)
  UNDISCH_TAC `group_pow (symmetric_group (s:A->bool)) (g:A->A) n a = c` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  (* Goal is now: swap(a, group_pow ... g n a) IN h *)
  SUBGOAL_THEN
    `!k. 0 < k /\ k < CARD(s:A->bool)
         ==> swap(a:A, group_pow (symmetric_group s) (g:A->A) k a) IN h`
    (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [(* Base: n = 1, g^1(a) = g(a) = b, swap(a,b) IN h *)
    ASM_REWRITE_TAC[ONE; group_pow; SYMMETRIC_GROUP; o_THM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `swap(a:A, group_pow (symmetric_group (s:A->bool)) (g:A->A) k a) IN h`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* g^{SUC k}(a) = g(g^k(a)) *)
  SUBGOAL_THEN
    `group_pow (symmetric_group (s:A->bool)) (g:A->A) (SUC k) a =
     g(group_pow (symmetric_group s) g k a)`
    SUBST1_TAC THENL
   [REWRITE_TAC[group_pow; SYMMETRIC_GROUP; o_THM]; ALL_TAC] THEN
  ABBREV_TAC
    `x0 = group_pow (symmetric_group (s:A->bool)) (g:A->A) k (a:A)` THEN
  (* x0 IN s *)
  SUBGOAL_THEN `(x0:A) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN MATCH_MP_TAC SYMMETRIC_GROUP_POW_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* x0 <> a *)
  SUBGOAL_THEN `~((x0:A) = a)` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    MP_TAC(ISPECL [`s:A->bool`;
      `group_pow (symmetric_group (s:A->bool)) (g:A->A) k`;
      `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `g:A->A`; `k:num`]
          GROUP_POW) THEN
        ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
        MP_TAC(ISPECL [`s:A->bool`; `g:A->A`; `k:num`]
          PRIME_ORDER_POW_PERM) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  (* g(x0) <> a: g^{SUC k} has no fixed points *)
  SUBGOAL_THEN `~((g:A->A) (x0:A) = a)` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    SUBGOAL_THEN
      `(g:A->A) (group_pow (symmetric_group (s:A->bool)) g k a) =
       group_pow (symmetric_group s) g (SUC k) a`
      SUBST1_TAC THENL
     [REWRITE_TAC[group_pow; SYMMETRIC_GROUP; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A->bool`;
      `group_pow (symmetric_group (s:A->bool)) (g:A->A) (SUC k)`;
      `a:A`] PRIME_ORDER_PERM_NO_FIXPOINT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `g:A->A`; `SUC k`]
          GROUP_POW) THEN
        ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM];
        MP_TAC(ISPECL [`s:A->bool`; `g:A->A`; `SUC k`]
          PRIME_ORDER_POW_PERM) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  (* g(x0) <> x0: g has no fixed points *)
  SUBGOAL_THEN `~((g:A->A) (x0:A) = x0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->bool`; `g:A->A`; `x0:A`]
      PRIME_ORDER_PERM_NO_FIXPOINT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* swap(x0, g(x0)) IN h by conjugation *)
  SUBGOAL_THEN `swap(x0:A, (g:A->A) x0) IN h` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    (* g^k(a) and g(g^k(a)) = g^k(g(a)) = g^k(b) *)
    SUBGOAL_THEN
      `(g:A->A)(group_pow (symmetric_group (s:A->bool)) g k a) =
       group_pow (symmetric_group s) g k b`
      SUBST1_TAC THENL
     [SUBGOAL_THEN
        `(g:A->A)(group_pow (symmetric_group (s:A->bool)) g k a) =
         group_pow (symmetric_group s) g k ((g:A->A) a)`
        SUBST1_TAC THENL
       [(* g(g^k(a)) = g^{k+1}(a) = g^k(g(a)) *)
        SUBGOAL_THEN
          `(g:A->A)(group_pow (symmetric_group (s:A->bool)) g k a) =
           group_pow (symmetric_group s) g (SUC k) a`
          SUBST1_TAC THENL
         [REWRITE_TAC[group_pow; SYMMETRIC_GROUP; o_THM]; ALL_TAC] THEN
        REWRITE_TAC[ADD1] THEN
        MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `g:A->A`;
                        `k:num`; `1`] GROUP_POW_ADD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[SYMMETRIC_GROUP; o_THM] THEN
        MP_TAC(ISPECL [`symmetric_group(s:A->bool)`; `g:A->A`]
          GROUP_POW_1) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SWAP_CONJUGATE_IN_SUBGROUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* swap(a, g(x0)) = swap(a,x0) o swap(x0,g x0) o swap(a,x0) *)
  SUBGOAL_THEN `swap(a:A, (g:A->A) x0) =
    group_mul (symmetric_group (s:A->bool))
      (swap(a,x0))
      (group_mul (symmetric_group s) (swap(x0, g x0)) (swap(a:A,x0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SYMMETRIC_GROUP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SWAP_TRIPLE THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]);;

(* Main theorem: transitive subgroup with transposition generates S_p *)

let TRANSITIVE_TRANSPOSITION_GENERATES_SYMMETRIC = prove
 (`!s (a:A) b h.
     FINITE s /\ prime(CARD s) /\
     h subgroup_of symmetric_group s /\
     (!x y. x IN s /\ y IN s ==> ?g. g IN h /\ g x = y) /\
     swap(a,b) IN h /\
     a IN s /\ b IN s /\ ~(a = b)
     ==> group_carrier(symmetric_group s) SUBSET h`,
  REPEAT STRIP_TAC THEN
  (* Step 1: h is finite *)
  SUBGOAL_THEN `FINITE(h:(A->A)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(symmetric_group(s:A->bool))` THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP] THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  (* Step 2: Set up group action of subgroup on s *)
  ABBREV_TAC `H:(A->A)group = subgroup_generated (symmetric_group s) h` THEN
  SUBGOAL_THEN `group_carrier(H:(A->A)group) = h` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(H:(A->A)group))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_action (H:(A->A)group) (s:A->bool) (\f x. f x)`
    ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
    REWRITE_TAC[SYMMETRIC_GROUP_ACTION];
    ALL_TAC] THEN
  (* Step 3: Orbit of a under H = s (by transitivity) *)
  SUBGOAL_THEN
    `group_orbit (H:(A->A)group) (s:A->bool) (\f x. f x) a = s`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ORBIT_SUBSET];
      REWRITE_TAC[SUBSET; IN_GROUP_ORBIT] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Step 4: By orbit-stabilizer, CARD s divides CARD h *)
  SUBGOAL_THEN `CARD(s:A->bool) divides CARD(h:(A->A)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`H:(A->A)group`; `s:A->bool`;
                    `\(f:A->A) (x:A). f x`; `a:A`]
      ORBIT_STABILIZER_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REWRITE_TAC[divides] THEN
    EXISTS_TAC `CARD(group_stabilizer (H:(A->A)group) (\f x. f x) (a:A))` THEN
    ASM_MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  (* Step 5: By Cauchy, H has element of order CARD s *)
  MP_TAC(ISPECL [`H:(A->A)group`; `CARD(s:A->bool)`]
    CAUCHY_GROUP_THEOREM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  (* Step 6: g has order CARD s in symmetric_group s *)
  SUBGOAL_THEN
    `group_element_order (symmetric_group (s:A->bool)) (g:A->A) = CARD s`
    ASSUME_TAC THENL
   [UNDISCH_TAC
      `group_element_order (H:(A->A)group) (g:A->A) = CARD(s:A->bool)` THEN
    EXPAND_TAC "H" THEN
    REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  (* Step 7: g IN h *)
  SUBGOAL_THEN `(g:A->A) IN h` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* Step 8: Apply TRANSPOSITION_PCYCLE_GENERATES *)
  MATCH_MP_TAC TRANSPOSITION_PCYCLE_GENERATES THEN
  MAP_EVERY EXISTS_TAC [`g:A->A`; `a:A`; `b:A`] THEN
  ASM_REWRITE_TAC[]);;

(* Corollary: a monomorphism with such an image is an isomorphism onto S_p *)

let TRANSITIVE_TRANSPOSITION_SYMMETRIC_ISOMORPHISM = prove
 (`!G (rho:A->B->B) s a b.
        FINITE s /\ prime(CARD s) /\
        group_monomorphism(G,symmetric_group s) rho /\
        (!x y. x IN s /\ y IN s
               ==> ?g. g IN group_image(G,symmetric_group s) rho /\ g x = y) /\
        swap(a,b) IN group_image(G,symmetric_group s) rho /\
        a IN s /\ b IN s /\ ~(a = b)
        ==> group_isomorphism(G,symmetric_group s) rho`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  MP_TAC(ISPECL [`s:B->bool`; `a:B`; `b:B`;
                 `group_image(G,symmetric_group s) (rho:A->B->B)`]
    TRANSITIVE_TRANSPOSITION_GENERATES_SYMMETRIC) THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_IMAGE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]);
    UNDISCH_TAC
     `group_carrier(symmetric_group s) SUBSET
      group_image(G,symmetric_group s) (rho:A->B->B)` THEN
    REWRITE_TAC[group_image]]);;

(* ------------------------------------------------------------------------- *)
(* The action of a group on the right cosets of a subgroup h in terms of     *)
(* representatives. If r is a set of representatives of the right cosets     *)
(* (every element of the group lies in right_coset G h y for exactly one y   *)
(* in r; see the theorems RIGHT_COSET_REPRESENTATIVES_EXIST and so on of     *)
(* Library/grouptheory.ml), then right multiplication by an element g of the *)
(* group permutes r up to left factors in h: there is a permutation p of r   *)
(* such that x g lies in right_coset G h (p x) for all x in r.               *)
(* ------------------------------------------------------------------------- *)

let RIGHT_COSET_REPRESENTATIVES_PERMUTES = prove
 (`!G h r g:A.
        h subgroup_of G /\ r SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?!y. y IN r /\ x IN right_coset G h y) /\
        g IN group_carrier G
        ==> ?p. p permutes r /\
                !x. x IN r ==> group_mul G x g IN right_coset G h (p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `r:A->bool`]
    RIGHT_COSET_REPRESENTATIVES_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN r ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G
            ==> (right_coset G h (group_mul G x g) =
                 right_coset G h (group_mul G y g) <=>
                 right_coset G h x = right_coset G h y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G x y g:A.
          x IN group_carrier G /\ y IN group_carrier G /\
          g IN group_carrier G
          ==> group_div G (group_mul G x g) (group_mul G y g) =
              group_div G x y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. !x:A. x IN r
              ==> p x IN r /\ group_mul G x g IN right_coset G h (p x)`
  (X_CHOOSE_TAC `p:A->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_MESON_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `\x:A. if x IN r then p x else x` THEN
  REWRITE_TAC[PERMUTES] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!x:A. x IN r
          ==> right_coset G h (p x) = right_coset G h (group_mul G x g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`G:A group`; `h:A->bool`; `group_mul G x g:A`; `(p:A->A) x`]
     IN_RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`x:A`; `y:A`] o
      check (is_eq o rand o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `y:A` th) THEN MP_TAC(SPEC `x:A` th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?x:A. x IN r /\ group_mul G y (group_inv G g) IN right_coset G h x`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o
        check (is_exists o rand o snd o strip_forall o concl)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`(p:A->A) x`; `y:A`] o
      check (is_eq o rand o snd o strip_forall o concl)) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:A`; `group_mul G y (group_inv G g):A`]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G y (group_inv G g)) g:A = y` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GSYM IN_RIGHT_COSET_EQ; GROUP_MUL; GROUP_INV]]]);;
