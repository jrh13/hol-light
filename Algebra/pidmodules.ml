(* ========================================================================= *)
(* Finitely generated modules over a principal ideal domain: structure and   *)
(* uniqueness.                                                               *)
(*                                                                           *)
(*   module_primary_component r M p   the elements of M that a power of p    *)
(*                                    kills                                  *)
(*   module_layer r M p i             M[p] INTER p^i M: the elements p^i y   *)
(*                                    that p kills                           *)
(*                                                                           *)
(* Over a PID r a submodule of a finite free module is free of no larger     *)
(* rank, a finitely generated torsion-free module is free, and the torsion   *)
(* submodule of a finitely generated module has a free complement and is a   *)
(* direct sum of cyclic primary modules. So a module is finitely generated   *)
(* exactly when it is isomorphic to r^n x r/(p_1^k_1) x ... x r/(p_m^k_m)    *)
(* with primes p_j and k_j >= 1 (PID_MODULE_STRUCTURE_THEOREM), and exactly  *)
(* when it is isomorphic to r^n x r/(d_1) x ... x r/(d_s) with nonzero       *)
(* non-units d_1 | d_2 | ... | d_s (PID_MODULE_STRUCTURE_THEOREM_INVARIANT). *)
(* Here r^n is free_module r (1..n), r/(d) is                                *)
(* quotient_module (ring_module r) (ideal_generated r {d}), and the product  *)
(* of the cyclic modules is a sum_module over 1..m. The rank n, the p_j^k_j  *)
(* up to their order and associates, and the d_i up to associates are        *)
(* determined by the module (PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE,          *)
(* PID_MODULE_INVARIANT_FACTORS_UNIQUE). The last section has Baer's         *)
(* criterion for the modules r/i (PID_QUOTIENT_RING_MODULE_BAER).            *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Submodules of free modules. Over a PID a submodule of the span of a       *)
(* finite independent set b has a finite independent spanning set with at    *)
(* most CARD b elements (PID_SUBMODULE_SPAN_INDEPENDENT), by induction on b: *)
(* the coefficients at one element of b form an ideal, which is principal.   *)
(* In particular a submodule of a finite free module is free of no larger    *)
(* rank. So an independent set inside the span of a finite set c has at most *)
(* CARD c elements (PID_INDEPENDENT_LE_SPAN), and a complement of a          *)
(* submodule u is zero if the module has a finite basis no larger than one   *)
(* of u.                                                                     *)
(* ------------------------------------------------------------------------- *)

let PID_SUBMODULE_SPAN_INDEPENDENT = prove
 (`!r G (e:A->B->B) b.
        PID r /\ module r (G,e) /\ FINITE b /\ module_independent r (G,e) b
        ==> !s. submodule r (G,e) s /\ s SUBSET module_span r (G,e) b
                ==> ?c. FINITE c /\ c SUBSET s /\ CARD c <= CARD b /\
                        module_independent r (G,e) c /\
                        module_span r (G,e) c = s`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES; LE_REFL;
                MODULE_INDEPENDENT_EMPTY] THEN
    SUBGOAL_THEN
     `module_span r (G,e) {} SUBSET {group_id G} /\
      group_id G IN module_span r (G,(e:A->B->B)) {} /\ group_id G IN s`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
        ASM_SIMP_TAC[MODULE_SPAN_0];
        ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; subgroup_of]];
      UNDISCH_TAC `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) {}` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_independent r (G,(e:A->B->B)) t /\ x IN group_carrier G /\
    t SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
      EXISTS_TAC `(x:B) INSERT t` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
      SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (fun th -> MP_TAC(SPEC
   `s INTER module_span r (G,(e:A->B->B)) t`
   (MP th (ASSUME `module_independent r (G,(e:A->B->B)) t`)))) THEN
  ASM_SIMP_TAC[SUBMODULE_INTER; SUBMODULE_MODULE_SPAN; INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> ?a m. a IN ring_carrier r /\ m IN module_span r (G,e) t /\
                  w = group_mul G ((e:A->B->B) a x) m`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT t)`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) (x INSERT t)`;
        `(w:B) IN s`] THEN SET_TAC[];
      ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                 `t:B->bool`; `x:B`] RING_IDEAL_MODULE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP
    (CONJUNCT2(GEN_REWRITE_RULE I [PID] th)))) THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) t subgroup_of G /\ s subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  ASM_CASES_TAC `d = ring_0 (r:A ring)` THENL
   [SUBGOAL_THEN `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) t`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul G ((e:A->B->B) a x) m`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `a = ring_0 (r:A ring)` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_divides:A ring->A->A->bool`))
              (concl th))) THEN
        ASM_REWRITE_TAC[RING_DIVIDES_ZERO] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        EXISTS_TAC `m:B` THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    EXISTS_TAC `c:B->bool` THEN
    SUBGOAL_THEN `s INTER module_span r (G,(e:A->B->B)) t = s` SUBST_ALL_TAC
    THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) t` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m0. m0 IN module_span r (G,(e:A->B->B)) t /\
         group_mul G (e d x) m0 IN s`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `d:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_divides:A ring->A->A->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m0:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `v = group_mul G ((e:A->B->B) d x) m0` THEN
  SUBGOAL_THEN `(v:B) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  EXISTS_TAC `(v:B) INSERT c` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT];
    REWRITE_TAC[INSERT_SUBSET] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `c SUBSET s INTER module_span r (G,(e:A->B->B)) t` THEN
    SET_TAC[];
    ASM_SIMP_TAC[CARD_CLAUSES] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`k:A`; `n:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:B) IN module_span r (G,(e:A->B->B)) t /\
                  (n:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) k v) n =
      group_mul G (e (ring_mul r k d) x) (group_mul G (e k m0) n)`
    SUBST1_TAC THENL
     [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`; `t:B->bool`;
                   `ring_mul r k d:A`;
                   `group_mul G ((e:A->B->B) k m0) n`]
      MODULE_INDEPENDENT_INSERT_IMP) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `integral_domain (r:A ring)` THEN
      REWRITE_TAC[integral_domain] THEN ASM_SMT_TAC[]];
    X_GEN_TAC `w:B` THEN EQ_TAC THENL
     [SPEC_TAC(`w:B`,`w:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `c SUBSET s INTER module_span r (G,(e:A->B->B)) t` THEN
      UNDISCH_TAC `(v:B) IN s` THEN SET_TAC[];
      DISCH_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) o
      C MP (ASSUME `(w:B) IN s`) o SPEC `w:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul G ((e:A->B->B) a x) m`)) (concl th))) THEN
    SUBGOAL_THEN `group_mul G ((e:A->B->B) a x) m IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B) IN s` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_divides r d (a:A)` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_divides:A ring->A->A->bool`))
            (concl th))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)))] THEN
    SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) q (e d x) = e a x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) q v = group_mul G (e a x) (e q m0)`
    ASSUME_TAC THENL [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `w = group_mul G ((e:A->B->B) q v)
                      (group_mul G m (group_inv G (e q m0)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABELIAN_GROUP_MUL_CANCEL_LEMMA THEN
      MODULE_ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) q v IN s /\
      group_mul G m (group_inv G ((e:A->B->B) q m0)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
        ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G m (group_inv G ((e:A->B->B) q m0)) IN s`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul G m (group_inv G ((e:A->B->B) q m0)) =
        group_mul G (group_inv G (e q v)) w`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM((fun th ->
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) o
          check (fun th -> is_eq(concl th) && lhand(concl th) = `w:B` &&
                           can (find_term ((=) `group_inv:B group->B->B`))
                               (concl th))) THEN
        SUBGOAL_THEN `(e:A->B->B) q v IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC IN_SUBGROUP_INV THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`; `v:B`]
      MODULE_SPAN_INSERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`q:A`; `group_mul G m (group_inv G ((e:A->B->B) q m0))`] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME
     `module_span r (G,(e:A->B->B)) c = s INTER module_span r (G,e) t`;
     IN_INTER] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[]]);;

let PID_SUBMODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) s.
        PID r /\ FINITE k /\ submodule r (free_module r k) s
        ==> ?b. FINITE b /\ b SUBSET s /\ CARD b <= CARD k /\
                module_independent r (free_module r k) b /\
                module_span r (free_module r k) b = s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_BASIS_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  UNDISCH_TAC `submodule r (free_module (r:A ring) (k:K->bool)) s` THEN
  REWRITE_TAC[FREE_MODULE_ALT; module_basis] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sum_group k (\i:K. ring_additive_group (r:A ring))`;
    `\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))`;
    `IMAGE (free_module_basis (r:A ring) k) (k:K->bool)`]
   PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `s:(K->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (free_module_basis (r:A ring) k) (k:K->bool))` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE]);;

let PID_SUBMODULE_FINITE_BASIS = prove
 (`!(r:A ring) G (e:A->B->B) s n.
        PID r /\ module r (G,e) /\ FINITE s /\ module_basis r (G,e) s /\
        submodule r (G,e) n
        ==> ?b. FINITE b /\ CARD b <= CARD s /\
                module_basis r (subgroup_generated G n,e) b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:B->bool`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[module_basis; MODULE_INDEPENDENT_SUBGROUP_GENERATED;
               MODULE_SPAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let PID_INDEPENDENT_LE_SPAN = prove
 (`!r G (e:A->B->B) b c.
        PID r /\ module r (G,e) /\ FINITE c /\ c SUBSET group_carrier G /\
        module_independent r (G,e) b /\ b SUBSET module_span r (G,e) c
        ==> FINITE b /\ CARD b <= CARD c`,
  let lemma = prove
   (`!r G (e:A->B->B) b c.
          PID r /\ module r (G,e) /\ FINITE c /\
          module_independent r (G,e) c /\
          module_independent r (G,e) b /\ b SUBSET module_span r (G,e) c
          ==> FINITE b /\ CARD b <= CARD c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `s = module_span r (G,e:A->B->B) b` THEN
    SUBGOAL_THEN
     `submodule r (G,e:A->B->B) s /\ s SUBSET module_span r (G,e) c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ b SUBSET s`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
        EXPAND_TAC "s" THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
      PID_SUBMODULE_SPAN_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                   `e:A->B->B`; `d:B->bool`; `b:B->bool`]
      MODULE_BASIS_FINITE_CARD) THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; module_basis; TRIVIAL_RING_10;
                 MODULE_INDEPENDENT_SUBGROUP_GENERATED;
                 MODULE_SPAN_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:B->bool`; `G:B group`; `e:A->B->B`;
                 `\y:B. y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `ph = \x:B->A. group_sum G c (\y. (e:A->B->B) (x y) y)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?g. !y:B. y IN b
              ==> g y IN group_carrier(FST(free_module (r:A ring) c)) /\
                  (ph:(B->A)->B) (g y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (c:B->bool))`;
    `SND(free_module (r:A ring) (c:B->bool))`; `IMAGE (g:B->B->A) b`;
    `IMAGE (free_module_basis (r:A ring) (c:B->bool)) c`] lemma) THEN
  ASM_SIMP_TAC[PAIR; MODULE_FREE_MODULE; FINITE_IMAGE;
               MODULE_INDEPENDENT_FREE_MODULE_BASIS;
               MODULE_SPAN_FREE_MODULE_BASIS] THEN
  SUBGOAL_THEN
   `!u v:B. u IN b /\ v IN b /\ (g:B->B->A) u = g v ==> u = v`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (c:B->bool))`;
      `SND(free_module (r:A ring) (c:B->bool))`; `G:B group`; `e:A->B->B`;
      `ph:(B->A)->B`; `IMAGE (g:B->B->A) b`]
     MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    SUBGOAL_THEN `IMAGE (ph:(B->A)->B) (IMAGE (g:B->B->A) b) = b`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM SET_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`g:B->B->A`; `b:B->bool`] FINITE_IMAGE_INJ_EQ) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (free_module_basis (r:A ring) (c:B->bool)) c)` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
    MP_TAC(ISPECL [`g:B->B->A`; `b:B->bool`] CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let PID_MODULE_COMPLEMENT_TRIVIAL = prove
 (`!(r:A ring) G (e:A->B->B) b u w bu.
        PID r /\ module r (G,e) /\ FINITE b /\ module_basis r (G,e) b /\
        submodule r (G,e) u /\ submodule r (G,e) w /\
        u INTER w = {group_id G} /\ group_setmul G u w = group_carrier G /\
        FINITE bu /\ module_basis r (subgroup_generated G u,e) bu /\
        CARD b <= CARD bu
        ==> w = {group_id G}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_ring (r:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `PID (r:A ring)` THEN
    SIMP_TAC[PID; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `w:B->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bw:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`;
                 `w:B->bool`; `bu:B->bool`; `bw:B->bool`]
    MODULE_BASIS_UNION_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `bu UNION bw:B->bool`] MODULE_BASIS_FINITE_CARD) THEN
  ASM_REWRITE_TAC[GSYM TRIVIAL_RING_10] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(bu:B->bool) SUBSET u /\ (bw:B->bool) SUBSET w`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (subgroup_generated G w,(e:A->B->B))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_id G IN (bw:B->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated G (w:B->bool),(e:A->B->B))`;
                   `bw:B->bool`] MODULE_INDEPENDENT_NONZERO) THEN
    ASM_REWRITE_TAC[FST; SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[module_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bu:B->bool) INTER bw = {}` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(bw:B->bool) = {}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM CARD_EQ_0] THEN
    MP_TAC(ISPECL [`bu:B->bool`; `bw:B->bool`] CARD_UNION) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `CARD(b:B->bool) <= CARD(bu:B->bool)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  UNDISCH_TAC `module_basis r (subgroup_generated G w,(e:A->B->B)) bw` THEN
  ASM_REWRITE_TAC[module_basis] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[INTER_EMPTY; EMPTY_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (w:B->bool)`;
                   `e:A->B->B`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED];
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely generated torsion-free modules over a PID are free               *)
(* (PID_TORSION_FREE_FREE): for some nonzero d the multiples d x lie in the  *)
(* span of an independent subset of the generators                           *)
(* (MODULE_SPAN_INDEPENDENT_MULTIPLE of Algebra/modules.ml), whose           *)
(* submodules are free, and x |-> d x is injective. So a saturated submodule *)
(* n of a finitely generated module M (c x IN n for c nonzero only if        *)
(* x IN n) is the image of a projection of M                                 *)
(* (PID_SATURATED_SUBMODULE_RETRACTION): M/n is torsion-free, hence free, so *)
(* the quotient map has a right inverse.                                     *)
(* ------------------------------------------------------------------------- *)

let PID_TORSION_FREE_FREE = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = {group_id G}
        ==> finite_free_module r (G,e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finitely_generated_module; finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    (LABEL_TAC "tor")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`]
    MODULE_SPAN_INDEPENDENT_MULTIPLE) THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `d:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_homomorphism (G,G) ((e:A->B->B) d)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\ ~(x = y)
          ==> ~((e:A->B->B) d x = e d y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) d`]
      GROUP_MONOMORPHISM_ALT) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REMOVE_THEN "tor" (MP_TAC o REWRITE_RULE
       [module_torsion; EXTENSION; IN_ELIM_THM; IN_SING]) THEN
      ASM_MESON_TAC[INTEGRAL_DOMAIN_REGULAR; PID_IMP_INTEGRAL_DOMAIN];
      MESON_TAC[]];
    REMOVE_THEN "tor" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE ((e:A->B->B) d) (group_carrier G)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,
                      e:A->B->B)`;
                     `(e:A->B->B) d`; `group_carrier G:B->bool`]
        SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; SUBMODULE_CARRIER];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!w. w IN c ==> ?x. x IN group_carrier G /\ (e:A->B->B) d x = w`
  MP_TAC THENL
   [UNDISCH_TAC `(c:B->bool) SUBSET IMAGE ((e:A->B->B) d) (group_carrier G)`
    THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:B->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `IMAGE (p:B->B) c SUBSET group_carrier G /\
                IMAGE ((e:A->B->B) d) (IMAGE p c) = c`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (p:B->B) c` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; module_basis] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(e:A->B->B) d`; `IMAGE (p:B->B) c`]
      MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `(e:A->B->B) d`; `IMAGE (p:B->B) c`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (p:B->B) c`]
    MODULE_SPAN_SUBSET) THEN
  MAP_EVERY UNDISCH_TAC
   [`!x y. x IN group_carrier G /\ y IN group_carrier G /\ ~(x = y)
           ==> ~((e:A->B->B) d x = e d y)`;
    `IMAGE ((e:A->B->B) d) (module_span r (G,e) (IMAGE (p:B->B) c)) =
     IMAGE (e d) (group_carrier G)`] THEN
  SET_TAC[]);;

let PID_SATURATED_SUBMODULE_RETRACTION = prove
 (`!(r:A ring) G (e:A->B->B) n.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\
        (!c x. c IN ring_carrier r /\ ~(c = ring_0 r) /\
               x IN group_carrier G /\ e c x IN n
               ==> x IN n)
        ==> ?q. module_homomorphism r ((G,e),(G,e)) q /\
                (!x. x IN group_carrier G ==> q x IN n) /\
                (!x. x IN n ==> q x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (r:A ring) /\ noetherian_ring r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN ASM_MESON_TAC[PID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(n:B->bool) subgroup_of G /\ n normal_subgroup_of G /\
    n SUBSET group_carrier G /\ abelian_group (G:B group)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `Mq = quotient_module (G:B group,(e:A->B->B)) n` THEN
  SUBGOAL_THEN
   `module r (Mq:(B->bool)group#(A->(B->bool)->(B->bool))) /\
    module r (FST Mq,SND Mq) /\
    group_id(FST Mq) = n /\
    group_carrier(FST Mq) = {right_coset G n x | x | x IN group_carrier G} /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> SND Mq a (right_coset G n x) = right_coset G n (e a x)) /\
    module_epimorphism r ((G,e),Mq) (right_coset G n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Mq" THEN REWRITE_TAC[PAIR] THEN
    SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET;
             ASSUME `module r (G:B group,(e:A->B->B))`;
             ASSUME `submodule r (G:B group,(e:A->B->B)) n`] THEN
    REWRITE_TAC[quotient_module; FST; SND] THEN
    SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP;
             ASSUME `(n:B->bool) normal_subgroup_of G`] THEN
    ACCEPT_TAC(MATCH_MP QUOTIENT_MODULE_SMUL (CONJ
      (ASSUME `module r (G:B group,(e:A->B->B))`)
      (ASSUME `submodule r (G:B group,(e:A->B->B)) n`)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G ==> (right_coset G n x = n <=> x IN n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_torsion r
      (FST (Mq:(B->bool)group#(A->(B->bool)->(B->bool))),SND Mq) =
    {group_id(FST Mq)}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN
                     (ASSUME `integral_domain (r:A ring)`)] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `q:B->bool`)) THEN
      UNDISCH_TAC
       `SND (Mq:(B->bool)group#(A->(B->bool)->(B->bool))) a
          (right_coset G n (m:B)) = n` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(e:A->B->B) a m IN group_carrier G` ASSUME_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
          `module r (G:B group,(e:A->B->B))`)) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `?x:B. x IN group_carrier G /\ n = right_coset G n x`
      ASSUME_TAC THENL
       [EXISTS_TAC `group_id G:B` THEN REWRITE_TAC[GROUP_ID] THEN
        CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_ID] THEN
        ASM_SMT_TAC[subgroup_of];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `FST(Mq:(B->bool)group#(A->(B->bool)->(B->bool)))`;
        `SND(Mq:(B->bool)group#(A->(B->bool)->(B->bool)))`] MODULE_1_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(Mq:(B->bool)group#(A->(B->bool)->(B->bool)))`;
    `SND(Mq:(B->bool)group#(A->(B->bool)->(B->bool)))`]
   PID_TORSION_FREE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Mq" THEN
    MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIR; finite_free_module] THEN
    DISCH_THEN(X_CHOOSE_THEN `bq:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `Mq:(B->bool)group#(A->(B->bool)->(B->bool))`;
    `bq:(B->bool)->bool`; `(G:B group,(e:A->B->B))`;
    `Mq:(B->bool)group#(A->(B->bool)->(B->bool))`;
    `right_coset (G:B group) n`; `\x:B->bool. x`]
   MODULE_BASIS_HOMOMORPHISM_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; IMAGE_ID; FST; SIMPLE_IMAGE; ETA_AX;
                  SUBSET_REFL; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[group_homomorphism; FST; SUBSET; FORALL_IN_IMAGE;
                  FORALL_IN_GSPEC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\x. group_div G x ((s:(B->bool)->B) (right_coset G n x))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,(e:A->B->B))`;
      `Mq:(B->bool)group#(A->(B->bool)->(B->bool))`;
      `(G:B group,(e:A->B->B))`; `right_coset (G:B group) n`;
      `s:(B->bool)->B`] MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RIGHT_COSET_EQ];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `right_coset G n (x:B) = n` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion submodule of a finitely generated module over a PID has a     *)
(* free complement: lifting a basis of the quotient by the torsion           *)
(* submodule, which is free, gives a finite independent set b with           *)
(* M = torsion + span b, a direct sum (PID_MODULE_TORSION_COMPLEMENT). So    *)
(* the module is isomorphic to the product of its torsion submodule and the  *)
(* span of b, which is free on b (PID_MODULE_ISOMORPHIC_TORSION_FREE).       *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_TORSION_COMPLEMENT = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?b. FINITE b /\ module_independent r (G,e) b /\
                module_torsion r (G,e) INTER module_span r (G,e) b =
                {group_id G} /\
                group_setmul G (module_torsion r (G,e))
                               (module_span r (G,e) b) =
                group_carrier G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    SUBMODULE_MODULE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_torsion r (G,(e:A->B->B)) subgroup_of G /\
                module_torsion r (G,(e:A->B->B)) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (module_torsion r (G,(e:A->B->B)))`;
    `\a c. group_setmul G (module_torsion r (G,(e:A->B->B)))
                          (IMAGE ((e:A->B->B) a) c)`]
    PID_TORSION_FREE_FREE) THEN
  REWRITE_TAC[GSYM QUOTIENT_MODULE_PAIR] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE;
               MODULE_TORSION_QUOTIENT_MODULE_TORSION; QUOTIENT_GROUP_ID] THEN
  REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `quotient_group G (module_torsion r (G,(e:A->B->B)))`;
    `\a c. group_setmul G (module_torsion r (G,(e:A->B->B)))
                          (IMAGE ((e:A->B->B) a) c)`;
    `right_coset G (module_torsion r (G,(e:A->B->B)))`;
    `q:(B->bool)->bool`]
    MODULE_EPIMORPHISM_LIFT_BASIS) THEN
  REWRITE_TAC[GSYM QUOTIENT_MODULE_PAIR] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMAGE_INJ_EQ) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[INTER_COMM] THEN
    MATCH_MP_TAC MODULE_SPAN_INDEPENDENT_INTER_TORSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBMODULE_IMP_SUBSET; MODULE_SPAN_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset G (module_torsion r (G,(e:A->B->B))) x IN
    IMAGE (right_coset G (module_torsion r (G,e))) (module_span r (G,e) b)`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:B group`; `module_torsion r (G,(e:A->B->B))`; `x:B`]
    IN_RIGHT_COSET_SELF) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[right_coset] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
  MATCH_MP_TAC GROUP_SETMUL_MONO THEN
  ASM_REWRITE_TAC[SUBSET_REFL; SING_SUBSET]);;

let PID_MODULE_ISOMORPHIC_TORSION_FREE = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?b. FINITE b /\ b SUBSET group_carrier G /\
                isomorphic_module r
                 (prod_module
                   (subgroup_generated G (module_torsion r (G,e)),e)
                   (subgroup_generated G (module_span r (G,e) b),e),
                  (G,e)) /\
                isomorphic_module r
                 (free_module r b,
                  (subgroup_generated G (module_span r (G,e) b),e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_TORSION_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`;
                 `module_span r (G,(e:A->B->B)) b`]
    MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION; SUBMODULE_MODULE_SPAN;
               PID_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[isomorphic_module; prod_module; FREE_MODULE_ALT] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Primary decomposition. module_primary_component r M p is the submodule of *)
(* the elements that a power of p kills. A finitely generated torsion module *)
(* over a PID is the direct sum of its p-primary components, for finitely    *)
(* many pairwise non-associate primes p                                      *)
(* (PID_TORSION_MODULE_PRIMARY_DECOMPOSITION): some nonzero element kills    *)
(* the module, it is associate to a product of powers of such primes, and a  *)
(* module is the direct sum of the kernels of pairwise coprime elements      *)
(* whose product kills it (MODULE_COPRIME_FAMILY_EXISTS and                  *)
(* MODULE_COPRIME_FAMILY_UNIQUE of Algebra/modules.ml).                      *)
(* ------------------------------------------------------------------------- *)

let module_primary_component = new_definition
 `module_primary_component r (M:B group#(A->B->B)) p =
        {x | x IN group_carrier(FST M) /\
             ?n. SND M (ring_pow r p n) x = group_id(FST M)}`;;

let MODULE_PRIMARY_COMPONENT_PAIR = prove
 (`!r G (e:A->B->B) p.
        module_primary_component r (G,e) p =
        {x | x IN group_carrier G /\ ?n. e (ring_pow r p n) x = group_id G}`,
  REWRITE_TAC[module_primary_component]);;

let SUBMODULE_MODULE_PRIMARY_COMPONENT = prove
 (`!r G (e:A->B->B) p.
        module r (G,e) /\ p IN ring_carrier r
        ==> submodule r (G,e) (module_primary_component r (G,e) p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; module_primary_component; SUBSET;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    EXISTS_TAC `0` THEN MODULE_ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `n:num` THEN
    MODULE_ASM_SIMP_TAC[RING_POW; GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `m + n:num` THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_pow r p (m + n)) x = group_id G /\
      e (ring_pow r p (m + n)) y = group_id G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
        MODULE_ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_POW_ADD] THEN MODULE_ASM_SIMP_TAC[RING_POW]];
      MODULE_ASM_SIMP_TAC[RING_POW; GROUP_MUL_LID; GROUP_ID]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    MODULE_ASM_SIMP_TAC[] THEN EXISTS_TAC `n:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_pow r p n:A`; `a:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[]]);;

let PID_TORSION_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = group_carrier G
        ==> ?P. FINITE P /\ (!p. p IN P ==> ring_prime r p) /\
                (!p q. p IN P /\ q IN P /\ ~(p = q)
                       ==> ~ring_associates r p q) /\
                module_isomorphism r
                 (sum_module P
                   (\p. subgroup_generated G
                         (module_primary_component r (G,e) p),e),
                  (G,e))
                 (\y. group_sum G P y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`] UFD_PRIME_POWER_FACTORIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_UFD] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `n:A->num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p:A. p IN P ==> p IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((n:A->num) p)`]
      MODULE_COPRIME_FAMILY_EXISTS) THEN
    ASM_SIMP_TAC[RING_POW; PID_IMP_BEZOUT_RING] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_DIVIDES_ASSOCIATES) THEN
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r a c = ring_mul r c (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
      MESON_TAC[]];
    X_GEN_TAC `y:A->B` THEN
    REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->num` o
      REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
      ASSUME_TAC) THEN
    MATCH_MP_TAC MODULE_COPRIME_FAMILY_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `e:A->B->B`; `\p:A. ring_pow r p ((m:A->num) p)`] THEN
    ASM_SIMP_TAC[RING_POW; PID_IMP_BEZOUT_RING] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Towards the cyclic decomposition of p-primary modules: the order of an    *)
(* element, and the splitting step. Over a Bezout domain an element that a   *)
(* power of a prime p kills has annihilator (p^n) for some n                 *)
(* (MODULE_PRIMARY_ELEMENT_ORDER). If p^n kills a submodule s and x in s has *)
(* annihilator (p^n), a submodule N of s that is maximal with                *)
(* N INTER r x = {0} complements r x in s                                    *)
(* (PID_PRIMARY_CYCLIC_COMPLEMENT_CORE).                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_PRIMARY_ELEMENT_ORDER = prove
 (`!r G (e:A->B->B) p x.
        integral_domain r /\ bezout_ring r /\ module r (G,e) /\
        ring_prime r p /\
        x IN group_carrier G /\ (?n. e (ring_pow r p n) x = group_id G)
        ==> ?n. !a. a IN ring_carrier r
                    ==> (e a x = group_id G <=>
                         ring_divides r (ring_pow r p n) a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  EXISTS_TAC `n:num` THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
  EQ_TAC THENL
   [DISCH_TAC;
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r p n) c = ring_mul r (c:A) (ring_pow r p n)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      MODULE_ASM_SIMP_TAC[RING_POW]]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~ring_divides r (ring_pow r p 0) (a:A)` THEN
    ASM_REWRITE_TAC[ring_pow; RING_DIVIDES_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. ~ring_divides r (ring_pow r p (SUC j)) (a:A)` MP_TAC THENL
   [EXISTS_TAC `n - 1` THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "minj"))) THEN
  SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    REMOVE_THEN "minj" (MP_TAC o SPEC `n - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r p j) (a:A)` MP_TAC THENL
   [ASM_CASES_TAC `j = 0` THENL
     [ASM_REWRITE_TAC[ring_pow; RING_DIVIDES_1];
      REMOVE_THEN "minj" (MP_TAC o SPEC `j - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> j - 1 < j /\ SUC(j - 1) = j`]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~ring_divides r p (a':A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~ring_divides r (ring_pow r p (SUC j)) (a:A)` THEN
    ASM_REWRITE_TAC[ring_divides; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN EXISTS_TAC `c:A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (ring_pow r p n,a':A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_LPOW THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_COPRIME_KERNEL_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`; `ring_pow r p n:A`; `a':A`] THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_POW] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`ring_pow r p n:A`; `ring_pow r p j:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[RING_POW];
    FIRST_ASSUM(MP_TAC o SPECL [`a':A`; `ring_pow r p j:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_pow r p j:A`; `a':A`; `x:B`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[]]);;

(* The sum r x + N stands in the statement as a submodule W of s that        *)
(* contains x and N and whose elements are of the form a x + w with w in N;  *)
(* the theorem says that W is all of s.                                      *)
let PID_PRIMARY_CYCLIC_COMPLEMENT_CORE = prove
 (`!r G (e:A->B->B) p s x n N W.
        PID r /\ module r (G,e) /\ ring_prime r p /\ submodule r (G,e) s /\
        x IN s /\ ~(n = 0) /\
        (!a. a IN ring_carrier r
             ==> (e a x = group_id G <=> ring_divides r (ring_pow r p n) a)) /\
        (!y. y IN s ==> e (ring_pow r p n) y = group_id G) /\
        submodule r (G,e) N /\ N SUBSET s /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        (!N'. submodule r (G,e) N' /\ N' SUBSET s /\
              N' INTER module_span r (G,e) {x} = {group_id G}
              ==> ~(N PSUBSET N')) /\
        submodule r (G,e) W /\ W SUBSET s /\ x IN W /\ N SUBSET W /\
        (!z. z IN W
             ==> ?a w. a IN ring_carrier r /\ w IN N /\
                       z = group_mul G (e a x) w)
        ==> W = s`,
  let lemma = prove
   (`!r G (e:A->B->B) p n s w.
          module r (G,e) /\ p IN ring_carrier r /\
          submodule r (G,e) s /\ submodule r (G,e) w /\ ~(s SUBSET w) /\
          (!y. y IN s ==> e (ring_pow r p n) y = group_id G)
          ==> ?y. y IN s /\ ~(y IN w) /\ e p y IN w`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET] o check (is_neg o concl)) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
      SUBMODULE_CLOSED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `w:B->bool`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?j. (e:A->B->B) (ring_pow r p j) y0 IN w` MP_TAC THENL
     [EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "min"))) THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(e:A->B->B) (ring_pow r p 0) y0 IN w` THEN
      REWRITE_TAC[ring_pow] THEN
      SUBGOAL_THEN `(y0:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r p j = ring_mul r (p:A) (ring_pow r p (j - 1))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [MATCH_MP (ARITH_RULE `~(j = 0) ==> j = SUC(j - 1)`) th]) THEN
      REWRITE_TAC[ring_pow];
      ALL_TAC] THEN
    EXISTS_TAC `(e:A->B->B) (ring_pow r p (j - 1)) y0` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      REMOVE_THEN "min" (MP_TAC o SPEC `j - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> j - 1 < j`];
      UNDISCH_TAC `(e:A->B->B) (ring_pow r p j) y0 IN w` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y0:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[RING_POW]]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `W:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:B. u IN group_carrier G /\ v IN group_carrier G
            ==> group_mul G (group_mul G u v) (group_inv G u) = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G u v = group_mul G v (u:B)` SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sing") THEN
  SUBGOAL_THEN
   `!c. (e:A->B->B) c x IN N /\ c IN ring_carrier r ==> e c x = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`; `n:num`;
                 `s:B->bool`; `W:B->bool`] lemma) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(W:B->bool) SUBSET s /\ ~(W = s) ==> ~(s SUBSET W)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:A->B->B) p y` o
    check (fun th -> is_exists(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_pow r p n = ring_mul r (ring_pow r p (n - 1)) (p:A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
     (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((e:A->B->B) (ring_pow r p (n - 1)) (e a x))
                (e (ring_pow r p (n - 1)) z) = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(e:A->B->B) (ring_pow r p n) y` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (ring_pow r p (n - 1)) a) x = group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:B group`;
                     `(e:A->B->B) (ring_pow r p (n - 1)) (e a x)`;
                     `(e:A->B->B) (ring_pow r p (n - 1)) z`]
        GROUP_RINV_UNIQUE) THEN
      MODULE_ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[RING_MUL; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r p (a:A)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r (ring_pow r p (n - 1)) a:A` o
      check (free_in `ring_divides r (ring_pow r (p:A) n)` o concl)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r p (n - 1):A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl) o
      check (free_in `c:A` o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2)] THEN
  SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?y'. y' IN s /\ (e:A->B->B) p y' IN N /\ ~(y' IN W)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `group_mul G (y:B) (group_inv G ((e:A->B->B) b x))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MODULE_ASM_SIMP_TAC[GROUP_INV];
      DISCH_TAC THEN UNDISCH_TAC `~((y:B) IN W)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `y = group_mul G (group_mul G y (group_inv G ((e:A->B->B) b x)))
                        (e b x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
          check (free_in `group_mul (G:B group)` o concl) o
          check (free_in `W:B->bool` o concl)) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y':B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_span r (G,(e:A->B->B)) (y' INSERT N) INTER
      module_span r (G,e) {x} = {group_id G})`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `module_span r (G,(e:A->B->B)) (y' INSERT N)` o
     check (fun th -> is_neg(rand(snd(strip_forall(concl th)))))) THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q /\ s ==> ~r) ==> ~s`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `(y:B) IN s /\ N SUBSET s ==> c INTER (y INSERT N) SUBSET s`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `group_carrier G INTER ((y':B) INSERT N)` THEN
        REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
        MATCH_MP_TAC(SET_RULE
         `N SUBSET c ==> N SUBSET c INTER ((y:B) INSERT N)`) THEN
        ASM_REWRITE_TAC[SUBSET];
        EXISTS_TAC `y':B` THEN CONJ_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
          ASM_REWRITE_TAC[IN_INTER; IN_INSERT];
          ASM_SMT_TAC[SUBSET]]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `~(A INTER B = {i:B}) ==> i IN A /\ i IN B
    ==> ?t. t IN A /\ t IN B /\ ~(t = i)`)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                 `y':B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `t:B` && free_in `c:A` (concl th))) THEN
  ASM_CASES_TAC `ring_divides r p (d:A)` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d':A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~((e:A->B->B) c x = group_id G)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (free_in `N:B->bool` o concl) o
      check (fun th -> is_eq(rand(snd(strip_forall(concl th)))))) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (is_eq o concl) o
        check (free_in `w:B` o concl) o check (free_in `c:A` o concl)) THEN
      SUBGOAL_THEN `(e:A->B->B) (ring_mul r p d') y' IN N`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_mul r p d' = ring_mul r d' (p:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (p:A,d)` MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:A`; `d:A`] RING_IRREDUCIBLE_COPRIME_EQ) THEN
    ASM_SMT_TAC[PID_IRREDUCIBLE_EQ_PRIME];
    ASM_SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(e:A->B->B) d y' = group_mul G (e c x) (group_inv G w)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl) o
      check (free_in `c:A` o concl)) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    UNDISCH_THEN `(e:A->B->B) c x = group_mul G (e d y') w` (K ALL_TAC)] THEN
  UNDISCH_TAC `~((y':B) IN W)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `y' = (e:A->B->B) (ring_add r (ring_mul r u p) (ring_mul r v d)) y'`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_add r (ring_mul r u p) (ring_mul r v d) = ring_1 r:A`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ASSUME `(N:B->bool) SUBSET W`) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) c x IN W /\ e v w IN W` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic decomposition of a finitely generated p-primary module over a PID: *)
(* it is the internal direct sum of cyclic submodules r x_i, where x_i is    *)
(* not 0 and has annihilator (p^(n_i))                                       *)
(* (PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION). The proof is an induction on   *)
(* the number of generators inside the given module: a generator x of the    *)
(* largest order splits off by the step above, and the complement has one    *)
(* generator less.                                                           *)
(*                                                                           *)
(* In the lemmas an internal direct sum of submodules s_1, ..., s_m is       *)
(* written out in two clauses: every element is a sum group_sum G (1..m) y   *)
(* with y i in s_i, and such a sum is not group_id G if some y i is not. In  *)
(* the theorem it is the isomorphism y |-> group_sum G (1..m) y from the     *)
(* sum_module of the submodules.                                             *)
(* ------------------------------------------------------------------------- *)

(* If N is the internal direct sum of the cyclic submodules generated by     *)
(* xs 1, ..., xs m and N INTER r x = {0}, then the span of x INSERT N is the *)
(* internal direct sum of these and r x.                                     *)
let MODULE_CYCLIC_DECOMPOSITION_INSERT = prove
 (`!r G (e:A->B->B) N x m (xs:num->B).
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        (!i. 1 <= i /\ i <= m ==> xs i IN N) /\
        (!z. z IN N
             ==> ?y. (!i. 1 <= i /\ i <= m
                          ==> y i IN module_span r (G,e) {xs i}) /\
                     group_sum G (1..m) y = z) /\
        (!y. (!i. 1 <= i /\ i <= m ==> y i IN module_span r (G,e) {xs i}) /\
             (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
             ==> ~(group_sum G (1..m) y = group_id G))
        ==> (!z. z IN module_span r (G,e) (x INSERT N)
                 ==> ?y. (!i. 1 <= i /\ i <= SUC m
                              ==> y i IN module_span r (G,e)
                                          {if i = SUC m then x else xs i}) /\
                         group_sum G (1..SUC m) y = z) /\
            (!y. (!i. 1 <= i /\ i <= SUC m
                      ==> y i IN module_span r (G,e)
                                  {if i = SUC m then x else xs i}) /\
                 (?i. 1 <= i /\ i <= SUC m /\ ~(y i = group_id G))
                 ==> ~(group_sum G (1..SUC m) y = group_id G))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E")
    (LABEL_TAC "U"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sing") THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= m
        ==> module_span r (G,(e:A->B->B)) {xs i} SUBSET N`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (!i. 1 <= i /\ i <= m
             ==> y i IN module_span r (G,(e:A->B->B)) {(xs:num->B) i})
        ==> group_sum G (1..m) y IN N`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:B. t IN N`; `G:B group`; `1..m`; `y:num->B`]
      GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y (SUC m) IN group_carrier G
        ==> group_sum G (1..SUC m) y =
            group_mul G (y (SUC m)) (group_sum G (1..m) (y:num->B))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_RULE `1 <= SUC m`] THEN
    MP_TAC(ISPECL [`G:B group`; `SUC m`; `1..m`; `y:num->B`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                   `x:B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `w:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)))) THEN
    REMOVE_THEN "E" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:num->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. if i = SUC m then (e:A->B->B) a x else y0 i` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
       [REMOVE_THEN "sing" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
     [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    UNDISCH_THEN `group_sum G (1..m) (y0:num->B) = w` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comp") ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) IN module_span r (G,(e:A->B->B)) {x}`
  ASSUME_TAC THENL
   [USE_THEN "comp" (MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= m
        ==> (y:num->B) i IN module_span r (G,(e:A->B->B)) {xs i}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(i = SUC m) /\ i <= SUC m` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "comp" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) = group_id G` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `(y:num->B) (SUC m)`;
                   `group_sum G (1..m) (y:num->B)`] GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G ((y:num->B) (SUC m)) (group_sum G (1..m) y) = group_id G` THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_SUM] THEN DISCH_TAC THEN
  REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = SUC m` THENL [ASM_SMT_TAC[]; ASM_ARITH_TAC]);;

(* If N INTER r x = {0} and x with a finite set g spans r x + N, then at     *)
(* most CARD g elements span N.                                              *)
let MODULE_COMPLEMENT_GENERATORS = prove
 (`!r G (e:A->B->B) x g N.
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G /\
        FINITE g /\ g SUBSET group_carrier G /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        module_span r (G,e) (x INSERT N) = module_span r (G,e) (x INSERT g)
        ==> ?h. FINITE h /\ CARD h <= CARD g /\ h SUBSET N /\
                module_span r (G,e) h = N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "char") THEN
  SUBGOAL_THEN
   `!z. z IN g
        ==> ?a w. a IN ring_carrier r /\ w IN N /\
                  z = group_mul G ((e:A->B->B) a x) w`
  MP_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REMOVE_THEN "char" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `az:B->A` (X_CHOOSE_TAC `wz:B->B`) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REMOVE_THEN "char" (K ALL_TAC) THEN
  EXISTS_TAC `IMAGE (wz:B->B) g` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
  SUBGOAL_THEN `IMAGE (wz:B->B) g SUBSET N` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) (IMAGE (wz:B->B) g) SUBSET N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT g)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (free_in `x INSERT (g:B->bool)` o concl)) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(v:B) IN module_span r (G,(e:A->B->B)) (x INSERT IMAGE (wz:B->B) g)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `module_span r (G,(e:A->B->B))
                      (x INSERT IMAGE (wz:B->B) g)`]
      MODULE_SPAN_MINIMAL) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `wz:B->B` o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (fun th -> can (term_match []
       `!s x y. x IN module_span r (G,(e:A->B->B)) s /\
                y IN module_span r (G,e) s
                ==> group_mul G x y IN module_span r (G,e) s`)
       (concl th))) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
        check (fun th -> can (term_match []
         `!s a x. a IN ring_carrier r /\ x IN module_span r (G,e) s
                  ==> (e:A->B->B) a x IN module_span r (G,e) s`) (concl th)))
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `h':B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h':B) IN N /\ h' IN group_carrier G` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (w:B) (group_inv G h') = group_id G` MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING; IN_ELIM_THM] THEN
    EXISTS_TAC `ring_add r a b:A` THEN ASM_SIMP_TAC[RING_ADD] THEN
    MODULE_ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                        GROUP_MUL_RID; GROUP_MUL];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `w:B`; `group_inv G (h':B)`]
      GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN ASM_SMT_TAC[]]);;

(* The induction on the number k of generators: if powers of p kill the span *)
(* of a finite set g, the span is the internal direct sum of cyclic          *)
(* submodules generated by elements xs i with annihilators (p^(d i)),        *)
(* d i >= 1.                                                                 *)
let PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT = prove
 (`!r G (e:A->B->B) p.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_prime r p
        ==> !k g. FINITE g /\ CARD g <= k /\ g SUBSET group_carrier G /\
                  (!y. y IN module_span r (G,e) g
                       ==> ?n. e (ring_pow r p n) y = group_id G)
                  ==> ?m (xs:num->B) d.
                        (!i. 1 <= i /\ i <= m
                             ==> xs i IN module_span r (G,e) g /\ 1 <= d i /\
                                 !a. a IN ring_carrier r
                                     ==> (e a (xs i) = group_id G <=>
                                          ring_divides r
                                           (ring_pow r p (d i)) a)) /\
                        (!z. z IN module_span r (G,e) g
                             ==> ?y. (!i. 1 <= i /\ i <= m
                                          ==> y i IN
                                              module_span r (G,e) {xs i}) /\
                                     group_sum G (1..m) y = z) /\
                        (!y. (!i. 1 <= i /\ i <= m
                                  ==> y i IN module_span r (G,e) {xs i}) /\
                             (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
                             ==> ~(group_sum G (1..m) y = group_id G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. (!z:B. z IN g ==> z = group_id G)
        ==> ?m (xs:num->B) d.
              (!i. 1 <= i /\ i <= m
                   ==> xs i IN module_span r (G,(e:A->B->B)) g /\ 1 <= d i /\
                       !a. a IN ring_carrier r
                           ==> (e a (xs i) = group_id G <=>
                                ring_divides r (ring_pow r p (d i)) a)) /\
              (!z. z IN module_span r (G,e) g
                   ==> ?y. (!i. 1 <= i /\ i <= m
                                ==> y i IN module_span r (G,e) {xs i}) /\
                           group_sum G (1..m) y = z) /\
              (!y. (!i. 1 <= i /\ i <= m
                        ==> y i IN module_span r (G,e) {xs i}) /\
                   (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
                   ==> ~(group_sum G (1..m) y = group_id G))`
  (LABEL_TAC "triv") THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\i. group_id G):num->B`; `(\i. 0):num->num`]
    THEN REWRITE_TAC[CONJ_ASSOC; ARITH_RULE `(1 <= i /\ i <= 0) <=> F`] THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; GROUP_SUM_CLAUSES_EXISTS] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `{group_id G:B}`] MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `g:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "triv" MATCH_MP_TAC THEN
    SUBGOAL_THEN `g:B->bool = {}` SUBST1_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0; LE];
      REWRITE_TAC[NOT_IN_EMPTY]];
    ALL_TAC] THEN
  X_GEN_TAC `g:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `!z:B. z IN g ==> z = group_id G` THENL
   [REMOVE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "triv" (K ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (is_neg o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "IH" o check (is_forall o concl) o
    check (free_in `k:num` o concl)) THEN
  SUBGOAL_THEN
   `!y. ?n. y IN module_span r (G,(e:A->B->B)) g
            ==> !a. a IN ring_carrier r
                    ==> (e a y = group_id G <=>
                         ring_divides r (ring_pow r p n) a)`
  MP_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC MODULE_PRIMARY_ELEMENT_ORDER THEN
    ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; PID_IMP_BEZOUT_RING] THEN
    ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `ord:B->num`)] THEN
  SUBGOAL_THEN `!z:B. z IN g ==> z IN module_span r (G,(e:A->B->B)) g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN g /\ !z. z IN g ==> (ord:B->num) z <= ord x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE
     (ISPEC `\n. ?z:B. z IN g /\ (ord:B->num) z = n` num_MAX))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `IMAGE (ord:B->num) g` num_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN MESON_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN module_span r (G,(e:A->B->B)) g /\
                x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ord:B->num) x = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(z0:B = group_id G)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z0:B` o check (is_forall o concl) o
      check (free_in `ord:B->num` o concl) o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
    SUBGOAL_THEN `(ord:B->num) z0 = 0` SUBST1_TAC THENL
     [ASM_SMT_TAC[LE]; ALL_TAC] THEN
    REWRITE_TAC[ring_pow; RING_DIVIDES_1; RING_1] THEN
    SUBGOAL_THEN `(z0:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,(e:A->B->B)) g
        ==> e (ring_pow r p ((ord:B->num) x)) y = group_id G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `{y | y IN group_carrier G /\
                         (e:A->B->B) (ring_pow r p ((ord:B->num) x)) y IN
                         {group_id G}}`] MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN ASM_SIMP_TAC[RING_POW] THEN
        MATCH_MP_TAC SUBMODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
        ALL_TAC];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_pow r (p:A) ((ord:B->num) x)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_POW] THEN
    EXISTS_TAC `ring_pow r (p:A) ((ord:B->num) x - (ord:B->num) z)` THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `(ord:B->num) x` o concl)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> ((e:A->B->B) a x = group_id G <=>
             ring_divides r (ring_pow r p ((ord:B->num) x)) a)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{N | submodule r (G,(e:A->B->B)) N /\ N SUBSET module_span r (G,e) g /\
         N INTER module_span r (G,e) {x} = {group_id G}}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    EXISTS_TAC `{group_id G:B}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `N:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) (x INSERT N) = module_span r (G,e) g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`;
                   `module_span r (G,(e:A->B->B)) g`; `x:B`;
                   `(ord:B->num) x`; `N:B->bool`;
                   `module_span r (G,(e:A->B->B)) (x INSERT N)`]
      PID_PRIMARY_CYCLIC_COMPLEMENT_CORE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `group_carrier G INTER ((x:B) INSERT N)` THEN
      REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                     `x:B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`;
                 `(g:B->bool) DELETE x`; `N:B->bool`]
    MODULE_COMPLEMENT_GENERATORS) THEN
  ASM_SIMP_TAC[FINITE_DELETE; INSERT_DELETE] THEN ANTS_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `h:B->bool`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`x:B`; `g:B->bool`] CARD_DELETE) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS];
      ASM SET_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `xs:num->B`
    (X_CHOOSE_THEN `d:num->num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`; `x:B`;
                 `m:num`; `xs:num->B`] MODULE_CYCLIC_DECOMPOSITION_INSERT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`SUC m`; `\i. if i = SUC m then x else (xs:num->B) i`;
    `\i. if i = SUC m then (ord:B->num) x else (d:num->num) i`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = SUC m` THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
    check (free_in `d:num->num` o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THEN
  ASM_SMT_TAC[SUBSET]);;

let PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION = prove
 (`!r G (e:A->B->B) p.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_prime r p /\
        (!x. x IN group_carrier G ==> ?n. e (ring_pow r p n) x = group_id G)
        ==> ?m (x:num->B) n.
              (!i. 1 <= i /\ i <= m
                   ==> x i IN group_carrier G /\ ~(x i = group_id G) /\
                       1 <= n i /\
                       {a | a IN ring_carrier r /\ e a (x i) = group_id G} =
                       ideal_generated r {ring_pow r p (n i)}) /\
              module_isomorphism r
               (sum_module (1..m)
                  (\i. subgroup_generated G (module_span r (G,e) {x i}),e),
                (G,e))
               (\y. group_sum G (1..m) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`]
    PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`CARD(g:B->bool)`; `g:B->bool`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->B`
    (X_CHOOSE_THEN `n:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")))))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `x:num->B`; `n:num->num`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
      check (free_in `n:num->num` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:num->B) i IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A` o check (is_forall o concl) o
        check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
      ASM_REWRITE_TAC[RING_1] THEN MODULE_ASM_SIMP_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_DIVIDES_ONE; RING_UNIT_POW_EQ] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_divides]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SUBMODULE_MODULE_SPAN; IN_NUMSEG] THEN
  X_GEN_TAC `y:num->B` THEN STRIP_TAC THEN
  REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torsion submodule of a finitely generated module over a PID is the    *)
(* internal direct sum of its primary components at finitely many pairwise   *)
(* non-associate primes (PID_TORSION_PRIMARY_INTERNAL), and so of finitely   *)
(* many cyclic submodules r x_j with annihilators (p_j^(k_j)), k_j >= 1,     *)
(* when the cyclic summands of all the components are put into one family    *)
(* indexed by 1..m (PID_TORSION_CYCLIC_INTERNAL).                            *)
(* ------------------------------------------------------------------------- *)

let PID_TORSION_PRIMARY_INTERNAL = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?P. FINITE P /\ (!p. p IN P ==> ring_prime r p) /\
                (!p q. p IN P /\ q IN P /\ ~(p = q)
                       ==> ~ring_associates r p q) /\
                (!t. t IN module_torsion r (G,e)
                     ==> ?y. (!p. p IN P
                                  ==> y p IN
                                      module_primary_component r (G,e) p) /\
                             group_sum G P y = t) /\
                (!y. (!p. p IN P
                          ==> y p IN module_primary_component r (G,e) p) /\
                     (?p. p IN P /\ ~(y p = group_id G))
                     ==> ~(group_sum G P y = group_id G))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`] UFD_PRIME_POWER_FACTORIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_UFD] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `n:A->num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p:A. p IN P ==> p IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((n:A->num) p)`]
      MODULE_COPRIME_FAMILY_EXISTS) THEN
    ASM_SIMP_TAC[RING_POW; PID_IMP_BEZOUT_RING] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_DIVIDES_ASSOCIATES) THEN
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r a c = ring_mul r c (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
      MESON_TAC[]];
    X_GEN_TAC `y:A->B` THEN
    REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->num` o
      REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
      (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((m:A->num) p)`; `y:A->B`]
      MODULE_COPRIME_FAMILY_UNIQUE) THEN
    ASM_SIMP_TAC[RING_POW; PID_IMP_BEZOUT_RING] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `q:A` THEN
      ASM_REWRITE_TAC[]]]);;

let PID_TORSION_CYCLIC_INTERNAL = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?m (x:num->B) (p:num->A) k.
              (!j. 1 <= j /\ j <= m
                   ==> x j IN module_torsion r (G,e) /\ ring_prime r (p j) /\
                       1 <= k j /\
                       !a. a IN ring_carrier r
                           ==> (e a (x j) = group_id G <=>
                                ring_divides r (ring_pow r (p j) (k j)) a)) /\
              (!t. t IN module_torsion r (G,e)
                   ==> ?y. (!j. 1 <= j /\ j <= m
                                ==> y j IN module_span r (G,e) {x j}) /\
                           group_sum G (1..m) y = t) /\
              (!y. (!j. 1 <= j /\ j <= m
                        ==> y j IN module_span r (G,e) {x j}) /\
                   (?j. 1 <= j /\ j <= m /\ ~(y j = group_id G))
                   ==> ~(group_sum G (1..m) y = group_id G))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_TORSION_PRIMARY_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "EP") (LABEL_TAC "UP")))))) THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> submodule r (G,(e:A->B->B)) (module_primary_component r (G,e) q) /\
            module_primary_component r (G,e) q SUBSET module_torsion r (G,e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_prime r (q:A)` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[ring_prime] THEN STRIP_TAC] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT] THEN
    REWRITE_TAC[SUBSET; module_primary_component; IN_ELIM_THM;
                MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN
                 (ASSUME `integral_domain (r:A ring)`)] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow r (q:A) n` THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ?mm (xx:num->B) dd.
        q IN P
        ==> (!i. 1 <= i /\ i <= mm
                 ==> xx i IN module_primary_component r (G,e) q /\
                     1 <= dd i /\
                     !a. a IN ring_carrier r
                         ==> ((e:A->B->B) a (xx i) = group_id G <=>
                              ring_divides r (ring_pow r q (dd i)) a)) /\
            (!z. z IN module_primary_component r (G,e) q
                 ==> ?y. (!i. 1 <= i /\ i <= mm
                              ==> y i IN module_span r (G,e) {xx i}) /\
                         group_sum G (1..mm) y = z) /\
            (!y. (!i. 1 <= i /\ i <= mm
                      ==> y i IN module_span r (G,e) {xx i}) /\
                 (?i. 1 <= i /\ i <= mm /\ ~(y i = group_id G))
                 ==> ~(group_sum G (1..mm) y = group_id G))`
  MP_TAC THENL
   [X_GEN_TAC `q:A` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A` o check (is_forall o concl) o
      check (free_in `module_torsion r (G,(e:A->B->B))` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `module_primary_component r (G,(e:A->B->B)) q` o
      GEN_REWRITE_RULE I [noetherian_module]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `q:A`]
      PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`CARD(g:B->bool)`; `g:B->bool`]) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS];
        REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN MESON_TAC[]];
      SIMP_TAC[]];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:A->num` (X_CHOOSE_THEN `xx:A->num->B`
    (X_CHOOSE_TAC `dd:A->num->num`))) THEN
  ABBREV_TAC `S = {(q:A,i:num) | q IN P /\ i IN 1..mm q}` THEN
  SUBGOAL_THEN `FINITE(S:A#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q i. (q:A,i:num) IN S <=> q IN P /\ 1 <= i /\ i <= mm q`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPEC `S:A#num->bool` FINITE_INDEX_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ix:num->A#num` (CONJUNCTS_THEN2 MP_TAC
    MP_TAC)) THEN
  ABBREV_TAC `m = CARD(S:A#num->bool)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP (SET_RULE
     `S = IMAGE (f:num->A#num) k ==> !j. j IN k ==> f j IN S`) th) THEN
    ASSUME_TAC(MATCH_MP (SET_RULE
     `S = IMAGE (f:num->A#num) k ==> !s. s IN S ==> ?j. j IN k /\ f j = s`)
     th)) THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j IN 1..m
        ==> FST((ix:num->A#num) j) IN P /\ 1 <= SND(ix j) /\
            SND(ix j) <= mm(FST(ix j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `j:num`
     (ASSUME `!j. j IN 1..m ==> (ix:num->A#num) j IN S`))
     (ASSUME `j IN 1..m`)) THEN
    SUBST1_TAC(ISPEC `(ix:num->A#num) j` (GSYM PAIR)) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `S = IMAGE (ix:num->A#num) (1..m)` (LABEL_TAC "Sim") THENL
   [MAP_EVERY UNDISCH_TAC
     [`!j. j IN 1..m ==> (ix:num->A#num) j IN S`;
      `!s. s IN S ==> ?j. j IN 1..m /\ (ix:num->A#num) j = s`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A#num->B. group_sum G S h =
                 group_sum G (1..m) (\j. h((ix:num->A#num) j))`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "Sim" SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    REMOVE_THEN "Sim" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!z:A->num->B.
        (!q i. q IN P /\ 1 <= i /\ i <= mm q ==> z q i IN group_carrier G)
        ==> group_sum G P (\q. group_sum G (1..mm q) (z q)) =
            group_sum G (1..m)
              (\j. z (FST((ix:num->A#num) j)) (SND(ix j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `P:A->bool`; `\q:A. 1..mm q`;
                   `z:A->num->B`] ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG] THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\(i,j). (z:A->num->B) i j) = (\q. z (FST q) (SND q))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\j. (xx:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j))`;
    `\j. FST((ix:num->A#num) j)`;
    `\j. (dd:A->num->num) (FST((ix:num->A#num) j)) (SND(ix j))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
      check (free_in `mm:A->num` o concl) o
      check (free_in `ix:num->A#num` o concl)) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j) IN P`) o
      SPEC `FST((ix:num->A#num) j)` o
      check (free_in `dd:A->num->num` o concl)) THEN
    DISCH_THEN(MP_TAC o C MP (CONJ (ASSUME `1 <= SND((ix:num->A#num) j)`)
      (ASSUME `SND((ix:num->A#num) j) <= mm(FST(ix j))`)) o
      SPEC `SND((ix:num->A#num) j)` o CONJUNCT1) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    REMOVE_THEN "EP" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!q. ?zq. q IN P
               ==> (!i. 1 <= i /\ i <= mm q
                        ==> zq i IN
                            module_span r (G,(e:A->B->B))
                              {(xx:A->num->B) q i}) /\
                   group_sum G (1..mm q) zq = (y:A->B) q`
    MP_TAC THENL
     [X_GEN_TAC `q:A` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
        check (free_in `dd:A->num->num` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `(y:A->B) q` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `z:A->num->B`)] THEN
    EXISTS_TAC `\j. (z:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
        check (free_in `mm:A->num` o concl) o
        check (free_in `ix:num->A#num` o concl) o
        check (fun th ->
          not (free_in `group_carrier (G:B group)` (concl th)))) THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j) IN P`) o
        SPEC `FST((ix:num->A#num) j)` o
        check (free_in `z:A->num->B` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `SND((ix:num->A#num) j)` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q))`
    THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
        check (free_in `z:A->num->B` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[MODULE_SPAN_SUBSET; SUBSET; ASSUME `module r (G,(e:A->B->B))`];
      UNDISCH_THEN `group_sum G P (y:A->B) = t` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?z:A->num->B. !q i. z q i =
                        (w:num->B)
                          (@j. j IN 1..m /\ (ix:num->A#num) j = (q,i))`
  (X_CHOOSE_THEN `z:A->num->B` (LABEL_TAC "zdef")) THENL
   [EXISTS_TAC `\q i. (w:num->B) (@j. j IN 1..m /\ (ix:num->A#num) j = (q,i))`
    THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 1..m ==> (z:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j)) = w j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PAIR] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q i. q IN P /\ 1 <= i /\ i <= mm q
          ==> (z:A->num->B) q i IN
              module_span r (G,(e:A->B->B)) {(xx:A->num->B) q i}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(q:A,i:num) IN S` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(MP (SPEC `(q:A,i:num)`
     (ASSUME `!s. s IN S ==> ?j. j IN 1..m /\ (ix:num->A#num) j = s`))
     (ASSUME `(q:A,i:num) IN S`)) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `j1 = @j. j IN 1..m /\ (ix:num->A#num) j = (q,i)` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j1:num` o check (is_forall o concl) o
      check (free_in `w:num->B` o concl) o
      check (free_in `module_span r (G,(e:A->B->B))` o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_REWRITE_TAC[FST; SND];
    REMOVE_THEN "zdef" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!q i. q IN P /\ 1 <= i /\ i <= mm q
          ==> (z:A->num->B) q i IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q)) =
    group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `!q i. q IN (P:A->bool) /\ 1 <= i /\ i <= (mm:A->num) q
                     ==> (z:A->num->B) q i IN group_carrier G`)]) o
      check (free_in `FST:A#num->A` o concl) o check (is_forall o concl) o
      check (free_in `group_carrier (G:B group)` o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (free_in `w:num->B` o concl) o
      check (fun th -> not (is_forall(concl th)))) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> group_sum G (1..mm q) ((z:A->num->B) q) = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!P u c s i.
        (!q. q IN P ==> u q IN c q) /\
        ((!q. q IN P ==> u q IN c q) /\
         (?q. q IN P /\ ~(u q = i)) ==> ~(s = i)) /\ s = i
        ==> !q:A. q IN P ==> (u:A->B) q = i`) THEN
    EXISTS_TAC `module_primary_component r (G,(e:A->B->B))` THEN
    EXISTS_TAC `group_sum G P
                  (\q. group_sum G (1..mm q) ((z:A->num->B) q))` THEN
    REWRITE_TAC[ASSUME
     `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q)) =
      group_id G`] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REMOVE_THEN "UP" (MP_TAC o SPEC
        `\q. group_sum G (1..mm q) ((z:A->num->B) q)`) THEN
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
      check (free_in `module_torsion r (G,(e:A->B->B))` o concl) o
      check (is_forall o concl)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:B. t IN module_primary_component r (G,(e:A->B->B)) q`;
                   `G:B group`; `1..(mm:A->num) q`; `(z:A->num->B) q`]
      GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `module_primary_component r (G,(e:A->B->B)) q`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s. (x:B) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {(xx:A->num->B) q i}` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
      check (free_in `dd:A->num->num` o concl)) THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o check (is_forall o concl) o
    check (free_in `mm:A->num` o concl) o
    check (free_in `ix:num->A#num` o concl) o
    check (fun th -> not (free_in `group_carrier (G:B group)` (concl th))) o
    check (fun th -> not (free_in `z:A->num->B` (concl th)))) THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j0) IN P`) o
    SPEC `FST((ix:num->A#num) j0)` o
    check (free_in `dd:A->num->num` o concl)) THEN
  DISCH_THEN(MP_TAC o SPEC `(z:A->num->B) (FST((ix:num->A#num) j0))` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `SND((ix:num->A#num) j0)` THEN
  ASM_SIMP_TAC[IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The structure theorem for finitely generated modules over a PID, in       *)
(* elementary-divisor form: M is finitely generated exactly if it is         *)
(* isomorphic to r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) with the p_j prime    *)
(* and the k_j >= 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_STRUCTURE_THEOREM = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e)
        ==> (finitely_generated_module r (G,e) <=>
             ?n m p k.
               (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
               isomorphic_module r
                ((G,e),
                 prod_module (free_module r (1..n))
                  (sum_module (1..m)
                    (\j. quotient_module (ring_module r)
                          (ideal_generated r {ring_pow r (p j) (k j)})))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `m:num`; `p:num->A`; `k:num->num`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[ISOMORPHIC_MODULE_FINITE_GENERATION]
     `module r (M:B group#(A->B->B)) /\
      finitely_generated_module r (N:C group#(A->C->C))
      ==> isomorphic_module r (M,N) ==> finitely_generated_module r M`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_FREE_MODULE;
                 MODULE_SUM_MODULE; NOETHERIAN_PROD_MODULE;
                 MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                   PID_IMP_NOETHERIAN_RING; MODULE_FREE_MODULE;
                   FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG];
      MATCH_MP_TAC NOETHERIAN_SUM_MODULE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
                   RING_IDEAL_IDEAL_GENERATED; NOETHERIAN_QUOTIENT_MODULE;
                   MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                   NOETHERIAN_RING_MODULE; PID_IMP_NOETHERIAN_RING]]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_ISOMORPHIC_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) (module_torsion r (G,e))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`]
    NOETHERIAN_MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module r
     (subgroup_generated G (module_torsion r (G,e)),(e:A->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_torsion r
     (subgroup_generated G (module_torsion r (G,e)),(e:A->B->B)) =
    group_carrier(subgroup_generated G (module_torsion r (G,e)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:B` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [module_torsion] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
    REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `H = subgroup_generated G (module_torsion r (G,(e:A->B->B)))` THEN
  MP_TAC(ISPECL [`r:A ring`; `H:B group`; `e:A->B->B`]
    PID_TORSION_CYCLIC_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->B`
   (X_CHOOSE_THEN `p:num->A` (X_CHOOSE_THEN `k:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(b:B->bool)`; `m:num`; `p:num->A`; `k:num->num`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..m)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})))
     (free_module r (1..CARD(b:B->bool)))` THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_PROD_MODULE_SYM] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (H:B group,(e:A->B->B))
                (subgroup_generated G (module_span r (G,e) b),e)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN CONJ_TAC THENL
   [ALL_TAC;
    ISOMORPHIC_MODULE_TRANS_TAC `free_module (r:A ring) (b:B->bool)` THEN
    ASM_SIMP_TAC[ISOMORPHIC_FREE_MODULE_NUMSEG]] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `sum_module (1..m)
     (\j. subgroup_generated H (module_span r (H,e) {(x:num->B) j}),
          (e:A->B->B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
    SUBGOAL_THEN
     `ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)} =
      module_element_annihilator r (H,e) ((x:num->B) j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[module_element_annihilator; FST; SND; RING_POW;
                   IDEAL_GENERATED_SING] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_divides];
      MATCH_MP_TAC ISOMORPHIC_MODULE_CYCLIC THEN ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC I [isomorphic_module] THEN
    EXISTS_TAC `\y. group_sum (H:B group) (1..m) y` THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; SUBMODULE_MODULE_SPAN; IN_NUMSEG] THEN
    X_GEN_TAC `y:num->B` THEN STRIP_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rank of the free part. If a module over a PID is isomorphic to        *)
(* r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) and to a product of this form with  *)
(* r^n', then n = n': the sums of the cyclic modules are torsion modules,    *)
(* and a module determines the rank of its free part                         *)
(* (MODULE_FREE_RANK_UNIQUE in Algebra/vectorspaces.ml).                     *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_RANK_UNIQUE = prove
 (`!r G (e:A->B->B) n m (p:num->A) k n' m' (p':num->A) k'.
        PID r /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j)) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j)) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> n = n'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!(q:num->A) h s.
        (!j. 1 <= j /\ j <= s ==> ring_prime r (q j))
        ==> module r (sum_module (1..s)
                       (\j. quotient_module (ring_module r)
                             (ideal_generated r {ring_pow r (q j) (h j)}))) /\
            module_torsion r
             (sum_module (1..s)
               (\j. quotient_module (ring_module r)
                     (ideal_generated r {ring_pow r (q j) (h j)}))) =
            group_carrier
             (FST(sum_module (1..s)
               (\j. quotient_module (ring_module r)
                     (ideal_generated r {ring_pow r (q j) (h j)}))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= s
          ==> module r (quotient_module (ring_module r)
                         (ideal_generated r {ring_pow r (q j) (h j)})) /\
              module_torsion r
               (quotient_module (ring_module r)
                 (ideal_generated r {ring_pow r (q j) (h j)})) =
              group_carrier
               (FST(quotient_module (ring_module r)
                 (ideal_generated r {ring_pow r ((q:num->A) j) (h j)})))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_prime r ((q:num->A) j)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ring_module] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
        REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
        REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
        MATCH_MP_TAC MODULE_TORSION_QUOTIENT_RING THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; RING_POW;
                     INTEGRAL_DOMAIN_POW_EQ_0] THEN
        ASM_SMT_TAC[ring_prime]];
      CONJ_TAC THENL
       [REWRITE_TAC[MODULE_SUM_MODULE];
        MATCH_MP_TAC MODULE_TORSION_SUM_MODULE] THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`; `1..n'`;
    `sum_module (1..m)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `sum_module (1..m')
      (\j. quotient_module (ring_module r)
            (ideal_generated r
              {ring_pow r ((p':num->A) j) ((k':num->num) j)}))`]
   MODULE_FREE_RANK_UNIQUE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1;
               INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* From elementary divisors to invariant factors: a finite direct sum of     *)
(* cyclic modules r/(p_j^k_j), with the p_j prime and the k_j >= 1, is       *)
(* isomorphic to r/(d_1) x ... x r/(d_s) with nonzero non-units              *)
(* d_1 | d_2 | ... | d_s, and every common multiple of the p_j^k_j is a      *)
(* multiple of every d_i. By induction: the product of the p_j^k_j with the  *)
(* highest exponent, one for each class of associate primes, is the last     *)
(* d_i, by the Chinese remainder theorem for cyclic modules                  *)
(* (ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT of Algebra/modules.ml).          *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_FACTORS_OF_PRIME_POWERS = prove
 (`!r (p:num->A) (k:num->num) S.
        PID r /\ FINITE S /\
        (!j. j IN S ==> ring_prime r (p j) /\ 1 <= k j)
        ==> ?s d.
              (!i. 1 <= i /\ i <= s
                   ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                       ~ring_unit r (d i)) /\
              (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
              (!c i. c IN ring_carrier r /\
                     (!j. j IN S
                          ==> ring_divides r (ring_pow r (p j) (k j)) c) /\
                     1 <= i /\ i <= s
                     ==> ring_divides r (d i) c) /\
              isomorphic_module r
               (sum_module S
                 (\j. quotient_module (ring_module r)
                       (ideal_generated r {ring_pow r (p j) (k j)})),
                sum_module (1..s)
                 (\i. quotient_module (ring_module r)
                       (ideal_generated r {d i})))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b /\ c ==> d`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC(MESON[]
   `!P. (!n S. CARD(S:num->bool) = n ==> P S) ==> (!S. P S)`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN X_GEN_TAC `S:num->bool` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN STRIP_TAC THEN
  ASM_CASES_TAC `S:num->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\i. ring_1 r):num->A`] THEN
    REWRITE_TAC[ARITH_RULE `~(1 <= i /\ i <= 0) /\ ~(1 <= i /\ i < 0)`] THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    REWRITE_TAC[NOT_IN_EMPTY; FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN S
        ==> (p:num->A) j IN ring_carrier r /\ ~(p j = ring_0 r) /\
            ~ring_unit r (p j) /\
            ring_pow r (p j) ((k:num->num) j) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRIME_IN_CARRIER; ring_prime; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:num->bool`; `p:num->A`; `k:num->num`]
    FINITE_ASSOCIATE_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "Jcover")))) THEN
  DISCH_THEN(fun juniq ->
  SUBGOAL_THEN `FINITE(J:num->bool) /\ ~(J = {}) /\ (!j. j IN J ==> j IN S)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `CARD(S DIFF J:num->bool)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `S DIFF J:num->bool`) THEN
  ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "d2")
     (CONJUNCTS_THEN2 (LABEL_TAC "d3") (LABEL_TAC "d4")))))) THEN
  SUBGOAL_THEN
   `pairwise (\i j. ring_coprime r
                     (ring_pow r ((p:num->A) i) ((k:num->num) i),
                      ring_pow r (p j) (k j))) J`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN ASM_SMT_TAC[juniq];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> ring_divides r (ring_pow r ((p:num->A) j) ((k:num->num) j))
                (ring_product r J (\j. ring_pow r (p j) (k j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                   `{j:num}`; `J:num->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
    ASM_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product r J (\j. ring_pow r ((p:num->A) j) ((k:num->num) j)) IN
    ring_carrier r /\
    ~(ring_product r J (\j. ring_pow r (p j) (k j)) = ring_0 r) /\
    ~ring_unit r (ring_product r J (\j. ring_pow r (p j) (k j))) /\
    (!c. c IN ring_carrier r /\
         (!j. j IN S ==> ring_divides r (ring_pow r (p j) (k j)) c)
         ==> ring_divides r (ring_product r J (\j. ring_pow r (p j) (k j)))
                            c) /\
    (!j. j IN S
         ==> ring_divides r (ring_pow r (p j) (k j))
                            (ring_product r J (\j. ring_pow r (p j) (k j))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
        check (is_neg o concl)) THEN
      DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit r (ring_pow r ((p:num->A) j) ((k:num->num) j))`
      MP_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_DIVISOR; RING_DIVIDES_UNIT];
        ASM_SIMP_TAC[RING_UNIT_POW_EQ] THEN
        ASM_SMT_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`]];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                     `J:num->bool`; `c:A`] RING_COPRIME_PRODUCT_DIVIDES) THEN
      ASM_SIMP_TAC[PID_IMP_UFD];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "Jcover"
       (MP_TAC o C MP (ASSUME `(j:num) IN S`) o SPEC `j:num`) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r ((p:num->A) i) ((k:num->num) i)` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r ((p:num->A) i) ((k:num->num) j)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_ASSOCIATES_POW; RING_DIVIDES_ASSOCIATES];
        FIRST_X_ASSUM(MP_TAC o MATCH_MP
         (ARITH_RULE `a:num <= b ==> b = a + (b - a)`)) THEN
        DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_POW_ADD; ring_divides; RING_POW; RING_MUL] THEN
        ASM_SMT_TAC[RING_POW]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                 `J:num->bool`] ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT) THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN DISCH_TAC THEN
  ABBREV_TAC
   `D = ring_product r J (\j. ring_pow r ((p:num->A) j) ((k:num->num) j))` THEN
  EXISTS_TAC `s + 1` THEN
  EXISTS_TAC `\i. if i = s + 1 then D else (d:num->A) i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "d1" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i < s + 1 ==> ~(i = s + 1)`; EQ_ADD_RCANCEL] THEN
    COND_CASES_TAC THENL
     [USE_THEN "d3" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
      USE_THEN "d2" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`c:A`; `i:num`] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "d3" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `S = (S DIFF J) UNION (J:num->bool)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1..s+1 = (1..s) UNION {s + 1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG; IN_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (S DIFF J)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})))
     (sum_module J
       (\j. quotient_module (ring_module r)
             (ideal_generated r
               {ring_pow r ((p:num->A) j) ((k:num->num) j)})))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN SET_TAC[];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..s)
       (\i. quotient_module (ring_module r)
             (ideal_generated r {if i = s + 1 then D else (d:num->A) i})))
     (sum_module {s + 1}
       (\i. quotient_module (ring_module r)
             (ideal_generated r
               {if i = s + 1 then D else (d:num->A) i})))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG; IN_SING;
                NOT_IN_EMPTY] THEN
    ARITH_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN CONJ_TAC THENL
   [ISOMORPHIC_MODULE_TRANS_TAC
     `sum_module (1..s)
       (\i. quotient_module (ring_module r)
             (ideal_generated r {(d:num->A) i}))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG;
             ARITH_RULE `i <= s ==> ~(i = s + 1)`] THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL];
    ISOMORPHIC_MODULE_TRANS_TAC
     `quotient_module (ring_module r) (ideal_generated r {D:A})` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      ASM_SIMP_TAC[MODULE_SUM_MODULE];
      ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      MP_TAC(ISPECL [`r:A ring`; `s + 1`;
        `\i. quotient_module (ring_module r)
              (ideal_generated r {if i = s + 1 then D else (d:num->A) i})`]
        ISOMORPHIC_SUM_MODULE_SING) THEN
      REWRITE_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* The structure theorem in invariant-factor form: M is finitely generated   *)
(* exactly if it is isomorphic to r^n x r/(d_1) x ... x r/(d_s) with         *)
(* d_1 | d_2 | ... | d_s nonzero non-units.                                  *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_STRUCTURE_THEOREM_INVARIANT = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e)
        ==> (finitely_generated_module r (G,e) <=>
             ?n s d.
               (!i. 1 <= i /\ i <= s
                    ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                        ~ring_unit r (d i)) /\
               (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
               isomorphic_module r
                ((G,e),
                 prod_module (free_module r (1..n))
                  (sum_module (1..s)
                    (\i. quotient_module (ring_module r)
                          (ideal_generated r {d i})))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `s:num`; `d:num->A`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[ISOMORPHIC_MODULE_FINITE_GENERATION]
     `module r (M:B group#(A->B->B)) /\
      finitely_generated_module r (N:C group#(A->C->C))
      ==> isomorphic_module r (M,N) ==> finitely_generated_module r M`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_FREE_MODULE;
                 MODULE_SUM_MODULE; NOETHERIAN_PROD_MODULE;
                 MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                   PID_IMP_NOETHERIAN_RING; MODULE_FREE_MODULE;
                   FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG];
      MATCH_MP_TAC NOETHERIAN_SUM_MODULE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
                   RING_IDEAL_IDEAL_GENERATED; NOETHERIAN_QUOTIENT_MODULE;
                   MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                   NOETHERIAN_RING_MODULE; PID_IMP_NOETHERIAN_RING]]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_STRUCTURE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `p:num->A` (X_CHOOSE_THEN `k:num->num`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num->A`; `k:num->num`; `1..m`]
    PID_INVARIANT_FACTORS_OF_PRIME_POWERS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `s:num`; `d:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (free_module r (1..n))
     (sum_module (1..m)
       (\j. quotient_module (ring_module r)
             (ideal_generated r
               {ring_pow r ((p:num->A) j) ((k:num->num) j)})))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
  ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The layers of a module: module_layer r M p i is M[p] INTER p^i M, the set *)
(* of the elements p^i y that p kills. It is a submodule that the ideal (p)  *)
(* kills, and isomorphic modules have isomorphic layers. The uniqueness      *)
(* theorems below count the dimensions of the layers of the two normal forms *)
(* over r/(q), for a prime q.                                                *)
(* ------------------------------------------------------------------------- *)

let module_layer = new_definition
 `module_layer (r:A ring) (M:B group#(A->B->B)) p i =
        {x | x IN group_carrier(FST M) /\ SND M p x = group_id(FST M) /\
             ?y. y IN group_carrier(FST M) /\ x = SND M (ring_pow r p i) y}`;;

let SUBMODULE_MODULE_LAYER = prove
 (`!r G (e:A->B->B) p i.
        module r (G,e) /\ p IN ring_carrier r
        ==> submodule r (G,e) (module_layer r (G,e) p i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_layer r (G,e) p i =
    {x | x IN group_carrier G /\ (e:A->B->B) p x IN {group_id G}} INTER
    group_image (G,G) (e (ring_pow r p i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_layer; group_image; EXTENSION; IN_INTER; IN_ELIM_THM;
                IN_SING; IN_IMAGE; FST; SND] THEN
    MESON_TAC[];
    MATCH_MP_TAC SUBMODULE_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL];
      MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN EXISTS_TAC `e:A->B->B` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_POW]]]);;

let MODULE_LAYER_KILLED = prove
 (`!r G (e:A->B->B) p i a x.
        module r (G,e) /\ p IN ring_carrier r /\
        a IN ideal_generated r {p} /\ x IN module_layer r (G,e) p i
        ==> e a x = group_id G`,
  REWRITE_TAC[module_layer; IN_ELIM_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r p c = ring_mul r c (p:A)` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]]);;

let ISOMORPHIC_MODULE_LAYER = prove
 (`!r G (e:A->B->B) H (f:A->C->C) p i.
        module r (G,e) /\ p IN ring_carrier r /\
        isomorphic_module r ((G,e),(H,f))
        ==> isomorphic_module r
             ((subgroup_generated G (module_layer r (G,e) p i),e),
              (subgroup_generated H (module_layer r (H,f) p i),f))`,
  let lemma = prove
   (`!r G (e:A->B->B) H (f:A->C->C) h p i.
          p IN ring_carrier r /\ module_homomorphism r ((G,e),(H,f)) h
          ==> IMAGE h (module_layer r (G,e) p i) SUBSET
              module_layer r (H,f) p i`,
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE; module_layer; FST; SND; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      EXISTS_TAC `(h:B->C) y` THEN ASM_MESON_TAC[RING_POW]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `h:B->C` THEN STRIP_TAC THEN
  EXISTS_TAC `h:B->C` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[module_layer; SUBSET; IN_ELIM_THM; FST]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`; `h:B->C`;
                 `\y. @x. x IN group_carrier G /\ (h:B->C) x = y`]
                MODULE_ISOMORPHISM_INVERSE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `G:B group`;
                 `e:A->B->B`; `\y. @x. x IN group_carrier G /\ (h:B->C) x = y`;
                 `p:A`; `i:num`] lemma) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  EXISTS_TAC `@x. x IN group_carrier G /\ (h:B->C) x = z` THEN
  SUBGOAL_THEN `(z:C) IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:C) IN module_layer (r:A ring) (H,(f:A->C->C)) (p:A) i` THEN
    SIMP_TAC[module_layer; IN_ELIM_THM; FST; SND];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of cyclic modules r/(c^h) over a PID at a prime q, for a prime c:  *)
(* trivial unless c is associate to q and i < h, when the layer is the       *)
(* multiples of the coset of c^(h-1), on which a acts as zero exactly when q *)
(* divides a.                                                                *)
(* ------------------------------------------------------------------------- *)

let PID_CYCLIC_LAYER_TRIVIAL = prove
 (`!(r:A ring) c h q (i:num).
        PID r /\ ring_prime r c /\ ring_prime r q /\
        ~(ring_associates r c q /\ i < h)
        ==> module_layer r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h})) q i =
            {group_id(FST(quotient_module (ring_module r)
                           (ideal_generated r {ring_pow r c h})))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ (q:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_pow r c h} <=>
          ring_divides r (ring_pow r c h) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h:A}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_pow r c h:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_pow r c h:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `SND(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  ASM_REWRITE_TAC[module_layer; SUBSET; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `z:A->bool`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_associates r c (q:A)` THENL
   [SUBGOAL_THEN `ring_divides r (ring_pow r c h) (ring_pow r (q:A) i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r (q:A) h` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_ASSOCIATES_POW; RING_DIVIDES_ASSOCIATES];
        SUBGOAL_THEN `i = h + (i - h:num)` SUBST1_TAC THENL
         [SUBGOAL_THEN `h:num <= i` MP_TAC THENL
           [ASM_SMT_TAC[NOT_LT]; ARITH_TAC];
          ASM_SIMP_TAC[RING_POW_ADD; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
                       RING_POW]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y:A = ring_add r (ring_sub r y (ring_mul r (ring_pow r q i) w))
                       (ring_mul r (ring_pow r q i) w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y t:A. y IN ring_carrier r /\ t IN ring_carrier r
                  ==> y = ring_add r (ring_sub r y t) t`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SIMP_TAC[RING_DIVIDES_RMUL]];
    MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT THEN EXISTS_TAC `q:A` THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A`; `c:A`; `1`; `h:num`]
      PID_COPRIME_PRIME_POWERS) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN ASM_SMT_TAC[RING_ASSOCIATES_SYM]]);;

let PID_CYCLIC_LAYER_GENERATOR = prove
 (`!(r:A ring) c h q (i:num).
        PID r /\ ring_prime r c /\ ring_prime r q /\
        ring_associates r c q /\ i < h
        ==> right_coset (ring_additive_group r)
             (ideal_generated r {ring_pow r c h}) (ring_pow r c (h - 1)) IN
            module_layer r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h})) q i /\
            (!a. a IN ring_carrier r
                 ==> (SND(quotient_module (ring_module r)
                           (ideal_generated r {ring_pow r c h})) a
                       (right_coset (ring_additive_group r)
                         (ideal_generated r {ring_pow r c h})
                         (ring_pow r c (h - 1))) =
                      group_id(FST(quotient_module (ring_module r)
                                    (ideal_generated r {ring_pow r c h}))) <=>
                      ring_divides r q a)) /\
            (!x. x IN module_layer r
                       (quotient_module (ring_module r)
                         (ideal_generated r {ring_pow r c h})) q i
                 ==> ?a. a IN ring_carrier r /\
                         x = SND(quotient_module (ring_module r)
                                  (ideal_generated r {ring_pow r c h})) a
                              (right_coset (ring_additive_group r)
                                (ideal_generated r {ring_pow r c h})
                                (ring_pow r c (h - 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ (q:A) IN ring_carrier r /\ ~(c = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r c h = ring_mul r c (ring_pow r (c:A) (h - 1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `h = SUC(h - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (ring_divides r (ring_pow r c h)
                (ring_mul r a (ring_pow r c (h - 1))) <=>
               ring_divides r q a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow r c h = ring_mul r (ring_pow r c (h - 1)) (c:A) /\
      ring_mul r a (ring_pow r c (h - 1)) =
      ring_mul r (ring_pow r c (h - 1)) (a:A)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_MESON_TAC[RING_ASSOCIATES_DIVIDES; RING_ASSOCIATES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_pow r c h} <=>
          ring_divides r (ring_pow r c h) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_pow r c h:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_pow r c h:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_DIVIDES_REFL] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_pow r c (h - 1):A` THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_associates r c (q:A)` THEN
    REWRITE_TAC[ring_associates; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC
     `right_coset (ring_additive_group r) jj
       (ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i))):A->bool` THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i)):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r c (h - 1) =
      ring_mul r (ring_pow r q i)
       (ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i))):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `h - 1 = i + (h - 1 - i)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD; ARITH_RULE `(i + j) - i:num = j`] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW; RING_MUL];
      ASM_SMT_TAC[RING_POW; RING_MUL]];
    ASM_SIMP_TAC[RING_POW; RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r c (h - 1)) (y:A)` MP_TAC THENL
   [SUBGOAL_THEN `ring_divides r (ring_mul r c (ring_pow r c (h - 1)))
                                 (ring_mul r c (y:A))`
    MP_TAC THENL
     [MATCH_MP_TAC(MESON[RING_ASSOCIATES_DIVIDES]
       `!a b b'. ring_associates r a a /\ ring_associates r b b' /\
                 ring_divides r a b ==> ring_divides r a (b':A)`) THEN
      EXISTS_TAC `ring_mul r q (y:A)` THEN
      ASM_SIMP_TAC[RING_ASSOCIATES_REFL; RING_MUL; RING_POW] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES_RMUL2] THEN
      ASM_SMT_TAC[RING_ASSOCIATES_SYM];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW]];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r c (h - 1)) a =
      ring_mul r a (ring_pow r c (h - 1)):A`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      ASM_SMT_TAC[RING_POW]]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of products. The layer of a binary or indexed product is the       *)
(* product of the layers, and the layers of a free module at a regular       *)
(* element are trivial.                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_LAYER_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) p i.
        module_layer r (prod_module M N) p i =
        {z | FST z IN module_layer r M p i /\ SND z IN module_layer r N p i}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `p:A`; `i:num`] THEN
  REWRITE_TAC[prod_module; module_layer; FST; SND; PROD_GROUP; EXTENSION;
              FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; PAIR_EQ;
              EXISTS_PAIR_THM] THEN
  SMT_TAC[]);;

let MODULE_LAYER_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) p i.
        module_layer r (product_module k M) p i =
        {x | x IN EXTENSIONAL k /\
             !j. j IN k ==> x j IN module_layer r (M j) p i}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `p:A`; `i:num`] THEN
  REWRITE_TAC[product_module; module_layer; FST; SND; ETA_AX;
              PRODUCT_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION; RESTRICTION_UNIQUE_ALT] THEN
  REWRITE_TAC[ISPEC `EXTENSIONAL (k:K->bool):(K->B)->bool` IN] THEN
  X_GEN_TAC `x:K->B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
   check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_TAC `y:K->B`) THEN
  EXISTS_TAC `RESTRICTION k (y:K->B)` THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_LAYER_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) p i.
        ring_regular r p
        ==> module_layer r (free_module r k) p i =
            {group_id(FST(free_module r k))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_TORSION_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  REWRITE_TAC[FREE_MODULE_ALT; FST; SND] THEN
  SPEC_TAC(`\a x. RESTRICTION k (\i. ring_mul r a ((x:K->A) i))`,
           `d:A->(K->A)->K->A`) THEN
  SPEC_TAC(`sum_group k (\i:K. ring_additive_group(r:A ring))`,
           `FF:(K->A)group`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[module_torsion; module_layer; FST; SND; EXTENSION; IN_ELIM_THM;
              IN_SING] THEN
  DISCH_TAC THEN X_GEN_TAC `x:K->A` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN EXISTS_TAC `group_id FF:K->A` THEN
    ASM_SIMP_TAC[GROUP_ID; RING_POW]]);;

(* Let the layer with index i at a prime q of a module M0 be trivial, and    *)
(* let that of each of finitely many modules M_j be trivial, or (for j in J) *)
(* generated by one element with annihilator (q). Then the layer of the      *)
(* product of M0 and the M_j is free on J over r/(q).                        *)
let ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT = prove
 (`!r q i G0 (e0:A->B->B) (G:K->C group) (e:K->A->C->C) (g:K->C) J s.
        ring_prime r q /\ FINITE s /\ J SUBSET s /\
        module r (G0,e0) /\ module_layer r (G0,e0) q i = {group_id G0} /\
        (!j. j IN s ==> module r (G j,e j)) /\
        (!j. j IN J
             ==> g j IN module_layer r (G j,e j) q i /\
                 (!a. a IN ring_carrier r
                      ==> (e j a (g j) = group_id(G j) <=>
                           ring_divides r q a)) /\
                 (!x. x IN module_layer r (G j,e j) q i
                      ==> ?a. a IN ring_carrier r /\ x = e j a (g j))) /\
        (!j. j IN s DIFF J
             ==> module_layer r (G j,e j) q i = {group_id(G j)})
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q})) J,
              (subgroup_generated
                (FST(prod_module (G0,e0) (product_module s (\j. G j,e j))))
                (module_layer r
                  (prod_module (G0,e0) (product_module s (\j. G j,e j))) q i),
               quotient_ring_action
                (SND(prod_module (G0,e0)
                      (product_module s (\j. G j,e j))))))`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) p i.
          module r M /\ p IN ring_carrier r
          ==> module_layer r M p i subgroup_of FST M`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_LAYER]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
  SUBGOAL_THEN `FINITE(J:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ideal_generated r {q} <=> ring_divides r q a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{q:A}`] RING_IDEAL_IDEAL_GENERATED) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (prod_module (G0,e0) (product_module s (\j. G j,e j))) /\
    module_layer r (prod_module (G0,e0) (product_module s (\j. G j,e j))) q i
    subgroup_of FST(prod_module (G0,(e0:A->B->B))
                     (product_module s (\j. (G:K->C group) j,
                                            (e:K->A->C->C) j)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[MODULE_PROD_MODULE; MODULE_PRODUCT_MODULE];
      ASM_SIMP_TAC[lemma]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_layer (r:A ring)
     (prod_module (G0:B group,(e0:A->B->B))
       (product_module s (\j. (G:K->C group) j,(e:K->A->C->C) j))) q i =
    {z | FST z = group_id G0 /\ EXTENSIONAL s (SND z) /\
         !j. j IN s
             ==> SND z j IN
                 module_layer r ((G:K->C group) j,(e:K->A->C->C) j) q i}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[MODULE_LAYER_PROD_MODULE; MODULE_LAYER_PRODUCT_MODULE;
                    IN_SING; IN_ELIM_THM;
                    ISPEC `EXTENSIONAL (s:K->bool):(K->C)->bool` IN];
    ALL_TAC] THEN
  ABBREV_TAC `Iq = ideal_generated r {q:A}` THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (g:K->C) j IN group_carrier(G j) /\
            (!b. b IN Iq ==> (e:K->A->C->C) j b (g j) = group_id(G j)) /\
            (!a. a IN ring_carrier r
                 ==> quotient_ring_action (e j) (ring_coset r Iq a) (g j) =
                     e j a (g j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(g:K->C) j IN group_carrier(G j)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:K->C) j IN
        module_layer r ((G:K->C group) j,(e:K->A->C->C) j) q i` THEN
      SIMP_TAC[module_layer; IN_ELIM_THM; FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN Iq ==> (e:K->A->C->C) j b (g j) = group_id(G j)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
    EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[isomorphic_module] THEN
  SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[FREE_MODULE_ALT] THEN
  EXISTS_TAC
   `\v:K->A->bool.
      group_id(G0:B group),
      RESTRICTION s (\j. if j IN J
                         then quotient_ring_action ((e:K->A->C->C) j) (v j)
                                           ((g:K->C) j)
                         else group_id((G:K->C group) j))` THEN
  ASM_SIMP_TAC[module_homomorphism; GROUP_ISOMORPHISM;
               GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[prod_module; product_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[PROD_GROUP; PRODUCT_GROUP; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!j. j IN s
        ==> group_id((G:K->C group) j) IN module_layer r (G j,e j) q i /\
            (!a x. a IN ring_carrier r /\ x IN module_layer r (G j,e j) q i
                   ==> (e:K->A->C->C) j a x IN module_layer r (G j,e j) q i) /\
            (!x. x IN module_layer r (G j,e j) q i
                 ==> x IN group_carrier(G j)) /\
            (!b x. b IN Iq /\ x IN module_layer r (G j,e j) q i
                   ==> e j b x = group_id(G j))`
  (LABEL_TAC "L") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:K->C group) j`; `(e:K->A->C->C) j`;
                   `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:K->C group) j`; `(e:K->A->C->C) j`;
                   `q:A`; `i:num`] MODULE_LAYER_KILLED) THEN
    ASM_SIMP_TAC[submodule; subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c u v. quotient_ring_action (\a (x,y). (e0:A->B->B) a x,
                         RESTRICTION s (\i. (e:K->A->C->C) i a (y i)))
                         c (u,v) =
            quotient_ring_action e0 c u,
            RESTRICTION s (\i. quotient_ring_action (e i) c ((v:K->C) i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[quotient_ring_action]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:K->A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A->bool`; `x:K->A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(e0:A->B->B) b (group_id G0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
        EXISTS_TAC `G0:B group` THEN
        ASM_SIMP_TAC[GROUP_ID] THEN
        ASM_SMT_TAC[MODULE_SMUL_ID; RING_DIVIDES_IN_CARRIER];
        ASM_SMT_TAC[MODULE_SMUL_ID]];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `x:K->A->bool` o concl)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RESTRICTION; QUOTIENT_RING_MUL; RING_MUL] THEN
      SUBGOAL_THEN
       `quotient_ring_action ((e:K->A->C->C) j) (ring_coset r Iq b)
          (e j a ((g:K->C) j)) = e j b (e j a (g j))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
        EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(e:K->A->C->C) j b (group_id((G:K->C group) j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
        EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[GROUP_ID];
        ASM_SMT_TAC[MODULE_SMUL_ID]]];
    X_GEN_TAC `x:K->A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B#(K->C)` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:K->A->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[FST; SND; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `x:K->A->bool` o concl)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `!j. ?a. j IN J ==> a IN ring_carrier r /\
                         SND(z:B#(K->C)) j = (e:K->A->C->C) j a ((g:K->C) j)`
    MP_TAC THENL
     [X_GEN_TAC `j:K` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `aa:K->A`)] THEN
    EXISTS_TAC `RESTRICTION J (\j. ring_coset r Iq ((aa:K->A) j))` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN EXISTS_TAC `(aa:K->A) j` THEN
      ASM_SIMP_TAC[RESTRICTION]] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      SUBGOAL_THEN `(j:K) IN s DIFF J` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_DIFF]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN s`) o SPEC `j:K` o
        check (fun th -> is_forall(concl th) &&
                         free_in `z:B#(K->C)` (concl th))) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC
          [MP (SPEC `j:K` th) (ASSUME `(j:K) IN s DIFF J`)]) o
        check (free_in `(DIFF):(K->bool)->(K->bool)->K->bool` o concl)) THEN
      REWRITE_TAC[IN_SING] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `RESTRICTION J (x:K->A->bool)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:K) IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `(J:K->bool) SUBSET s` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K` o check (fun th ->
      is_forall(concl th) && free_in `x:K->A->bool` (concl th) &&
      free_in `y:K->A->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub r a b:A` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[GROUP_DIV_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The layers of r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) at a prime q, and the *)
(* uniqueness of the elementary divisors. The layer with index i is free     *)
(* over r/(q) on the set of the j with p_j associate to q and i < k_j        *)
(* (PID_ELEMENTARY_LAYER). A layer is a module over r/(q) by                 *)
(* quotient_ring_action, and isomorphic modules have isomorphic layers over  *)
(* r/(q); so the number of the j with p_j associate to q and k_j = h is      *)
(* determined by the module.                                                 *)
(* ------------------------------------------------------------------------- *)

let PID_ELEMENTARY_LAYER = prove
 (`!(r:A ring) n m (p:num->A) (k:num->num) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j)
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q}))
               {j | j IN 1..m /\ ring_associates r (p j) q /\ i < k j},
              (subgroup_generated
                (FST(prod_module (free_module r (1..n))
                      (sum_module (1..m)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {ring_pow r (p j) (k j)})))))
                (module_layer r
                  (prod_module (free_module r (1..n))
                    (sum_module (1..m)
                      (\j. quotient_module (ring_module r)
                            (ideal_generated r {ring_pow r (p j) (k j)}))))
                  q i),
               quotient_ring_action
                (SND(prod_module (free_module r (1..n))
                      (sum_module (1..m)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r
                                {ring_pow r (p j) (k j)})))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:A`; `i:num`;
    `FST(free_module (r:A ring) (1..n))`;
    `SND(free_module (r:A ring) (1..n))`;
    `\j. FST(quotient_module (ring_module r)
              (ideal_generated r
                {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `\j. SND(quotient_module (ring_module r)
              (ideal_generated r
                {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `\j. right_coset (ring_additive_group r)
          (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})
          (ring_pow r (p j) (k j - 1))`;
    `{j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
          i < (k:num->num) j}`;
    `1..m`] ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT) THEN
  REWRITE_TAC[PAIR; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_FREE_MODULE; MODULE_LAYER_FREE_MODULE;
               INTEGRAL_DOMAIN_REGULAR;
               MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN CONJ_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [MATCH_MP_TAC PID_CYCLIC_LAYER_GENERATOR;
    MATCH_MP_TAC PID_CYCLIC_LAYER_TRIVIAL] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_NUMSEG]);;

let MODULE_LAYER_QUOTIENT_RING_ACTION = prove
 (`!r (M:B group#(A->B->B)) q i.
        module r M /\ q IN ring_carrier r
        ==> module (quotient_ring r (ideal_generated r {q}))
             (subgroup_generated (FST M) (module_layer r M q i),
              quotient_ring_action (SND M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `q:A`; `i:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_layer (r:A ring) (G:B group,(e:A->B->B)) q i subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_LAYER; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_RING_ACTION THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; MODULE_SUBMODULE;
               SUBMODULE_MODULE_LAYER; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_MESON_TAC[MODULE_LAYER_KILLED]);;

let ISOMORPHIC_MODULE_LAYER_QUOTIENT_RING_ACTION = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) q i.
        module r M /\ q IN ring_carrier r /\ isomorphic_module r (M,N)
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             ((subgroup_generated (FST M) (module_layer r M q i),
               quotient_ring_action (SND M)),
              (subgroup_generated (FST N) (module_layer r N q i),
               quotient_ring_action (SND N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `q:A`; `i:num`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_QUOTIENT_RING_ACTION THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_LAYER; RING_IDEAL_IDEAL_GENERATED]);;

let PID_ELEMENTARY_DIVISORS_UNIQUE = prove
 (`!(r:A ring) n m (p:num->A) (k:num->num) n' m' (p':num->A) (k':num->num).
        PID r /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j) /\ 1 <= k' j) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> !q h. ring_prime r q
                  ==> CARD {j | j IN 1..m /\ ring_associates r (p j) q /\
                                k j = h} =
                      CARD {j | j IN 1..m' /\ ring_associates r (p' j) q /\
                                k' j = h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. CARD {j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
                  i < (k:num->num) j} =
        CARD {j | j IN 1..m' /\ ring_associates r ((p':num->A) j) q /\
                  i < (k':num->num) j}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC(ISPEC `quotient_ring r (ideal_generated r {q:A})`
      ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN CONJ_TAC THENL
     [SIMP_TAC[TRIVIAL_RING_10; QUOTIENT_RING_1; QUOTIENT_RING_0;
                RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {q:A}`; `ring_1 r:A`]
        IN_RING_COSET_SELF) THEN
      ASM_REWRITE_TAC[RING_1; RING_IDEAL_IDEAL_GENERATED] THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_DIVIDES_ONE] THEN
      ASM_SMT_TAC[ring_prime];
      ALL_TAC] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `(subgroup_generated
        (FST(prod_module (free_module r (1..n))
              (sum_module (1..m)
                (\j. quotient_module (ring_module r)
                      (ideal_generated r
                        {ring_pow r ((p:num->A) j) ((k:num->num) j)})))))
        (module_layer r
          (prod_module (free_module r (1..n))
            (sum_module (1..m)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {ring_pow r (p j) (k j)}))))
          q i),
       quotient_ring_action
        (SND(prod_module (free_module r (1..n))
              (sum_module (1..m)
                (\j. quotient_module (ring_module r)
                      (ideal_generated r {ring_pow r (p j) (k j)}))))))` THEN
    ASM_SIMP_TAC[PID_ELEMENTARY_LAYER] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `(subgroup_generated
        (FST(prod_module (free_module r (1..n'))
              (sum_module (1..m')
                (\j. quotient_module (ring_module r)
                      (ideal_generated r
                        {ring_pow r ((p':num->A) j) ((k':num->num) j)})))))
        (module_layer r
          (prod_module (free_module r (1..n'))
            (sum_module (1..m')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {ring_pow r (p' j) (k' j)}))))
          q i),
       quotient_ring_action
        (SND(prod_module (free_module r (1..n'))
              (sum_module (1..m')
                (\j. quotient_module (ring_module r)
                      (ideal_generated r {ring_pow r (p' j) (k' j)}))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_MODULE_LAYER_QUOTIENT_RING_ACTION THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MODULE_PROD_MODULE] THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN
      REWRITE_TAC[MODULE_SUM_MODULE] THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
      ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      ASM_SIMP_TAC[PID_ELEMENTARY_LAYER]];
    ALL_TAC] THEN
  ASM_CASES_TAC `h = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
           (k:num->num) j = 0} = {} /\
      {j | j IN 1..m' /\ ring_associates r ((p':num->A) j) q /\
           (k':num->num) j = 0} = {}`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_NUMSEG] THEN
    CONJ_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        free_in `k:num->num` (concl th) &&
        is_imp(snd(strip_forall(concl th)))));
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        free_in `k':num->num` (concl th) &&
        is_imp(snd(strip_forall(concl th)))))] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (p:num->A) (k:num->num).
        {j | j IN 1..m /\ ring_associates r (p j) q /\ k j = h} =
        {j | j IN 1..m /\ ring_associates r (p j) q /\ h - 1 < k j} DIFF
        {j | j IN 1..m /\ ring_associates r (p j) q /\ h < k j}`
  (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `!x:num. x = h <=> h - 1 < x /\ ~(h < x)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CARD_DIFF; FINITE_RESTRICT; FINITE_NUMSEG; SUBSET; IN_ELIM_THM;
           ARITH_RULE `h < k ==> h - 1 < k`] THEN
  ASM_REWRITE_TAC[]);;

let PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE = prove
 (`!r G (e:A->B->B) n m (p:num->A) (k:num->num) n' m' (p':num->A)
     (k':num->num).
        PID r /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j) /\ 1 <= k' j) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> n = n' /\
            !q h. ring_prime r q
                  ==> CARD {j | j IN 1..m /\ ring_associates r (p j) q /\
                                k j = h} =
                      CARD {j | j IN 1..m' /\ ring_associates r (p' j) q /\
                                k' j = h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC PID_MODULE_RANK_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:B group`; `e:A->B->B`; `m:num`; `p:num->A`;
      `k:num->num`; `m':num`; `p':num->A`; `k':num->num`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PID_ELEMENTARY_DIVISORS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `n':num`] THEN ASM_REWRITE_TAC[] THEN
    ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of a cyclic module r/(d), d not 0, at a prime q: trivial unless    *)
(* q^(i+1) divides d, when they are generated by the coset of d/q.           *)
(* ------------------------------------------------------------------------- *)

let PID_QUOTIENT_LAYER_GENERATOR = prove
 (`!(r:A ring) d q c (i:num).
        PID r /\ ring_prime r q /\ ~(d = ring_0 r) /\ c IN ring_carrier r /\
        d = ring_mul r (ring_pow r q (i + 1)) c
        ==> right_coset (ring_additive_group r) (ideal_generated r {d})
             (ring_mul r (ring_pow r q i) c) IN
            module_layer r
             (quotient_module (ring_module r) (ideal_generated r {d})) q i /\
            (!a. a IN ring_carrier r
                 ==> (SND(quotient_module (ring_module r)
                           (ideal_generated r {d})) a
                       (right_coset (ring_additive_group r)
                         (ideal_generated r {d})
                         (ring_mul r (ring_pow r q i) c)) =
                      group_id(FST(quotient_module (ring_module r)
                                    (ideal_generated r {d}))) <=>
                      ring_divides r q a)) /\
            (!x. x IN module_layer r
                       (quotient_module (ring_module r)
                         (ideal_generated r {d})) q i
                 ==> ?a. a IN ring_carrier r /\
                         x = SND(quotient_module (ring_module r)
                                  (ideal_generated r {d})) a
                              (right_coset (ring_additive_group r)
                                (ideal_generated r {d})
                                (ring_mul r (ring_pow r q i) c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r q (i + 1)) c =
    ring_mul r q (ring_mul r (ring_pow r q i) (c:A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                  z IN ring_carrier r
                  ==> ring_mul r (ring_mul r x y) z =
                      ring_mul r y (ring_mul r x z)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `d:A`)) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `ring_mul r (ring_pow r q (i + 1)) c =
    ring_mul r q (ring_mul r (ring_pow r q i) (c:A))`]) THEN
  ABBREV_TAC `t = ring_mul r (ring_pow r q i) (c:A)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ ~(t = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_mul r q t = ring_0 (r:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_mul r q t} <=>
          ring_divides r (ring_mul r q t) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (ring_divides r (ring_mul r q t) (ring_mul r a t) <=>
               ring_divides r q a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r q t = ring_mul r t (q:A) /\
                  ring_mul r a t = ring_mul r t (a:A)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_mul r q t:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_mul r q t:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_REFL] THEN CONJ_TAC THENL
     [EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `right_coset (ring_additive_group r) jj (c:A)` THEN
      CONJ_TAC THENL [EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "t" THEN ASM_MESON_TAC[RING_POW]];
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_DIVIDES_LMUL2] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r t a = ring_mul r a (t:A)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let PID_QUOTIENT_LAYER_TRIVIAL = prove
 (`!(r:A ring) d q (i:num).
        PID r /\ ring_prime r q /\ d IN ring_carrier r /\
        ~(ring_divides r (ring_pow r q (i + 1)) d)
        ==> module_layer r
             (quotient_module (ring_module r) (ideal_generated r {d})) q i =
            {group_id(FST(quotient_module (ring_module r)
                           (ideal_generated r {d})))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier r /\
          ring_divides r d (ring_mul r (ring_pow r q (i + 1)) w)
          ==> ring_divides r d (ring_mul r (ring_pow r q i) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o check
     (fun th -> concl th =
       `ring_divides r d (ring_mul r (ring_pow r q (i + 1)) (w:A))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_CASES_TAC `ring_divides r q (c:A)` THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o check
       (fun th -> concl th = `ring_divides r q (c:A)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC o
        CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      EXISTS_TAC `c':A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `q:A`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      UNDISCH_TAC
       `ring_mul r (ring_pow r q (i + 1)) w = ring_mul r d (c:A)` THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a q w d c':A.
          a IN ring_carrier r /\ q IN ring_carrier r /\ w IN ring_carrier r /\
          d IN ring_carrier r /\ c' IN ring_carrier r
          ==> ring_mul r (ring_mul r a q) w =
              ring_mul r d (ring_mul r q c')
              ==> ring_mul r q (ring_mul r a w) =
                  ring_mul r q (ring_mul r d c')`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coprime r (c:A,ring_pow r q (i + 1))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
      MATCH_MP_TAC RING_COPRIME_LPOW THEN
      ASM_SIMP_TAC[PID_IMP_UFD; RING_IRREDUCIBLE_COPRIME_EQ;
                   PID_IRREDUCIBLE_EQ_PRIME];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `~ring_divides r (ring_pow r q (i + 1)) (d:A)`)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC RING_COPRIME_DIVPROD_RIGHT THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_mul r (ring_pow r q (i + 1)) w = ring_mul r d (c:A)`)) THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {d} <=> ring_divides r d y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (quotient_module (ring_module r) (ideal_generated r {d:A}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {d:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {d:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `SND(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  ASM_REWRITE_TAC[module_layer; SUBSET; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `z:A->bool`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `y:A = ring_add r (ring_sub r y (ring_mul r (ring_pow r q i) w))
                     (ring_mul r (ring_pow r q i) w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r y t:A. y IN ring_carrier r /\ t IN ring_carrier r
                ==> y = ring_add r (ring_sub r y t) t`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r q (i + 1)) w =
    ring_sub r (ring_mul r q y)
     (ring_mul r q (ring_sub r y (ring_mul r (ring_pow r q i) (w:A))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC(RING_RULE
     `!r q x y w:A. q IN ring_carrier r /\ x IN ring_carrier r /\
                    y IN ring_carrier r /\ w IN ring_carrier r
                    ==> ring_mul r (ring_mul r x q) w =
                        ring_sub r (ring_mul r q y)
                         (ring_mul r q (ring_sub r y (ring_mul r x w)))`) THEN
    ASM_SIMP_TAC[RING_POW];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[RING_DIVIDES_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of r^n x r/(d_1) x ... x r/(d_s) and their dimensions: the number  *)
(* of the j with q^(i+1) dividing d_j is an isomorphism invariant.           *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_LAYER = prove
 (`!(r:A ring) n s (d:num->A) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= s ==> d j IN ring_carrier r /\ ~(d j = ring_0 r))
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q}))
               {j | j IN 1..s /\ ring_divides r (ring_pow r q (i + 1)) (d j)},
              (subgroup_generated
                (FST(prod_module (free_module r (1..n))
                      (sum_module (1..s)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {d j})))))
                (module_layer r
                  (prod_module (free_module r (1..n))
                    (sum_module (1..s)
                      (\j. quotient_module (ring_module r)
                            (ideal_generated r {d j}))))
                  q i),
               quotient_ring_action
                (SND(prod_module (free_module r (1..n))
                      (sum_module (1..s)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {d j})))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:A`; `i:num`;
    `FST(free_module (r:A ring) (1..n))`;
    `SND(free_module (r:A ring) (1..n))`;
    `\j. FST(quotient_module (ring_module r)
              (ideal_generated r {(d:num->A) j}))`;
    `\j. SND(quotient_module (ring_module r)
              (ideal_generated r {(d:num->A) j}))`;
    `\j. right_coset (ring_additive_group r) (ideal_generated r {(d:num->A) j})
          (ring_mul r (ring_pow r q i)
            (@c. c IN ring_carrier r /\
                 d j = ring_mul r (ring_pow r q (i + 1)) c))`;
    `{j | j IN 1..s /\ ring_divides r (ring_pow r q (i + 1)) ((d:num->A) j)}`;
    `1..s`] ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT) THEN
  REWRITE_TAC[PAIR; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_FREE_MODULE; MODULE_LAYER_FREE_MODULE;
               INTEGRAL_DOMAIN_REGULAR;
               MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN CONJ_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `?c:A. c IN ring_carrier r /\
            (d:num->A) j = ring_mul r (ring_pow r q (i + 1)) c`
    MP_TAC THENL [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC
     `c = @c:A. c IN ring_carrier r /\
                (d:num->A) j = ring_mul r (ring_pow r q (i + 1)) c` THEN
    STRIP_TAC THEN MATCH_MP_TAC PID_QUOTIENT_LAYER_GENERATOR THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_NUMSEG];
    MATCH_MP_TAC PID_QUOTIENT_LAYER_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_NUMSEG]]);;

let PID_INVARIANT_LAYER_COUNTS = prove
 (`!(r:A ring) n s (d:num->A) n' s' (d':num->A) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= s
             ==> d j IN ring_carrier r /\ ~(d j = ring_0 r)) /\
        (!j. 1 <= j /\ j <= s'
             ==> d' j IN ring_carrier r /\ ~(d' j = ring_0 r)) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r) (ideal_generated r {d j}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> CARD {j | j IN 1..s /\
                      ring_divides r (ring_pow r q (i + 1)) (d j)} =
            CARD {j | j IN 1..s' /\
                      ring_divides r (ring_pow r q (i + 1)) (d' j)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `quotient_ring r (ideal_generated r {q:A})`
    ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
  SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN CONJ_TAC THENL
   [SIMP_TAC[TRIVIAL_RING_10; QUOTIENT_RING_1; QUOTIENT_RING_0;
             RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {q:A}`; `ring_1 r:A`]
      IN_RING_COSET_SELF) THEN
    ASM_REWRITE_TAC[RING_1; RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_DIVIDES_ONE] THEN
    ASM_SMT_TAC[ring_prime];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `(subgroup_generated
      (FST(prod_module (free_module r (1..n))
            (sum_module (1..s)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {(d:num->A) j})))))
      (module_layer r
        (prod_module (free_module r (1..n))
          (sum_module (1..s)
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {d j}))))
        q i),
     quotient_ring_action
      (SND(prod_module (free_module r (1..n))
            (sum_module (1..s)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {d j}))))))` THEN
  ASM_SIMP_TAC[PID_INVARIANT_LAYER] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `(subgroup_generated
      (FST(prod_module (free_module r (1..n'))
            (sum_module (1..s')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {(d':num->A) j})))))
      (module_layer r
        (prod_module (free_module r (1..n'))
          (sum_module (1..s')
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {d' j}))))
        q i),
     quotient_ring_action
      (SND(prod_module (free_module r (1..n'))
            (sum_module (1..s')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {d' j}))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_LAYER_QUOTIENT_RING_ACTION THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_PROD_MODULE] THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN REWRITE_TAC[MODULE_SUM_MODULE] THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_SIMP_TAC[PID_INVARIANT_LAYER]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the invariant factors: if two products                      *)
(* r^n x r/(d_1) x ... x r/(d_s) with d_1 | ... | d_s nonzero non-units are  *)
(* isomorphic, they have the same number s of cyclic factors, and            *)
(* corresponding d_i are associates (PID_INVARIANT_FACTORS_UNIQUE); for a    *)
(* module that is isomorphic to both, also the ranks n agree                 *)
(* (PID_MODULE_INVARIANT_FACTORS_UNIQUE).                                    *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_FACTORS_UNIQUE = prove
 (`!(r:A ring) n s (d:num->A) n' s' (d':num->A).
        PID r /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                 ~ring_unit r (d i)) /\
        (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier r /\ ~(d' i = ring_0 r) /\
                 ~ring_unit r (d' i)) /\
        (!i. 1 <= i /\ i < s' ==> ring_divides r (d' i) (d'(i + 1))) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r) (ideal_generated r {d j}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> s = s' /\
            !i. 1 <= i /\ i <= s ==> ring_associates r (d i) (d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_UFD) THEN
  MP_TAC(ISPECL [`r:A ring`; `d:num->A`; `s:num`] RING_DIVIDES_CHAIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ch") THEN
  MP_TAC(ISPECL [`r:A ring`; `d':num->A`; `s':num`] RING_DIVIDES_CHAIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ch'") THEN
  SUBGOAL_THEN
   `!q h. ring_prime r q /\ 1 <= h
          ==> CARD {j | j IN 1..s /\
                        ring_divides r (ring_pow r q h) ((d:num->A) j)} =
              CARD {j | j IN 1..s' /\
                        ring_divides r (ring_pow r q h) ((d':num->A) j)}`
  (LABEL_TAC "cnt") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`; `s:num`; `d:num->A`; `n':num`;
                   `s':num`; `d':num->A`; `q:A`; `h - 1`]
      PID_INVARIANT_LAYER_COUNTS) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= h ==> h - 1 + 1 = h`];
    ALL_TAC] THEN
  SUBGOAL_THEN `s:num = s'` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `(d:num->A) 1`] UFD_PRIME_FACTOR_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ARITH_RULE `~(s = 0) ==> 1 <= 1 /\ 1 <= s`];
        DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)] THEN
      USE_THEN "cnt" (MP_TAC o SPECL [`q:A`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_POW_1 o
                  MATCH_MP RING_PRIME_IN_CARRIER) THEN
      SUBGOAL_THEN
       `{j | j IN 1..s /\ ring_divides r q ((d:num->A) j)} = 1..s`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(d:num->A) 1` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "ch" MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG_1] THEN DISCH_THEN SUBST1_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
        MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM]];
      ASM_CASES_TAC `s' = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `(d':num->A) 1`] UFD_PRIME_FACTOR_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ARITH_RULE `~(s' = 0) ==> 1 <= 1 /\ 1 <= s'`];
        DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)] THEN
      USE_THEN "cnt" (MP_TAC o SPECL [`q:A`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_POW_1 o
                  MATCH_MP RING_PRIME_IN_CARRIER) THEN
      SUBGOAL_THEN
       `{j | j IN 1..s' /\ ring_divides r q ((d':num->A) j)} = 1..s'`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(d':num->A) 1` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "ch'" MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
        MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `s:num = s'`)) THEN
  SUBGOAL_THEN
   `!q h j. ring_prime r q /\ 1 <= j /\ j <= s
            ==> (ring_divides r (ring_pow r q h) ((d:num->A) j) <=>
                 ring_divides r (ring_pow r q h) ((d':num->A) j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `h = 0` THENL
     [ASM_SIMP_TAC[ring_pow; RING_DIVIDES_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{j | j IN 1..s /\ ring_divides r (ring_pow r q h) ((d:num->A) j)} =
      {j | j IN 1..s /\ ring_divides r (ring_pow r q h) ((d':num->A) j)}`
    MP_TAC THENL
     [MATCH_MP_TAC UPWARD_CLOSED_NUMSEG_EQ THEN EXISTS_TAC `s:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `~(h = 0) ==> 1 <= h`] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
      ASM_SMT_TAC[RING_DIVIDES_TRANS];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[ring_associates] THEN
  CONJ_TAC THEN MATCH_MP_TAC PID_DIVIDES_PRIME_POWERS THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

let PID_MODULE_INVARIANT_FACTORS_UNIQUE = prove
 (`!r G (e:A->B->B) n s (d:num->A) n' s' (d':num->A).
        PID r /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                 ~ring_unit r (d i)) /\
        (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier r /\ ~(d' i = ring_0 r) /\
                 ~ring_unit r (d' i)) /\
        (!i. 1 <= i /\ i < s' ==> ring_divides r (d' i) (d'(i + 1))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d j})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> n = n' /\ s = s' /\
            !i. 1 <= i /\ i <= s ==> ring_associates r (d i) (d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (prod_module (free_module r (1..n))
       (sum_module (1..s)
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d:num->A) j}))),
      prod_module (free_module r (1..n'))
       (sum_module (1..s')
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d':num->A) j}))))`
  ASSUME_TAC THENL
   [ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PID_INVARIANT_FACTORS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `n':num`] THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`; `1..n'`;
    `sum_module (1..s)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d:num->A) j}))`;
    `sum_module (1..s')
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d':num->A) j}))`]
   MODULE_FREE_RANK_UNIQUE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1;
               INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[MODULE_SUM_MODULE] THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
      NO_TAC) THEN
  MATCH_MP_TAC MODULE_TORSION_SUM_MODULE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED; MODULE_TORSION_QUOTIENT_RING;
               INTEGRAL_DOMAIN_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms into r/i, for a nonzero ideal i of a PID r. Baer's          *)
(* criterion: a map g from an ideal j containing i into r/i that is r-linear *)
(* and kills i is multiplication by an element w of r/i                      *)
(* (PID_QUOTIENT_RING_MODULE_BAER). For a proper ideal j containing i, some  *)
(* nonzero w in r/i is killed by j (PID_QUOTIENT_RING_MODULE_ANNIHILATED).   *)
(* So a homomorphism into r/i from a submodule n of a finitely generated M,  *)
(* with iM SUBSET n and killing iM, extends to M                             *)
(* (PID_QUOTIENT_RING_MODULE_EXTENSION); and for a submodule c of M and x    *)
(* not in c + iM, some homomorphism M -> r/i kills c but not x               *)
(* (PID_QUOTIENT_RING_MODULE_SEPARATION).                                    *)
(* ------------------------------------------------------------------------- *)

let PID_QUOTIENT_RING_MODULE_BAER = prove
 (`!(r:A ring) i j g.
        PID r /\ ring_ideal r i /\ ~(i = {ring_0 r}) /\
        ring_ideal r j /\ i SUBSET j /\
        (!c. c IN j
             ==> g c IN
                 group_carrier(FST(quotient_module (ring_module r) i))) /\
        (!a c. a IN ring_carrier r /\ c IN j
               ==> g(ring_mul r a c) =
                   SND(quotient_module (ring_module r) i) a (g c)) /\
        (!c. c IN i ==> g c = group_id(FST(quotient_module (ring_module r) i)))
        ==> ?w. w IN group_carrier(FST(quotient_module (ring_module r) i)) /\
                !c. c IN j
                    ==> g c = SND(quotient_module (ring_module r) i) c w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?d. d IN ring_carrier r /\ ideal_generated r {d:A} = j`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `?a0. a0 IN ring_carrier r /\ ideal_generated r {a0:A} = i`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a0:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a0:A) IN i /\ (d:A) IN j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `?q:A. q IN ring_carrier r /\ a0 = ring_mul r d q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a0:A) IN ideal_generated r {d}` MP_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a0:A = ring_0 r)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:A. v IN ring_carrier r /\
          (g:A->A->bool) d = right_coset (ring_additive_group r) i v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!c. c IN j
          ==> (g:A->A->bool) c IN
              group_carrier(FST(quotient_module (ring_module r) i))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r q v IN (i:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:A->A->bool) (ring_mul r q d) = i` MP_TAC THENL
     [SUBGOAL_THEN `ring_mul r q d = (a0:A)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_MUL_SYM]; ASM_SMT_TAC[]];
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ v = ring_mul r d t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul r q v IN (i:A->bool)` THEN
    UNDISCH_TAC `ideal_generated r {a0:A} = i` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `q:A`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_mul r q v = ring_mul r (ring_mul r d q) (t:A)` THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(d:A) IN ring_carrier r`; `(q:A) IN ring_carrier r`;
      `(t:A) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `right_coset (ring_additive_group r) i (t:A)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?b:A. b IN ring_carrier r /\ c = ring_mul r b d`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A) IN j` THEN
    UNDISCH_TAC `ideal_generated r {d:A} = j` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `b:A` THEN ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r b (ring_mul r d t))
               (ring_mul r (ring_mul r b d) t) =
    ring_0 (r:A ring)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(d:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
      `(t:A) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    ASM_SIMP_TAC[IN_RING_IDEAL_0]]);;

let PID_QUOTIENT_RING_MODULE_ANNIHILATED = prove
 (`!(r:A ring) i j.
        PID r /\ ring_ideal r i /\ ~(i = {ring_0 r}) /\
        ring_ideal r j /\ i SUBSET j /\ ~(j = ring_carrier r)
        ==> ?w. w IN group_carrier(FST(quotient_module (ring_module r) i)) /\
                ~(w = group_id(FST(quotient_module (ring_module r) i))) /\
                !c. c IN j
                    ==> SND(quotient_module (ring_module r) i) c w =
                        group_id(FST(quotient_module (ring_module r) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?d. d IN ring_carrier r /\ ideal_generated r {d:A} = j`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `?a0. a0 IN ring_carrier r /\ ideal_generated r {a0:A} = i`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a0:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a0:A) IN i /\ (d:A) IN j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `?q:A. q IN ring_carrier r /\ a0 = ring_mul r d q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a0:A) IN ideal_generated r {d}` MP_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a0:A = ring_0 r)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `right_coset (ring_additive_group r) i (q:A)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `q:A` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ideal_generated r {a0:A} = i` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(j:A->bool = ring_carrier r)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ideal_generated r {d:A} = j` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER] THEN
    REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `q:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    UNDISCH_TAC `q = ring_mul r (ring_mul r d q) (s:A)` THEN
    MAP_EVERY UNDISCH_TAC
     [`(d:A) IN ring_carrier r`; `(q:A) IN ring_carrier r`;
      `(s:A) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?b:A. b IN ring_carrier r /\ c = ring_mul r b d`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A) IN j` THEN
      UNDISCH_TAC `ideal_generated r {d:A} = j` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `b:A` THEN ASM_SIMP_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN `ring_mul r (ring_mul r b d) q = ring_mul r (b:A) a0`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(d:A) IN ring_carrier r`; `(b:A) IN ring_carrier r`;
                             `(q:A) IN ring_carrier r`] THEN
      CONV_TAC RING_RULE;
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]]]);;

let PID_QUOTIENT_RING_MODULE_EXTENSION = prove
 (`!(r:A ring) i G (e:A->B->B) n hn.
        PID r /\ ring_ideal r i /\ ~(i = {ring_0 r}) /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\
        module_ideal_product r (G,e) i (group_carrier G) SUBSET n /\
        module_homomorphism r
          ((subgroup_generated G n,e),quotient_module (ring_module r) i) hn /\
        (!z. z IN module_ideal_product r (G,e) i (group_carrier G)
             ==> hn z = group_id(FST(quotient_module (ring_module r) i)))
        ==> ?hg. module_homomorphism r
                   ((G,e),quotient_module (ring_module r) i) hg /\
                 !z. z IN n ==> hg z = hn z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))` MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL]] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{s | submodule r (G,(e:A->B->B)) s /\ n SUBSET s /\
         ?hs. module_homomorphism r
                ((subgroup_generated G s,e),quotient_module (ring_module r) i)
                hs /\
              !z. z IN n ==> hs z = (hn:B->A->bool) z}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `n:B->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    EXISTS_TAC `hn:B->A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hk:B->A->bool` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `k = group_carrier(G:B group)` THENL
   [EXISTS_TAC `hk:B->A->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism r
        ((subgroup_generated G (k:B->bool),(e:A->B->B)),
         quotient_module (ring_module r) i) (hk:B->A->bool)` THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_ANTISYM; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN k ==> (hk:B->A->bool) z IN
                    group_carrier(FST(quotient_module (ring_module r) i))) /\
    (!a z. a IN ring_carrier r /\ z IN k
           ==> hk((e:A->B->B) a z) =
               SND(quotient_module (ring_module r) i) a (hk z))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
        ((subgroup_generated G (k:B->bool),(e:A->B->B)),
         quotient_module (ring_module r) i) (hk:B->A->bool)` THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
     [GSYM PAIR] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                   `\a:A. (e:A->B->B) a x`; `k:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`;
                 `{c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}`;
                 `\c:A. (hk:B->A->bool) ((e:A->B->B) c x)`]
    PID_QUOTIENT_RING_MODULE_BAER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `!c:A. c IN i ==> (e:A->B->B) c x IN n` ASSUME_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        rand(concl th) = `n:B->bool` && is_comb(rator(concl th)))) THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module r (G:B group,(e:A->B->B))`)];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(hk:B->A->bool) ((e:A->B->B) c x) = hn (e c x)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `FST(quotient_module (ring_module r) (i:A->bool))`;
                 `SND(quotient_module (ring_module r) (i:A->bool))`;
                 `k:B->bool`; `hk:B->A->bool`; `x:B`; `w:A->bool`]
    MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_setmul G k (module_span r (G,(e:A->B->B)) {x:B})` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term
                       ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
                         (concl th))) THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> r`) THEN
  SUBGOAL_THEN
   `(k:B->bool) SUBSET
    group_setmul G k (module_span r (G,(e:A->B->B)) {x:B}) /\
    x IN group_setmul G k (module_span r (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_SMT_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ASM SET_TAC[];
    EXISTS_TAC `pg:B->A->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ASM SET_TAC[]]);;

let PID_QUOTIENT_RING_MODULE_SEPARATION = prove
 (`!(r:A ring) i G (e:A->B->B) c x.
        PID r /\ ring_ideal r i /\ ~(i = {ring_0 r}) /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) c /\ x IN group_carrier G /\
        ~(x IN group_setmul G c
                 (module_ideal_product r (G,e) i (group_carrier G)))
        ==> ?hg. module_homomorphism r
                   ((G,e),quotient_module (ring_module r) i) hg /\
                 (!z. z IN c
                      ==> hg z =
                          group_id(FST(quotient_module (ring_module r) i))) /\
                 ~(hg x = group_id(FST(quotient_module (ring_module r) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nn = group_setmul G c (module_ideal_product r (G,(e:A->B->B)) i
                                                 (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) nn` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B->bool) SUBSET nn /\
    module_ideal_product r (G,(e:A->B->B)) i (group_carrier G) SUBSET nn`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; submodule; subgroup_of;
                    GROUP_MUL_RID; SUBMODULE_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `z:B`] THEN
      ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; submodule; subgroup_of;
                    GROUP_MUL_LID; SUBMODULE_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nn:B->bool) SUBSET
    group_setmul G nn (module_span r (G,(e:A->B->B)) {x:B}) /\
    x IN group_setmul G nn (module_span r (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(nn:B->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_MESON_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {a | a IN ring_carrier r /\ (e:A->B->B) a x IN nn}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                   `\a:A. (e:A->B->B) a x`; `nn:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`;
                 `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN nn}`]
    PID_QUOTIENT_RING_MODULE_ANNIHILATED) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        rand(concl th) = `nn:B->bool` &&
        can (find_term ((=) `module_ideal_product:A ring->B group#(A->B->B)->
                             (A->bool)->(B->bool)->B->bool`)) (concl th))) THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP MODULE_1_SMUL
        (ASSUME `module r (G:B group,(e:A->B->B))`)]];
    DISCH_THEN(X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `FST(quotient_module (ring_module r) (i:A->bool))`;
                 `SND(quotient_module (ring_module r) (i:A->bool))`;
                 `nn:B->bool`;
                 `\z:B. group_id(FST(quotient_module (ring_module r)
                                                    (i:A->bool)))`;
                 `x:B`; `w:A->bool`]
    MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; MODULE_HOMOMORPHISM_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `G:B group`; `e:A->B->B`;
                 `group_setmul G nn (module_span r (G,(e:A->B->B)) {x:B})`;
                 `pg:B->A->bool`]
    PID_QUOTIENT_RING_MODULE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
      MAP_EVERY UNDISCH_TAC
       [`module_ideal_product r (G,(e:A->B->B)) i (group_carrier G) SUBSET nn`;
        `(nn:B->bool) SUBSET
         group_setmul G nn (module_span r (G,(e:A->B->B)) {x:B})`] THEN
      SET_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`module_ideal_product r (G,(e:A->B->B)) i (group_carrier G) SUBSET nn`;
        `(z:B) IN
         module_ideal_product r (G,(e:A->B->B)) i (group_carrier G)`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hg:B->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `hg:B->A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN nn` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(c:B->bool) SUBSET nn`; `(z:B) IN c`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hg:B->A->bool) z = pg z` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(nn:B->bool) SUBSET
         group_setmul G nn (module_span r (G,(e:A->B->B)) {x:B})`;
        `(z:B) IN nn`] THEN
      SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(hg:B->A->bool) x = pg x` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;
