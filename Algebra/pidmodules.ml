(* ========================================================================= *)
(* Finitely generated modules over a principal ideal domain: structure and   *)
(* uniqueness.                                                               *)
(*                                                                           *)
(*   module_primary_component r M p   the elements of M that a power of p    *)
(*                                    kills                                  *)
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
(* of the cyclic modules is a sum_module over 1..m. A torsion module has     *)
(* such forms without the free part (PID_TORSION_MODULE_STRUCTURE_THEOREM,   *)
(* PID_TORSION_MODULE_STRUCTURE_THEOREM_INVARIANT). The rank n, the p_j^k_j  *)
(* up to their order and associates, and the d_i up to associates are        *)
(* determined by the module (PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE,          *)
(* PID_MODULE_INVARIANT_FACTORS_UNIQUE), and two products of the second form *)
(* are isomorphic exactly when they have the same n and s and associate d_i  *)
(* (PID_INVARIANT_FACTORS_UNIQUE). The last section has Baer's criterion for *)
(* the modules r/i (PID_QUOTIENT_RING_MODULE_BAER).                          *)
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
(* rank (PID_SUBMODULE_FINITE_FREE_MODULE). So an independent set inside the *)
(* span of a finite set c has at most CARD c elements                        *)
(* (PID_INDEPENDENT_LE_SPAN), and a complement of a submodule u is zero if   *)
(* the module has a finite basis no larger than one of u.                    *)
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN
    ASM_SIMP_TAC[MODULE_SPAN_EMPTY] THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `{}:B->bool` THEN
    ASM_SIMP_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES; LE_REFL;
                 MODULE_INDEPENDENT_EMPTY; MODULE_SPAN_EMPTY] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID o
      MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBMODULE_CLOSED) THEN
  SUBGOAL_THEN
   `module_independent r (G,(e:A->B->B)) t /\ x IN group_carrier G /\
    t SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_MONO; MODULE_INDEPENDENT_IMP_SUBSET;
                  INSERT_SUBSET; SET_RULE `t SUBSET (x:B) INSERT t`];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (fun th -> MP_TAC(SPEC
   `s INTER module_span r (G,(e:A->B->B)) t`
   (MP th (ASSUME `module_independent r (G,(e:A->B->B)) t`)))) THEN
  ASM_SIMP_TAC[SUBMODULE_INTER; SUBMODULE_MODULE_SPAN; INTER_SUBSET] THEN
  REWRITE_TAC[SUBSET_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> ?a m. a IN ring_carrier r /\ m IN module_span r (G,e) t /\
                  w = group_mul G ((e:A->B->B) a x) m`
  (LABEL_TAC "sx") THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT t)`
    MP_TAC THENL
     [ASM_MESON_TAC[SUBSET];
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
  DISCH_THEN(LABEL_TAC "dv" o GSYM) THEN
  ASM_CASES_TAC `d = ring_0 (r:A ring)` THENL
   [EXISTS_TAC `c:B->bool` THEN
    SUBGOAL_THEN `s INTER module_span r (G,(e:A->B->B)) t = s` SUBST_ALL_TAC
    THENL
     [REWRITE_TAC[SET_RULE `(s:B->bool) INTER u = s <=> s SUBSET u`] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      REMOVE_THEN "sx" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `a = ring_0 (r:A ring)` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[RING_DIVIDES_ZERO]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID];
      ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m0. m0 IN module_span r (G,(e:A->B->B)) t /\
         group_mul G (e d x) m0 IN s`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_DIVIDES_REFL]; ALL_TAC] THEN
  ABBREV_TAC `v = group_mul G ((e:A->B->B) d x) m0` THEN
  EXISTS_TAC `(v:B) INSERT c` THEN
  ASM_SIMP_TAC[FINITE_INSERT; INSERT_SUBSET] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_CLAUSES] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
    ASM_SIMP_TAC[IN_INTER] THEN
    MAP_EVERY X_GEN_TAC [`k:A`; `n:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) k v) n =
      group_mul G (e (ring_mul r k d) x) (group_mul G (e k m0) n)`
    SUBST1_TAC THENL
     [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`; `t:B->bool`;
                   `ring_mul r k d:A`;
                   `group_mul G ((e:A->B->B) k m0) n`]
      MODULE_INDEPENDENT_INSERT_IMP) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
    X_GEN_TAC `w:B` THEN EQ_TAC THENL
     [SPEC_TAC(`w:B`,`w:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      DISCH_TAC] THEN
    REMOVE_THEN "sx" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `m:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    SUBGOAL_THEN `ring_divides r d (a:A)` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[ring_divides]] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_mul r d q) x) m =
      group_mul G (e q v) (group_mul G m (group_inv G (e q m0)))`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "v" THEN
      FIRST_ASSUM(fun th -> MODULE_ASM_SIMP_TAC
       [MATCH_MP MODULE_SMUL_SMUL_SYM th; ABELIAN_GROUP_MUL_CANCEL_LEMMA]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM; IN_INTER] THEN
    MAP_EVERY EXISTS_TAC
     [`q:A`; `group_mul G m (group_inv G ((e:A->B->B) q m0))`] THEN
    MP_TAC(ISPECL [`G:B group`; `s:B->bool`; `(e:A->B->B) q v`;
                   `group_mul G m (group_inv G ((e:A->B->B) q m0))`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[SUBMODULE_IMP_SUBGROUP] THEN ASM_MESON_TAC[]]);;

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

let PID_SUBMODULE_FINITE_FREE_MODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        PID r /\ module r M /\ finite_free_module r M /\ submodule r M s
        ==> finite_free_module r (module_on M s) /\
            module_dimension r (module_on M s) <= module_dimension r M`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module; MODULE_ON_PAIR] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)
    ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`;
                 `n:B->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN;
                  INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (n:B->bool)`;
                 `e:A->B->B`; `b:B->bool`] MODULE_DIMENSION_EQ_CARD) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE]);;

let PID_INDEPENDENT_LE_SPAN = prove
 (`!r G (e:A->B->B) b c.
        PID r /\ module r (G,e) /\ FINITE c /\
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
  let lemma' = prove
   (`!r G (e:A->B->B) b c.
          PID r /\ module r (G,e) /\ FINITE c /\ c SUBSET group_carrier G /\
          module_independent r (G,e) b /\ b SUBSET module_span r (G,e) c
          ==> FINITE b /\ CARD b <= CARD c`,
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
      ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `group_carrier G INTER c:B->bool`] lemma') THEN
  ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET; GSYM MODULE_SPAN_RESTRICT] THEN
  ASM_MESON_TAC[CARD_SUBSET; INTER_SUBSET; LE_TRANS]);;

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
  SUBGOAL_THEN `(w:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (w:B->bool)`; `e:A->B->B`;
                 `bw:B->bool`] MODULE_BASIS_EMPTY) THEN
  ASM_SIMP_TAC[trivial_group; CONJUNCT2 SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GSYM CARD_EQ_0] THEN
  MP_TAC(ISPECL [`bu:B->bool`; `bw:B->bool`] CARD_UNION) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `CARD(b:B->bool) <= CARD(bu:B->bool)` THEN ARITH_TAC);;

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
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    (LABEL_TAC "tor")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`]
    MODULE_SPAN_INDEPENDENT_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `d:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `module_monomorphism r ((G,e),(G,e)) ((e:A->B->B) d)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MONOMORPHISM_ALT; MODULE_HOMOMORPHISM_SCALAR; FST] THEN
    REMOVE_THEN "tor" (MP_TAC o REWRITE_RULE
     [module_torsion; EXTENSION; IN_ELIM_THM; IN_SING; FST; SND]) THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_REGULAR];
    REMOVE_THEN "tor" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
                 `(e:A->B->B) d`] MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[FST; MODULE_ON_PAIR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP ISOMORPHIC_MODULE_FINITE_FREENESS
    (CONJ (ASSUME `module r (G:B group,e:A->B->B)`) th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `group_image (G,G) ((e:A->B->B) d)`) THEN
  SUBGOAL_THEN `submodule r (G,e) (group_image (G,G) ((e:A->B->B) d))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_GROUP_IMAGE; MODULE_HOMOMORPHISM_SCALAR];
    ASM_REWRITE_TAC[]] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[finite_free_module] THEN MATCH_MP_TAC MONO_EXISTS THEN
    ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE]]);;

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
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G /\ n SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `Mq = quotient_module (G:B group,(e:A->B->B)) n` THEN
  SUBGOAL_THEN
   `module r (Mq:(B->bool)group#(A->(B->bool)->(B->bool))) /\
    module r (FST Mq,SND Mq) /\
    group_id(FST Mq) = n /\
    group_carrier(FST Mq) = {right_coset G n x | x | x IN group_carrier G} /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> SND Mq a (right_coset G n x) = right_coset G n (e a x)) /\
    module_epimorphism r ((G,e),Mq) (right_coset G n) /\
    (!x. x IN group_carrier G ==> (right_coset G n x = n <=> x IN n))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th -> MP_TAC(ISPECL
      [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] th))
     [QUOTIENT_MODULE_CLAUSES; MODULE_EPIMORPHISM_RIGHT_COSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
      MODULE_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[PAIR];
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
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    SUBMODULE_MODULE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_torsion r (G,(e:A->B->B)) subgroup_of G /\
                module_torsion r (G,(e:A->B->B)) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_NORMAL_SUBGROUP];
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
(* the elements that a power of p kills. It grows with p along divisibility, *)
(* so associates p have the same one (MODULE_PRIMARY_COMPONENT_ASSOCIATES);  *)
(* for p = 0 it is the whole module and for a unit p it is zero; a           *)
(* homomorphism maps it into the component of the target. The torsion        *)
(* submodule of a finitely generated module over a PID is the internal       *)
(* direct sum of the p-primary components, for finitely many pairwise        *)
(* non-associate primes p (PID_TORSION_PRIMARY_INTERNAL, in the two clauses  *)
(* of an internal direct sum): some nonzero element kills the torsion        *)
(* submodule, it is associate to a product of powers of such primes, and a   *)
(* module is the direct sum of the kernels of pairwise coprime elements      *)
(* whose product kills it (MODULE_COPRIME_FAMILY_EXISTS and                  *)
(* MODULE_COPRIME_FAMILY_UNIQUE of Algebra/modules.ml). So a finitely        *)
(* generated torsion module is isomorphic to the sum_module of its primary   *)
(* components (PID_TORSION_MODULE_PRIMARY_DECOMPOSITION).                    *)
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

let MODULE_PRIMARY_COMPONENT_MONO = prove
 (`!r (M:B group#(A->B->B)) p q.
        module r M /\ ring_divides r p q
        ==> module_primary_component r M p SUBSET
            module_primary_component r M q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_primary_component; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r p n) (ring_pow r (q:A) n)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_DIVIDES_POW_POW]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
  TRANS_TAC EQ_TRANS
   `SND(M:B group#(A->B->B)) (ring_mul r c (ring_pow r p n)) x` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_PRIMARY_COMPONENT_ASSOCIATES = prove
 (`!r (M:B group#(A->B->B)) p q.
        module r M /\ ring_associates r p q
        ==> module_primary_component r M p = module_primary_component r M q`,
  REWRITE_TAC[ring_associates] THEN
  MESON_TAC[SUBSET_ANTISYM; MODULE_PRIMARY_COMPONENT_MONO]);;

let MODULE_PRIMARY_COMPONENT_0 = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_primary_component r M (ring_0 r) = group_carrier(FST M)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_primary_component; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `1` THEN MODULE_ASM_SIMP_TAC[RING_POW_1; RING_0]);;

let MODULE_PRIMARY_COMPONENT_UNIT = prove
 (`!r (M:B group#(A->B->B)) u.
        module r M /\ ring_unit r u
        ==> module_primary_component r M u = {group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_primary_component; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
    SUBGOAL_THEN `ring_unit r (ring_pow r (u:A) n)` MP_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_POW]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
    TRANS_TAC EQ_TRANS
     `SND(M:B group#(A->B->B)) (ring_mul r v (ring_pow r u n)) x` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM; MODULE_1_SMUL; PAIR];
      MODULE_ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `0` THEN MODULE_ASM_SIMP_TAC[RING_POW_0; GROUP_ID]]);;

let MODULE_PRIMARY_COMPONENT_HOMOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f p.
        p IN ring_carrier r /\ module_homomorphism r (M,N) f
        ==> IMAGE f (module_primary_component r M p) SUBSET
            module_primary_component r N p`,
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; module_primary_component; IN_ELIM_THM] THEN
  MESON_TAC[RING_POW]);;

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
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_TORSION_PRIMARY_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT; RING_PRIME_IN_CARRIER] THEN
  ASM_MESON_TAC[]);;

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
   (`!r G (e:A->B->B) p s w.
          module r (G,e) /\ p IN ring_carrier r /\
          submodule r (G,e) s /\ submodule r (G,e) w
          ==> !n y. y IN s /\ ~(y IN w) /\ e (ring_pow r p n) y IN w
                    ==> ?y. y IN s /\ ~(y IN w) /\ e p y IN w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC o
      mapfilter (MATCH_MP SUBMODULE_CLOSED)) THEN
    INDUCT_TAC THEN X_GEN_TAC `y:B` THEN REWRITE_TAC[IMP_CONJ; ring_pow] THEN
    MODULE_ASM_SIMP_TAC[RING_POW] THEN REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `(e:A->B->B) (ring_pow r p n) y IN w` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `y:B` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(e:A->B->B) (ring_pow r p n) y` THEN
      ASM_SIMP_TAC[RING_POW]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC o
    mapfilter (MATCH_MP SUBMODULE_CLOSED)) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r /\ (e:A->B->B) c x IN N ==> e c x = group_id G`
  (LABEL_TAC "F1") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (SET_RULE
     `N INTER u = {i:B} ==> !t. t IN N /\ t IN u ==> t = i`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y0:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`; `s:B->bool`;
                 `W:B->bool`] lemma) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `y0:B`]) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?a z. a IN ring_carrier r /\ z IN N /\
          (e:A->B->B) p y = group_mul G (e a x) z`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `ring_pow r p (SUC k) = ring_mul r (ring_pow r p k) (p:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_SYM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((e:A->B->B) (ring_pow r p k) (e a x))
                (e (ring_pow r p k) z) = group_id G`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_pow r p (SUC k)) y` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r p (a:A)` MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_pow r p k:A`; `p:A`; `a:A`]
      INTEGRAL_DOMAIN_DIVIDES_LMUL2) THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r (ring_pow r p k) a) x = group_id G`
    MP_TAC THENL
     [USE_THEN "F1" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `N:B->bool`;
                     `(e:A->B->B) (ring_pow r p k) (e a x)`;
                     `(e:A->B->B) (ring_pow r p k) z`]
        IN_SUBGROUP_MUL_CANCEL) THEN
      MODULE_ASM_SIMP_TAC[SUBMODULE_IMP_SUBGROUP; RING_POW; RING_MUL];
      ASM_SIMP_TAC[RING_POW; RING_MUL]];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2)] THEN
  SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?y'. y' IN s /\ ~(y' IN W) /\ (e:A->B->B) p y' IN N`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `group_mul G (group_inv G ((e:A->B->B) b x)) y` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:B group`; `W:B->bool`;
                     `group_inv G ((e:A->B->B) b x)`; `y:B`]
        IN_SUBGROUP_MUL_CANCEL) THEN
      MODULE_ASM_SIMP_TAC[SUBMODULE_IMP_SUBGROUP; GROUP_INV];
      MODULE_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                          GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B)) (module_span r (G,e) (y' INSERT N)) /\
    module_span r (G,e) (y' INSERT N) SUBSET s /\
    N PSUBSET module_span r (G,e) (y' INSERT N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SET_RULE
       `(y:B) IN s /\ N SUBSET s ==> c INTER (y INSERT N) SUBSET s`];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(y':B) INSERT N`]
        MODULE_SPAN_SUPERSET_GEN) THEN
      MATCH_MP_TAC(SET_RULE
       `!w. N SUBSET c /\ (y:B) IN c /\ N SUBSET w /\ ~(y IN w)
            ==> c INTER (y INSERT N) SUBSET u ==> N PSUBSET u`) THEN
      EXISTS_TAC `W:B->bool` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) (y' INSERT N) INTER
    module_span r (G,e) {x} = {group_id G}`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC(SET_RULE
   `i IN A /\ i IN B /\ (!t. t IN A /\ t IN B ==> t = i)
    ==> A INTER B = {i:B}`) THEN
  REWRITE_TAC[MODULE_SPAN_0] THEN X_GEN_TAC `t:B` THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT_SUBMODULE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E1")))))
   (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  USE_THEN "F1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_divides r p (d:A)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d':A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2 o
     GEN_REWRITE_RULE I [ring_divides]) THEN
    SUBGOAL_THEN `ring_mul r p d' = ring_mul r d' (p:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y':B) IN W` (fun th -> ASM_MESON_TAC[th]) THEN
  SUBGOAL_THEN `ring_coprime r (p:A,d)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_IRREDUCIBLE_COPRIME_EQ; PID_IRREDUCIBLE_EQ_PRIME];
    ASM_SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ASSUME `(N:B->bool) SUBSET W`) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) d y' IN W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `W:B->bool`; `(e:A->B->B) d y'`; `w:B`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    USE_THEN "E1" (SUBST1_TAC o SYM) THEN
    MODULE_ASM_SIMP_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_add r (ring_mul r u p) (ring_mul r v d)) y' IN W`
  MP_TAC THENL
   [MODULE_ASM_SIMP_TAC[RING_MUL];
    SUBGOAL_THEN
     `ring_add r (ring_mul r u p) (ring_mul r v d) = ring_1 r:A`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]]]);;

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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "char") THEN
  SUBGOAL_THEN
   `!z. z IN g
        ==> ?a w. a IN ring_carrier r /\ w IN N /\
                  z = group_mul G ((e:A->B->B) a x) w`
  MP_TAC THENL
   [USE_THEN "char" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `x INSERT (g:B->bool)`] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `az:B->A` (X_CHOOSE_TAC `wz:B->B`) o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `IMAGE (wz:B->B) g` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
  SUBGOAL_THEN `IMAGE (wz:B->B) g SUBSET N` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) (IMAGE (wz:B->B) g) SUBSET N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT IMAGE (wz:B->B) g)`
  MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s. (w:B) IN s /\ s SUBSET t ==> w IN t`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) (x INSERT g)` THEN
    CONJ_TAC THENL
     [USE_THEN "char" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `w:B`] THEN
      MODULE_ASM_SIMP_TAC[RING_0; GROUP_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC(SET_RULE
     `x IN t /\ (!z. z IN g ==> z IN t)
      ==> c INTER ((x:B) INSERT g) SUBSET t`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_INC THEN ASM SET_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC] THEN
    ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`(az:B->A) z`; `(wz:B->B) z`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_INC THEN ASM SET_TAC[];
    ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `v:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G /\ (v:B) IN N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ASM SET_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) b x = group_id G` SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL [`G:B group`; `N:B->bool`; `(e:A->B->B) b x`; `v:B`]
      IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_LID]]);;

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
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN X_GEN_TAC `g:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `!z:B. z IN g ==> z = group_id G` THENL
   [REMOVE_THEN "IH" (K ALL_TAC) THEN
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
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (is_neg o concl)) THEN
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
  REMOVE_THEN "IH" (MP_TAC o SPEC `CARD(h:B->bool)`) THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`g DELETE (x:B)`; `g:B->bool`] CARD_PSUBSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `h:B->bool`)] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS]; ASM SET_TAC[]];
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
(* non-associate primes (PID_TORSION_PRIMARY_INTERNAL above), and so of      *)
(* finitely many cyclic submodules r x_j with annihilators (p_j^(k_j)),      *)
(* k_j >= 1, when the cyclic summands of all the components are put into one *)
(* family indexed by 1..m (PID_TORSION_CYCLIC_INTERNAL).                     *)
(* ------------------------------------------------------------------------- *)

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
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_TORSION_PRIMARY_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = module_primary_component r (G,(e:A->B->B))` THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "EP") (LABEL_TAC "UP")))))) THEN
  SUBGOAL_THEN
   `!q:A. q IN P
          ==> submodule r (G,(e:A->B->B)) (c q) /\
              c q SUBSET module_torsion r (G,e)`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_prime r (q:A)` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[ring_prime] THEN STRIP_TAC] THEN
    EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT; SUBSET; IN_ELIM_THM;
                 module_primary_component; MODULE_TORSION_INTEGRAL_DOMAIN] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_pow r (q:A) n` THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ?mm (xx:num->B) dd.
        q IN P
        ==> (!i. 1 <= i /\ i <= mm
                 ==> xx i IN c q /\ 1 <= dd i /\
                     !a. a IN ring_carrier r
                         ==> ((e:A->B->B) a (xx i) = group_id G <=>
                              ring_divides r (ring_pow r q (dd i)) a)) /\
            (!z. z IN c q
                 ==> ?y. (!i. 1 <= i /\ i <= mm
                              ==> y i IN module_span r (G,e) {xx i}) /\
                         group_sum G (1..mm) y = z) /\
            (!y. (!i. 1 <= i /\ i <= mm
                      ==> y i IN module_span r (G,e) {xx i}) /\
                 (?i. 1 <= i /\ i <= mm /\ ~(y i = group_id G))
                 ==> ~(group_sum G (1..mm) y = group_id G))`
  MP_TAC THENL
   [X_GEN_TAC `q:A` THEN ASM_CASES_TAC `(q:A) IN P` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `(c:A->B->bool) q`]
      FINITELY_GENERATED_MODULE_SUBMODULE) THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `q:A`]
      PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`CARD(g:B->bool)`; `g:B->bool`]) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS];
      EXPAND_TAC "c" THEN
      SIMP_TAC[module_primary_component; IN_ELIM_THM]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`mm:A->num`; `xx:A->num->B`; `dd:A->num->num`] THEN
  DISCH_THEN(LABEL_TAC "dec") THEN
  ABBREV_TAC `S = {q:A,i:num | q IN P /\ i IN 1..mm q}` THEN
  SUBGOAL_THEN
   `FINITE(S:A#num->bool) /\
    !z. z IN S <=> FST z IN P /\ 1 <= SND z /\ SND z <= mm(FST z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1..CARD(S:A#num->bool)`; `S:A#num->bool`]
    CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG;
                  LEFT_IMP_EXISTS_THM] THEN
  ABBREV_TAC `m = CARD(S:A#num->bool)` THEN
  MAP_EVERY X_GEN_TAC [`f:num->A#num`; `g:A#num->num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f") (LABEL_TAC "g")) THEN
  SUBGOAL_THEN
   `!z:A->num->B.
        (!q i. q IN P /\ 1 <= i /\ i <= mm q ==> z q i IN group_carrier G)
        ==> group_sum G P (\q. group_sum G (1..mm q) (z q)) =
            group_sum G (1..m) (\j. z (FST((f:num->A#num) j)) (SND(f j)))`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `P:A->bool`; `\q:A. 1..mm q`;
                   `z:A->num->B`] ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `S = IMAGE (f:num->A#num) (1..m)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; o_DEF; LAMBDA_PAIR] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\j. (xx:A->num->B) (FST((f:num->A#num) j)) (SND(f j))`;
    `\j. FST((f:num->A#num) j)`;
    `\j. (dd:A->num->num) (FST((f:num->A#num) j)) (SND(f j))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "dec" (MP_TAC o SPEC `FST((f:num->A#num) j)`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `SND((f:num->A#num) j)` o CONJUNCT1) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "sub" (MP_TAC o SPEC `FST((f:num->A#num) j)`) THEN
    ASM_SIMP_TAC[] THEN SET_TAC[];
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    REMOVE_THEN "EP" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A->B` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN
     `!q. ?zq. q IN P
               ==> (!i. 1 <= i /\ i <= mm q
                        ==> zq i IN
                            module_span r (G,(e:A->B->B))
                              {(xx:A->num->B) q i}) /\
                   group_sum G (1..mm q) zq = (y:A->B) q`
    MP_TAC THENL
     [X_GEN_TAC `q:A` THEN ASM_CASES_TAC `(q:A) IN P` THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "dec" (MP_TAC o SPEC `q:A`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `z:A->num->B`)] THEN
    EXISTS_TAC `\j. (z:A->num->B) (FST((f:num->A#num) j)) (SND(f j))` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "sum" (MP_TAC o SPEC `z:A->num->B`) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:num->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w")
     (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!q i. q IN P /\ 1 <= i /\ i <= mm q
            ==> (w:num->B) ((g:A#num->num) (q,i)) IN
                module_span r (G,(e:A->B->B)) {(xx:A->num->B) q i} /\
                w (g (q,i)) IN c q`
    (LABEL_TAC "z") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(x:B) IN s /\ s SUBSET t ==> x IN s /\ x IN t`) THEN
      CONJ_TAC THENL
       [REMOVE_THEN "g" (MP_TAC o SPEC `(q:A,i:num)`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REMOVE_THEN "w" (MP_TAC o SPEC `(g:A#num->num) (q,i)`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        REMOVE_THEN "dec" (MP_TAC o SPEC `q:A`) THEN
        REMOVE_THEN "sub" (MP_TAC o SPEC `q:A`) THEN
        ASM_SIMP_TAC[SUBSET; IN_INTER; IN_SING]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G (1..m) (w:num->B) =
      group_sum G P
       (\q. group_sum G (1..mm q) (\i. w ((g:A#num->num) (q,i))))`
    SUBST1_TAC THENL
     [REMOVE_THEN "sum" (MP_TAC o SPEC
       `\q i. (w:num->B) ((g:A#num->num) (q,i))`) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_NUMSEG];
      REMOVE_THEN "UP" MATCH_MP_TAC THEN REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:A` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      ASM_SIMP_TAC[IN_NUMSEG] THEN ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    USE_THEN "f" (MP_TAC o SPEC `j0:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `FST((f:num->A#num) j0)` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "dec" (MP_TAC o SPEC `FST((f:num->A#num) j0)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `SND((f:num->A#num) j0)` THEN
    ASM_REWRITE_TAC[PAIR]]);;

(* ------------------------------------------------------------------------- *)
(* The structure theorem for finitely generated modules over a PID, in       *)
(* elementary-divisor form: M is finitely generated exactly if it is         *)
(* isomorphic to r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) with the p_j prime    *)
(* and the k_j >= 1; a finitely generated torsion module is isomorphic to    *)
(* r/(p_1^k_1) x ... x r/(p_m^k_m) alone                                     *)
(* (PID_TORSION_MODULE_STRUCTURE_THEOREM). For the integers and zmodule G    *)
(* this is the structure of the finitely generated abelian groups            *)
(* (FINITELY_GENERATED_ABELIAN_GROUP_STRUCTURE_ZMODULE).                     *)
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
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_FINITE_GENERATION o
      CONJUNCT2) THEN
    MATCH_MP_TAC FINITELY_GENERATED_PROD_MODULE THEN
    SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG;
             MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC FINITELY_GENERATED_SUM_MODULE THEN
    SIMP_TAC[FINITE_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
             FINITELY_GENERATED_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_ISOMORPHIC_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) (module_torsion r (G,e))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module r
     (subgroup_generated G (module_torsion r (G,e)),(e:A->B->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING];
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

let PID_TORSION_MODULE_STRUCTURE_THEOREM = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = group_carrier G
        ==> ?m p k.
              (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
              isomorphic_module r
               ((G,e),
                sum_module (1..m)
                 (\j. quotient_module (ring_module r)
                       (ideal_generated r {ring_pow r (p j) (k j)})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PID_MODULE_STRUCTURE_THEOREM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`; `p:num->A`; `k:num->num`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `p:num->A`; `k:num->num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`;
    `sum_module (1..m)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {ring_pow r ((p:num->A) j) (k j)}))`]
   MODULE_TORSION_ISOMORPHIC_PROD_FREE_MODULE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED; PID_IMP_INTEGRAL_DOMAIN;
               INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]);;

let FINITELY_GENERATED_ABELIAN_GROUP_STRUCTURE_ZMODULE = prove
 (`!G:A group.
        abelian_group G
        ==> (finitely_generated_group G <=>
             ?n m p k.
               (!j:num. 1 <= j /\ j <= m
                        ==> ring_prime integer_ring (p j) /\ 1 <= k j) /\
               isomorphic_module integer_ring
                (zmodule G,
                 prod_module (free_module integer_ring (1..n))
                  (sum_module (1..m)
                    (\j. quotient_module (ring_module integer_ring)
                          (ideal_generated integer_ring
                            {ring_pow integer_ring (p j) (k j)})))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:A group`; `\n (x:A). group_zpow G x n`]
    PID_MODULE_STRUCTURE_THEOREM) THEN
  ASM_REWRITE_TAC[GSYM zmodule; PID_INTEGER_RING; MODULE_ZMODULE;
                  FINITELY_GENERATED_MODULE_ZMODULE]);;

(* ------------------------------------------------------------------------- *)
(* The rank of the free part. Over an integral domain r, if                  *)
(* r^n x r/(d_1) x ... x r/(d_s) and r^n' x r/(d'_1) x ... x r/(d'_s') with  *)
(* nonzero d_j and d'_j are isomorphic, then n = n'                          *)
(* (PID_INVARIANT_RANK_UNIQUE): the sums of the cyclic modules are torsion   *)
(* modules, and a module determines the rank of its free part                *)
(* (MODULE_FREE_RANK_UNIQUE in Algebra/vectorspaces.ml). In particular n is  *)
(* determined by a module that is isomorphic to                              *)
(* r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) with primes p_j                     *)
(* (PID_MODULE_RANK_UNIQUE).                                                 *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_RANK_UNIQUE = prove
 (`!(r:A ring) n s (d:num->A) n' s' (d':num->A).
        integral_domain r /\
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
        ==> n = n'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(prod_module (free_module r (1..n))
          (sum_module (1..s)
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {(d:num->A) j}))))`;
    `SND(prod_module (free_module r (1..n))
          (sum_module (1..s)
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {(d:num->A) j}))))`;
    `1..n`; `1..n'`;
    `sum_module (1..s)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d:num->A) j}))`;
    `sum_module (1..s')
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d':num->A) j}))`]
   MODULE_FREE_RANK_UNIQUE) THEN
  REWRITE_TAC[PAIR; FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; ISOMORPHIC_MODULE_REFL;
               MODULE_PROD_MODULE; MODULE_FREE_MODULE; MODULE_SUM_MODULE;
               MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_TORSION_SUM_MODULE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED; MODULE_TORSION_QUOTIENT_RING;
               INTEGRAL_DOMAIN_REGULAR]);;

let PID_MODULE_RANK_UNIQUE = prove
 (`!r G (e:A->B->B) n m (p:num->A) k n' m' (p':num->A) k'.
        integral_domain r /\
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
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_INVARIANT_RANK_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `m:num`; `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
    `m':num`; `\j. ring_pow r ((p':num->A) j) ((k':num->num) j)`] THEN
  ASM_SIMP_TAC[RING_POW; RING_PRIME_IN_CARRIER; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ring_prime]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ring_prime]; ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_REWRITE_TAC[]);;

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
  ABBREV_TAC
   `D = ring_product r J (\j. ring_pow r ((p:num->A) j) ((k:num->num) j))` THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> ring_divides r (ring_pow r ((p:num->A) j) ((k:num->num) j)) D`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                   `{j:num}`; `J:num->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
    ASM_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `D IN ring_carrier r /\ ~(D = ring_0 r) /\ ~ring_unit r (D:A) /\
    (!c. c IN ring_carrier r /\
         (!j. j IN S ==> ring_divides r
                          (ring_pow r ((p:num->A) j) ((k:num->num) j)) c)
         ==> ring_divides r D c) /\
    (!j. j IN S ==> ring_divides r (ring_pow r (p j) (k j)) D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
      ASM_SIMP_TAC[RING_UNIT_PRODUCT; NOT_FORALL_THM; NOT_IMP] THEN
      MP_TAC(ISPEC `J:num->bool` MEMBER_NOT_EMPTY) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_POW_EQ; ARITH_RULE `1 <= n ==> ~(n:num = 0)`];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                     `J:num->bool`; `c:A`] RING_COPRIME_PRODUCT_DIVIDES) THEN
      ASM_SIMP_TAC[PID_IMP_UFD];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "Jcover"
       (MP_TAC o C MP (ASSUME `(j:num) IN S`) o SPEC `j:num`) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      TRANS_TAC RING_DIVIDES_TRANS
       `ring_pow r ((p:num->A) i) ((k:num->num) i)` THEN
      ASM_SIMP_TAC[] THEN
      TRANS_TAC RING_DIVIDES_TRANS
       `ring_pow r ((p:num->A) i) ((k:num->num) j)` THEN
      ASM_SIMP_TAC[RING_DIVIDES_POW_LE; RING_DIVIDES_POW_POW;
                   RING_DIVIDES_ASSOCIATES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                 `J:num->bool`] ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT) THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN DISCH_TAC THEN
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
(* d_1 | d_2 | ... | d_s nonzero non-units, and a finitely generated torsion *)
(* module is isomorphic to r/(d_1) x ... x r/(d_s) alone                     *)
(* (PID_TORSION_MODULE_STRUCTURE_THEOREM_INVARIANT).                         *)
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
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_FINITE_GENERATION o
      CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC FINITELY_GENERATED_PROD_MODULE THEN
    SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG;
             MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC FINITELY_GENERATED_SUM_MODULE THEN
    SIMP_TAC[FINITE_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
             FINITELY_GENERATED_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED]] THEN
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

let PID_TORSION_MODULE_STRUCTURE_THEOREM_INVARIANT = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = group_carrier G
        ==> ?s d.
              (!i. 1 <= i /\ i <= s
                   ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                       ~ring_unit r (d i)) /\
              (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
              isomorphic_module r
               ((G,e),
                sum_module (1..s)
                 (\i. quotient_module (ring_module r)
                       (ideal_generated r {d i})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PID_MODULE_STRUCTURE_THEOREM_INVARIANT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `s:num`; `d:num->A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`s:num`; `d:num->A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`;
    `sum_module (1..s)
      (\i. quotient_module (ring_module r)
            (ideal_generated r {(d:num->A) i}))`]
   MODULE_TORSION_ISOMORPHIC_PROD_FREE_MODULE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED; PID_IMP_INTEGRAL_DOMAIN;
               INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Counting cyclic summands. Let a sum N of cyclic modules r/(d'_j) over a   *)
(* PID be spanned by elements y_j with d_j y_j = 0; an epimorphic image of   *)
(* the sum of the r/(d_j) is such a module. Then for every prime q and every *)
(* n >= 1 at most as many d'_j as d_j are divisible by q^n                   *)
(* (PID_CYCLIC_SUM_SPAN_COUNT_LE, PID_CYCLIC_SUM_COUNT_LE): N maps onto the  *)
(* vector space over r/(q) with one coordinate for each d'_j that q^n        *)
(* divides, and y_j goes to zero there unless q^n divides d_j. The d_j may   *)
(* be zero or units, and r^n is a sum of n modules r/(0)                     *)
(* (ISOMORPHIC_PROD_FREE_MODULE_CYCLIC_SUM). So the number of the j with     *)
(* q^(i+1) dividing d_j is an isomorphism invariant of                       *)
(* r^n x r/(d_1) x ... x r/(d_s) with nonzero d_j                            *)
(* (PID_INVARIANT_LAYER_COUNTS), from which the uniqueness theorems below    *)
(* are proved.                                                               *)
(* ------------------------------------------------------------------------- *)

let PID_CYCLIC_SUM_SPAN_COUNT_LE = prove
 (`!(r:A ring) q n k (d:K->A) k' (d':L->A) N (y:K->L->A->bool).
        PID r /\ ring_prime r q /\ ~(n = 0) /\ FINITE k /\ FINITE k' /\
        (!j. j IN k ==> d j IN ring_carrier r) /\
        (!j. j IN k' ==> d' j IN ring_carrier r) /\
        sum_module k'
         (\j. quotient_module (ring_module r) (ideal_generated r {d' j})) =
        N /\
        module_span r N (IMAGE y k) = group_carrier(FST N) /\
        (!j. j IN k
             ==> y j IN group_carrier(FST N) /\
                 SND N (d j) (y j) = group_id(FST N))
        ==> CARD {j | j IN k' /\ ring_divides r (ring_pow r q n) (d' j)} <=
            CARD {j | j IN k /\ ring_divides r (ring_pow r q n) (d j)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "y")) THEN
  ABBREV_TAC `Iq = ideal_generated r {q:A}` THEN
  SUBGOAL_THEN `ring_ideal r (Iq:A->bool) /\ field(quotient_ring r Iq)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Iq" THEN
    SIMP_TAC[FIELD_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL;
                  PID_IRREDUCIBLE_EQ_PRIME];
    ALL_TAC] THEN
  ABBREV_TAC `ff = quotient_ring r (Iq:A->bool)` THEN
  ABBREV_TAC
   `J = {j | j IN k' /\ ring_divides r (ring_pow r q n) ((d':L->A) j)}` THEN
  SUBGOAL_THEN `FINITE(J:L->bool) /\ !j. j IN J ==> j IN k'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN ring_carrier r
           ==> (ring_coset r Iq a = ring_0 ff <=> ring_divides r q a)) /\
    (!c. c IN ring_carrier ff
         ==> ?a:A. a IN ring_carrier r /\ c = ring_coset r Iq a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_CARRIER; IN_ELIM_THM;
                 RING_COSET_EQ_IDEAL] THEN
    EXPAND_TAC "Iq" THEN
    ASM_MESON_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_PRIME_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r q (ring_pow r q n:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `q:A`; `1`; `n:num`] RING_DIVIDES_POW_LE) THEN
    ASM_SIMP_TAC[RING_POW_1; RING_PRIME_IN_CARRIER; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?g. j IN J
            ==> module_homomorphism r
                 (quotient_module (ring_module r)
                   (ideal_generated r {(d':L->A) j}),
                  restrict_scalars (ring_coset r Iq) (ring_module ff)) g /\
                !a. a IN ring_carrier r
                    ==> g(right_coset (ring_additive_group r)
                           (ideal_generated r {d' j}) a) = ring_coset r Iq a`
  MP_TAC THENL
   [X_GEN_TAC `j:L` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
      `ideal_generated r {(d':L->A) j}`;
      `ring_additive_group(ff:(A->bool)ring)`;
      `\a:A. ring_mul ff (ring_coset r Iq a)`;
      `ring_coset r (Iq:A->bool)`] QUOTIENT_MODULE_UNIVERSAL) THEN
    REWRITE_TAC[restrict_scalars; ring_module; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_module; MODULE_HOMOMORPHISM_PAIR] THEN
      SUBGOAL_THEN `ring_homomorphism (r,ff) (ring_coset r (Iq:A->bool))`
      MP_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
      SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[ring_homomorphism; RING_ADDITIVE_GROUP];
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `a:A` THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:L->(A->bool)->A->bool`)] THEN
  SUBGOAL_THEN
   `N = product_module k'
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d':L->A) j}))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUM_MODULE_EQ_PRODUCT_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `h = \x:L->A->bool.
          RESTRICTION J (\j. (g:L->(A->bool)->A->bool) j (x j))` THEN
  SUBGOAL_THEN
   `restrict_scalars (ring_coset r Iq) (free_module ff J) =
    product_module (J:L->bool)
     (\j. restrict_scalars (ring_coset r (Iq:A->bool)) (ring_module ff))`
  ASSUME_TAC THENL
   [REWRITE_TAC[free_module; RESTRICT_SCALARS_SUM_MODULE] THEN
    ASM_SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (N:(L->A->bool)group#(A->(L->A->bool)->(L->A->bool)),
      restrict_scalars (ring_coset r (Iq:A->bool))
                       (free_module ff (J:L->bool))) h`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "h" THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
    X_GEN_TAC `j:L` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `quotient_module (ring_module r)
                 (ideal_generated r {(d':L->A) j})` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `k':L->bool`;
      `\j. quotient_module (ring_module r)
            (ideal_generated r {(d':L->A) j})`]
     MODULE_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `module_span ff (free_module ff J)
      (IMAGE (h:(L->A->bool)->L->A->bool) (IMAGE (y:K->L->A->bool) k)) =
    group_carrier(FST(free_module ff J))`
  (LABEL_TAC "span") THENL
   [SUBGOAL_THEN `ring_epimorphism (r,ff) (ring_coset r (Iq:A->bool))`
    (fun th -> REWRITE_TAC[GSYM(MATCH_MP MODULE_SPAN_RESTRICT_SCALARS th)])
    THENL [ASM_MESON_TAC[RING_EPIMORPHISM_RING_COSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:(L->A->bool)group#(A->(L->A->bool)->(L->A->bool))`;
      `restrict_scalars (ring_coset r (Iq:A->bool))
                        (free_module ff (J:L->bool))`;
      `h:(L->A->bool)->L->A->bool`; `IMAGE (y:K->L->A->bool) k`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
      ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FREE_MODULE; IN_ELIM_THM] THEN
    X_GEN_TAC `v:L->A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. ?a:A. a IN ring_carrier r /\
                (j IN J ==> (v:L->A->bool) j = ring_coset r Iq a)`
    MP_TAC THENL [ASM_MESON_TAC[RING_0]; ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:L->A` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION k' (\j. right_coset (ring_additive_group r)
                          (ideal_generated r {(d':L->A) j}) (b j))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "h" THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[IN]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[PRODUCT_MODULE; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[QUOTIENT_RING_MODULE_CLAUSES; RING_IDEAL_IDEAL_GENERATED] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN k /\ ~(ring_divides r (ring_pow r q n) ((d:K->A) j))
        ==> (h:(L->A->bool)->L->A->bool) (y j) =
            group_id(FST(free_module ff J))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:K` THEN STRIP_TAC THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[FREE_MODULE; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?b:A. b IN ring_carrier r /\
            (y:K->L->A->bool) j i =
            right_coset (ring_additive_group r)
                        (ideal_generated r {(d':L->A) i}) b /\
            ring_divides r (d' i) (ring_mul r (d j) b)`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "y" (MP_TAC o SPEC `j:K`) THEN
      ASM_REWRITE_TAC[PRODUCT_MODULE] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `i:L` (CONJUNCT2 th)) THEN
                           MP_TAC(SPEC `i:L` (CONJUNCT2(CONJUNCT1 th)))) THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {(d':L->A) i}`]
        QUOTIENT_RING_MODULE_CLAUSES) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `b:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_MUL; IN_IDEAL_GENERATED_SING_EQ] THEN
      DISCH_TAC THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `(d:K->A) j`; `b:A`; `ring_pow r q n:A`]
      RING_COPRIME_DIVPROD_RIGHT) THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN
    MATCH_MP_TAC(TAUT `p /\ (~r ==> q) ==> ~(p /\ q) ==> r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(d':L->A) i` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_TAC THEN ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
      MATCH_MP_TAC RING_COPRIME_LPOW THEN
      ASM_SIMP_TAC[PID_IMP_UFD; RING_IRREDUCIBLE_COPRIME_EQ;
                   PID_IRREDUCIBLE_EQ_PRIME; RING_PRIME_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ff:(A->bool)ring`; `free_module (ff:(A->bool)ring) (J:L->bool)`;
    `IMAGE (\j. (h:(L->A->bool)->L->A->bool) (y(j:K)))
           {j | j IN k /\ ring_divides r (ring_pow r q n) ((d:K->A) j)}`]
   (MODULE_VAR_RULE MODULE_SPANNING_CARD_GE_DIMENSION)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_IMAGE; FINITE_RESTRICT;
               MODULE_DIMENSION_FREE_MODULE; FIELD_IMP_NONTRIVIAL_RING] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL [REWRITE_TAC[MODULE_SPAN_SUBSET_GEN]; ALL_TAC] THEN
    USE_THEN "span" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    SIMP_TAC[MODULE_VAR_RULE SUBMODULE_MODULE_SPAN; MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    ASM_CASES_TAC `ring_divides r (ring_pow r q n) ((d:K->A) j)` THENL
     [MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[MODULE_VAR_RULE MODULE_SPAN_0]];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] LE_TRANS)) THEN
    MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT]]);;

let PID_CYCLIC_SUM_COUNT_LE = prove
 (`!(r:A ring) q n k (d:K->A) k' (d':L->A) f.
        PID r /\ ring_prime r q /\ ~(n = 0) /\ FINITE k /\ FINITE k' /\
        (!j. j IN k ==> d j IN ring_carrier r) /\
        (!j. j IN k' ==> d' j IN ring_carrier r) /\
        module_epimorphism r
         (sum_module k
           (\j. quotient_module (ring_module r) (ideal_generated r {d j})),
          sum_module k'
           (\j. quotient_module (ring_module r) (ideal_generated r {d' j}))) f
        ==> CARD {j | j IN k' /\ ring_divides r (ring_pow r q n) (d' j)} <=
            CARD {j | j IN k /\ ring_divides r (ring_pow r q n) (d j)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_CYCLIC_SUM_SPAN_COUNT_LE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `p = \c:K->A. RESTRICTION k
         (\j. right_coset (ring_additive_group r)
                          (ideal_generated r {(d:K->A) j}) (c j))` THEN
  SUBGOAL_THEN
   `module_epimorphism r
     (free_module (r:A ring) (k:K->bool),
      sum_module k
       (\j. quotient_module (ring_module r) (ideal_generated r {d j}))) p`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[free_module; SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    EXPAND_TAC "p" THEN MATCH_MP_TAC MODULE_EPIMORPHISM_PRODUCT_MODULE_MAP THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_module; ETA_AX] THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = sum_module k'
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d':L->A) j}))` THEN
  SUBGOAL_THEN
   `module_epimorphism r
     (free_module (r:A ring) (k:K->bool),
      N:(L->A->bool)group#(A->(L->A->bool)->(L->A->bool)))
     ((f:(K->A->bool)->L->A->bool) o (p:(K->A)->K->A->bool))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_EPIMORPHISM_COMPOSE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`N:(L->A->bool)group#(A->(L->A->bool)->(L->A->bool))`;
    `\j:K. ((f:(K->A->bool)->L->A->bool) o p)
           (free_module_basis (r:A ring) k j)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE
     `IMAGE (\j:K. (g:(K->A)->(L->A->bool)) (b j)) k =
      IMAGE g (IMAGE b k)`;
                ETA_AX] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
      `N:(L->A->bool)group#(A->(L->A->bool)->(L->A->bool))`;
      `(f:(K->A->bool)->L->A->bool) o (p:(K->A)->K->A->bool)`;
      `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_SPAN_FREE_MODULE_BASIS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER;
                  FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `((f:(K->A->bool)->L->A->bool) o (p:(K->A)->K->A->bool))
    (SND(free_module (r:A ring) k) (d j) (free_module_basis r k j))` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[module_homomorphism; FREE_MODULE_BASIS_IN_FREE_MODULE];
    REWRITE_TAC[o_THM]] THEN
  TRANS_TAC EQ_TRANS
   `(f:(K->A->bool)->L->A->bool)
    (group_id(FST(sum_module k
       (\j. quotient_module (ring_module r)
             (ideal_generated r {(d:K->A) j})))))` THEN
  CONJ_TAC THENL [AP_TERM_TAC; ASM_REWRITE_TAC[]] THEN
  EXPAND_TAC "p" THEN
  REWRITE_TAC[SUM_MODULE; FREE_MODULE; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; free_module_basis] THEN
  SIMP_TAC[QUOTIENT_RING_MODULE_CLAUSES; RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN
   `ring_mul r (d j) (if i:K = j then ring_1 r else ring_0 r:A) IN
    ideal_generated r {(d:K->A) i} /\
    ring_mul r (d j) (if i:K = j then ring_1 r else ring_0 r:A) IN
    ring_carrier r`
  MP_TAC THENL
   [COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_0;
                 IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED;
                 IN_IDEAL_GENERATED_SELF];
    SIMP_TAC[QUOTIENT_RING_MODULE_CLAUSES; RING_IDEAL_IDEAL_GENERATED]]);;

let PID_CYCLIC_SUM_COUNT_EQ = prove
 (`!(r:A ring) q n k (d:K->A) k' (d':L->A).
        PID r /\ ring_prime r q /\ ~(n = 0) /\ FINITE k /\ FINITE k' /\
        (!j. j IN k ==> d j IN ring_carrier r) /\
        (!j. j IN k' ==> d' j IN ring_carrier r) /\
        isomorphic_module r
         (sum_module k
           (\j. quotient_module (ring_module r) (ideal_generated r {d j})),
          sum_module k'
           (\j. quotient_module (ring_module r) (ideal_generated r {d' j})))
        ==> CARD {j | j IN k /\ ring_divides r (ring_pow r q n) (d j)} =
            CARD {j | j IN k' /\ ring_divides r (ring_pow r q n) (d' j)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC PID_CYCLIC_SUM_COUNT_LE THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[isomorphic_module; ISOMORPHIC_MODULE_SYM;
                MODULE_ISOMORPHISM_IMP_EPIMORPHISM]);;

let ISOMORPHIC_PROD_FREE_MODULE_CYCLIC_SUM = prove
 (`!(r:A ring) n s (d:num->A).
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r) (ideal_generated r {d j}))),
          sum_module (1..s+n)
           (\j. quotient_module (ring_module r)
                 (ideal_generated r {if j <= s then d j else ring_0 r})))`,
  REPEAT GEN_TAC THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..s)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {(d:num->A) j})))
     (free_module (r:A ring) (1..n))` THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_PROD_MODULE_SYM] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..s)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {if j <= s then (d:num->A) j else ring_0 r})))
     (sum_module (s+1..s+n)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {if j <= s then (d:num->A) j
                                 else ring_0 r})))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
    REWRITE_TAC[free_module] THEN
    CONJ_TAC THEN MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THENL
     [MAP_EVERY EXISTS_TAC [`\i:num. i`; `\i:num. i`];
      MAP_EVERY EXISTS_TAC [`\i:num. s + i`; `\i:num. i - s`]] THEN
    SIMP_TAC[IN_NUMSEG; ISOMORPHIC_MODULE_REFL; MODULE_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED] THEN
    SIMP_TAC[ARITH_RULE `1 <= i ==> ~(s + i <= s)`] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[IDEAL_GENERATED_0] THEN
      ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`]
        ISOMORPHIC_QUOTIENT_MODULE_TRIVIAL) THEN
      REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE]];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    SIMP_TAC[NUMSEG_ADD_SPLIT; ARITH_RULE `1 <= s + 1`] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN
    REWRITE_TAC[DISJOINT_NUMSEG] THEN ARITH_TAC]);;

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
  SUBGOAL_THEN `n:num = n'` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC PID_INVARIANT_RANK_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:num`; `d:num->A`; `s':num`; `d':num->A`] THEN
    ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (e:num->A).
        CARD {j | j IN 1..t+n' /\
                  ring_divides r (ring_pow r q (i + 1))
                                 (if j <= t then e j else ring_0 r)} =
        CARD {j | j IN 1..t /\ ring_divides r (ring_pow r q (i + 1)) (e j)} +
        n'`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:num`; `e:num->A`] THEN
    TRANS_TAC EQ_TRANS
     `CARD({j | j IN 1..t /\
                ring_divides r (ring_pow r q (i + 1)) ((e:num->A) j)} UNION
           (t+1..t+n'))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION;
                                   IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_DIVIDES_0; RING_POW; RING_PRIME_IN_CARRIER] THEN
      ASM_CASES_TAC
       `ring_divides r (ring_pow r q (i + 1)) ((e:num->A) j)` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
      SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; CARD_NUMSEG] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_NUMSEG;
                    NOT_IN_EMPTY] THEN
        REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:A`; `i + 1`; `1..s+n'`;
    `\j. if j <= s then (d:num->A) j else ring_0 r`; `1..s'+n'`;
    `\j. if j <= s' then (d':num->A) j else ring_0 r`]
   PID_CYCLIC_SUM_COUNT_EQ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; EQ_ADD_RCANCEL;
                  ARITH_RULE `~(i + 1 = 0)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT(CONJ_TAC THENL [ASM_MESON_TAC[RING_0]; ALL_TAC]) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (free_module (r:A ring) (1..n'))
     (sum_module (1..s)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {(d:num->A) j})))` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    REWRITE_TAC[ISOMORPHIC_PROD_FREE_MODULE_CYCLIC_SUM];
    ISOMORPHIC_MODULE_TRANS_TAC
     `prod_module (free_module (r:A ring) (1..n'))
       (sum_module (1..s')
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d':num->A) j})))` THEN
    ASM_REWRITE_TAC[ISOMORPHIC_PROD_FREE_MODULE_CYCLIC_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the elementary divisors. For d_j = p_j^k_j the power        *)
(* q^(i+1) divides d_j exactly when p_j is associate to q and i < k_j. So if *)
(* two products r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) with primes p_j and    *)
(* k_j >= 1 are isomorphic, the number of the j with p_j associate to q and  *)
(* k_j = h is the same in both, for every prime q and every h                *)
(* (PID_ELEMENTARY_DIVISORS_UNIQUE); for a module that is isomorphic to      *)
(* both, also the ranks n agree (PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE).     *)
(* ------------------------------------------------------------------------- *)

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
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!i. CARD {j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
                  i < (k:num->num) j} =
        CARD {j | j IN 1..m' /\ ring_associates r ((p':num->A) j) q /\
                  i < (k':num->num) j}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`; `m:num`;
                   `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                   `n':num`; `m':num`;
                   `\j. ring_pow r ((p':num->A) j) ((k':num->num) j)`;
                   `q:A`; `i:num`] PID_INVARIANT_LAYER_COUNTS) THEN
    ASM_SIMP_TAC[RING_POW; RING_PRIME_IN_CARRIER;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ring_prime]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_PRIME_POW_DIVIDES_PRIME_POW;
                  ARITH_RULE `~(i + 1 = 0) /\ (i + 1 <= k <=> i < k)`];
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
    ASM_MESON_TAC[ARITH_RULE `~(1 <= 0)`];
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
    ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN];
    MATCH_MP_TAC PID_ELEMENTARY_DIVISORS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `n':num`] THEN ASM_REWRITE_TAC[] THEN
    ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the invariant factors: two products                         *)
(* r^n x r/(d_1) x ... x r/(d_s) with d_1 | ... | d_s nonzero non-units are  *)
(* isomorphic exactly when they have the same rank n and the same number s   *)
(* of cyclic factors, and corresponding d_i are associates                   *)
(* (PID_INVARIANT_FACTORS_UNIQUE); so the three are determined by a module   *)
(* that is isomorphic to such a product                                      *)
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
        (!i. 1 <= i /\ i < s' ==> ring_divides r (d' i) (d'(i + 1)))
        ==> (isomorphic_module r
              (prod_module (free_module r (1..n))
                (sum_module (1..s)
                  (\j. quotient_module (ring_module r)
                        (ideal_generated r {d j}))),
               prod_module (free_module r (1..n'))
                (sum_module (1..s')
                  (\j. quotient_module (ring_module r)
                        (ideal_generated r {d' j})))) <=>
             n = n' /\ s = s' /\
             !i. 1 <= i /\ i <= s ==> ring_associates r (d i) (d' i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC PID_INVARIANT_RANK_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `s:num`; `d:num->A`; `s':num`; `d':num->A`] THEN
      ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN];
      ALL_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
      (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\i:num. i`) THEN
    SIMP_TAC[IN_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
             RING_IDEAL_IDEAL_GENERATED] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ideal_generated r {(d:num->A) i} = ideal_generated r {d' i}`
     (fun th -> REWRITE_TAC[th; ISOMORPHIC_MODULE_REFL]) THEN
    ASM_SIMP_TAC[IDEALS_GENERATED_SING_EQ] THEN
    ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN ASM_SIMP_TAC[]] THEN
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
  MP_TAC(SPEC_ALL PID_INVARIANT_FACTORS_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_REWRITE_TAC[]);;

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
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:B->bool`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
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
   [SUBGOAL_THEN
     `module_span r (G,(e:A->B->B)) {x} subgroup_of G /\
      x IN module_span r (G,e) {x}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_SPAN_INC; SING_SUBSET; IN_SING] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN];
      ASM_MESON_TAC[GROUP_SETMUL_INC; SUBMODULE_IMP_SUBGROUP; SUBSET]];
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
   [EXPAND_TAC "nn" THEN
    ASM_MESON_TAC[GROUP_SETMUL_INC; SUBMODULE_IMP_SUBGROUP;
                  SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nn:B->bool) SUBSET
    group_setmul G nn (module_span r (G,(e:A->B->B)) {x:B}) /\
    x IN group_setmul G nn (module_span r (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `module_span r (G,(e:A->B->B)) {x} subgroup_of G /\
      x IN module_span r (G,e) {x}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_SPAN_INC; SING_SUBSET; IN_SING] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN];
      ASM_MESON_TAC[GROUP_SETMUL_INC; SUBMODULE_IMP_SUBGROUP; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `nn:B->bool`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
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
