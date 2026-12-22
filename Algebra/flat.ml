(* ========================================================================= *)
(* Flat modules over a commutative ring.                                     *)
(*                                                                           *)
(*   flat_module r M   <=> for every ideal j of r the multiplication map     *)
(*                         j (x) M -> M, a (x) x |-> a x, is injective       *)
(*                                                                           *)
(* Modules are the pairs M = (G,e) of Algebra/modules.ml and tensor products *)
(* those of Algebra/tensor.ml; the ideal j stands in the statements as the   *)
(* module module_on (ring_module r) j, and a map u (x) 1 as                  *)
(* tensor_module_map r (N',M) (N,M) u (\x. x). The definition speaks of      *)
(* ideals only, so that it has no type variable besides those of r and M.    *)
(*                                                                           *)
(* Main results: a flat module M preserves monomorphisms, that is, u (x) 1   *)
(* is injective for every monomorphism u: N' -> N of r-modules of any types  *)
(* (FLAT_MODULE_TENSOR_MONOMORPHISM); free modules are flat; flat modules    *)
(* are torsion-free, and over a principal ideal domain the torsion-free      *)
(* modules are flat (FLAT_MODULE_PID); a retract of a flat module is flat,   *)
(* and a finite product or a direct sum of modules is flat if and only if    *)
(* each of them is; the base change of a flat module along a ring            *)
(* homomorphism is flat (FLAT_MODULE_BASE_CHANGE).                           *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;

(* ------------------------------------------------------------------------- *)
(* The definition, by the ideal criterion. The multiplication map of j is    *)
(* the map j (x) M -> r (x) M induced by the inclusion of j, followed by the *)
(* isomorphism r (x) M ~= M; so M is flat if and only if the induced maps    *)
(* are injective (FLAT_MODULE_INCLUSION). Flatness is invariant under        *)
(* isomorphism.                                                              *)
(* ------------------------------------------------------------------------- *)

let flat_module = new_definition
 `flat_module (r:A ring) (M:B group#(A->B->B)) <=>
        !j. ring_ideal r j
            ==> module_monomorphism r
                 (tensor_module r (module_on (ring_module r) j,M),M)
                 (tensor_lift r (module_on (ring_module r) j,M) M (SND M))`;;

let FLAT_MODULE_INCLUSION = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !j. ring_ideal r j
                 ==> module_monomorphism r
                      (tensor_module r (module_on (ring_module r) j,M),
                       tensor_module r (ring_module r,M))
                      (tensor_module_map r
                        (module_on (ring_module r) j,M) (ring_module r,M)
                        (\x. x) (\x. x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_module] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_BILINEAR_RING_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M:B group#(A->B->B)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_RING_IDEAL) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  ABBREV_TAC `J = module_on (ring_module r) (j:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `ring_module r:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `\x:A. x`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  ABBREV_TAC
   `t = tensor_module_map r (J:A group#(A->A->A),M:B group#(A->B->B))
                            (ring_module r,M) (\x. x) (\x. x)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_lift r (J,M) M (SND M) z =
            tensor_lift r (ring_module r,M) M (SND M) (t z)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `M:B group#(A->B->B)`;
      `tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M (SND M)`;
      `tensor_lift r (ring_module r,M:B group#(A->B->B)) M (SND M) o
       (t:((A#B->A)->bool)->(A#B->A)->bool)`]
     MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_module r (ring_module r,M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `\x:A. x`)) THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B))))
        ==> (t:((A#B->A)->bool)->(A#B->A)->bool) z IN
            group_carrier(FST(tensor_module r (ring_module r,M)))`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`]
                MODULE_ISOMORPHISM_TENSOR_RING_MODULE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN MESON_TAC[]);;

let ISOMORPHIC_MODULE_FLATNESS = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,M')
        ==> (flat_module r M <=> flat_module r M')`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)).
          module r M /\ isomorphic_module r (M,M') /\ flat_module r M
          ==> flat_module r M'`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module r (M':C group#(A->C->C))` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [isomorphic_module]) THEN
    REWRITE_TAC[module_isomorphism; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:B->C`; `g:C->B`] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM o
      MATCH_MP MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [module_isomorphisms]) THEN
    REWRITE_TAC[flat_module] THEN X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:A->bool` o
      GEN_REWRITE_RULE I [flat_module]) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M':C group#(A->C->C)`]
                  MODULE_BILINEAR_RING_IDEAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M:B group#(A->B->B)`]
                  MODULE_BILINEAR_RING_IDEAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `J = module_on (ring_module r) (j:A->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[FST_RING_MODULE; RING_ADDITIVE_GROUP] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M':C group#(A->C->C)`;
                   `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                   `\x:A. x`; `g:C->B`]
                  MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M':C group#(A->C->C)`;
                   `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                   `\x:A. x`; `g:C->B`] TENSOR_MODULE_MAP_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M':C group#(A->C->C)`;
                   `M':C group#(A->C->C)`; `SND(M':C group#(A->C->C))`]
                  TENSOR_LIFT_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                   `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
                  TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID] THEN
    ABBREV_TAC
     `t = tensor_module_map r (J:A group#(A->A->A),M':C group#(A->C->C))
                              (J,M:B group#(A->B->B)) (\x. x) g` THEN
    STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier(FST(tensor_module r
                   (J:A group#(A->A->A),M':C group#(A->C->C))))
          ==> tensor_lift r (J,M') M' (SND M') z =
              (f:B->C)(tensor_lift r (J,M:B group#(A->B->B)) M (SND M)
                                   (t z))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `J:A group#(A->A->A)`; `M':C group#(A->C->C)`;
        `M':C group#(A->C->C)`;
        `tensor_lift r (J:A group#(A->A->A),M':C group#(A->C->C)) M' (SND M')`;
        `(f:B->C) o
         tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M (SND M) o
         (t:((A#C->A)->bool)->(A#B->A)->bool)`]
       MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `g:C->B`)) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_homomorphism] o
        check (fun th -> rand(concl th) = `f:B->C`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_ALT])) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)) THEN
    MESON_TAC[]) in
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC lemma THEN EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:C`,`:B`; `:B`,`:C`] lemma) THEN
    EXISTS_TAC `M':C group#(A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE; ISOMORPHIC_MODULE_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Free modules are flat: for a module N the map N (x) r^(k) -> N^(k) with   *)
(* x (x) y |-> (y_i x)_i is an isomorphism                                   *)
(* (MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE of Algebra/tensor.ml),  *)
(* and for an ideal N = j the multiplication map j (x) r^(k) -> r^(k) is     *)
(* this isomorphism followed by the inclusion of j^(k).                      *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). flat_module r (free_module r k)`,
  let lemma = prove
   (`!r (k:K->bool) (M:B group#(A->B->B)) N.
          module_homomorphism r (M,N) (\x. x)
          ==> module_homomorphism r (sum_module k (\i. M),sum_module k (\i. N))
                                  (\x. x)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; IMAGE_ID;
                SUBSET] THEN
    REWRITE_TAC[sum_module; FST; SND; SUM_GROUP_CLAUSES; IN_ELIM_THM;
                IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_module; module_on; ring_module] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) j,
         ring_mul (r:A ring))` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
   (REWRITE_RULE[GSYM ring_module]
     (REWRITE_RULE[module_on; ring_module] MODULE_RING_IDEAL))) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `free_module (r:A ring) (k:K->bool)`]
                (REWRITE_RULE[module_on; ring_module]
                   MODULE_BILINEAR_RING_IDEAL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE])) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `SND(free_module (r:A ring) (k:K->bool))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `k:K->bool`]
                MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`; `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. J:A group#(A->A->A))`;
    `\x y. RESTRICTION (k:K->bool)
             (\i. SND (J:A group#(A->A->A)) ((y:K->A) i) (x:A))`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `k:K->bool`]
                MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `J:A group#(A->A->A)`;
                 `ring_module (r:A ring)`]
                lemma) THEN
  ASM_REWRITE_TAC[GSYM free_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r (J:A group#(A->A->A),
                                                free_module (r:A ring)
                                                  (k:K->bool))))
        ==> tensor_lift r (J,free_module r k) (free_module r k)
                        (SND(free_module r k)) z =
            tensor_lift r (J,free_module r k) (sum_module k (\i. J))
                        (\x y. RESTRICTION k (\i. SND J (y i) x)) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `free_module (r:A ring) (k:K->bool)`;
      `free_module (r:A ring) (k:K->bool)`;
      `tensor_lift r (J:A group#(A->A->A),free_module (r:A ring) (k:K->bool))
                   (free_module r k) (SND(free_module r k))`;
      `(\x:K->A. x) o
       tensor_lift r (J:A group#(A->A->A),free_module (r:A ring) (k:K->bool))
                   (sum_module k (\i. J))
                   (\x y. RESTRICTION k (\i. SND J ((y:K->A) i) (x:A)))`]
     MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `sum_module (k:K->bool) (\i. J:A group#(A->A->A))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:K->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) = `\x:A. x` &&
                         can (find_term ((=) `ring_module(r:A ring)`))
                             (concl th))) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> (y:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:K->A) IN
        group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
      SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN
    REWRITE_TAC[SND; FREE_MODULE; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A#(K->A)->A)->bool`; `z':(A#(K->A)->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "RESTRICTION")) c)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_SIMP_TAC[]);;

let FLAT_MODULE_RING_MODULE = prove
 (`!r:A ring. flat_module r (ring_module r)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {one}`;
                 `ring_module(r:A ring)`] ISOMORPHIC_MODULE_FLATNESS) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `one`; `\i:1. ring_module(r:A ring)`]
                ISOMORPHIC_SUM_MODULE_SING) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A flat module over any ring is torsion-free: for a regular element a the  *)
(* map x |-> a (x) x is an isomorphism from M onto (a) (x) M                 *)
(* (MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL of Algebra/tensor.ml), and the *)
(* multiplication map takes a (x) x to a x; so x |-> a x is injective on M.  *)
(* Over a principal ideal domain the torsion-free modules are flat: every    *)
(* ideal is (a) for some a, the multiplication map of (0) is injective since *)
(* (0) (x) M is trivial, and for a nonzero a it is x |-> a x on M ~=         *)
(* (a) (x) M. Over a field every module is flat.                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_IMP_TORSION_FREE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ flat_module r M
        ==> module_torsion r M = {group_id(FST M)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
      SUBMODULE_MODULE_TORSION) THEN
    ASM_REWRITE_TAC[submodule] THEN MESON_TAC[IN_SUBGROUP_ID]] THEN
  REWRITE_TAC[SUBSET; module_torsion; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ideal_generated r {a:A}` o
    GEN_REWRITE_RULE I [flat_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_MONOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_ALT; o_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `module_on (ring_module r) (ideal_generated r {a:A})`;
    `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_RING_IDEAL; MODULE_BILINEAR_RING_IDEAL;
               RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `x:B`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[ISPECL [`r:A ring`; `ring_module (r:A ring)`]
                 CARRIER_MODULE_ON_SUBMODULE;
               SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED;
               IDEAL_GENERATED_INC_GEN; IN_SING]);;

let FLAT_MODULE_PID = prove
 (`!r (M:B group#(A->B->B)).
        PID r /\ module r M
        ==> (flat_module r M <=> module_torsion r M = {group_id(FST M)})`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[FLAT_MODULE_IMP_TORSION_FREE]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[flat_module] THEN X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ ideal_generated r {a} = j`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; principal_ideal]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`;
                 `ideal_generated r {a:A}`] CARRIER_MODULE_ON_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`;
                 `M:B group#(A->B->B)`] MODULE_BILINEAR_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`]
                MODULE_RING_IDEAL) THEN
  ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN
  ABBREV_TAC `J = module_on (ring_module r) (ideal_generated r {a:A})` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `z:(A#B->A)->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:A = ring_0 r` THENL
   [MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`]
      TENSOR_MODULE_TRIVIAL_LEFT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[TRIVIAL_GROUP; IDEAL_GENERATED_0] THEN
      EXISTS_TAC `ring_0 r:A` THEN REFL_TAC;
      REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `M:B group#(A->B->B)`]
                MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; module_isomorphism;
               module_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((A#B->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(b:((A#B->A)->bool)->B) z IN group_carrier(FST(M:B group#(A->B->B))) /\
    (a:A) IN ideal_generated r {a}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:((A#B->A)->bool)->B) z IN module_torsion r (M:B group#(A->B->B))`
  MP_TAC THENL
   [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `(b:((A#B->A)->bool)->B) z`]) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(A#B->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[PURE_TENSOR_ZERO_GEN]]);;

let FLAT_MODULE_FIELD = prove
 (`!r (M:B group#(A->B->B)). field r /\ module r M ==> flat_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module_torsion r (G:B group,e:A->B->B) = {group_id G}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING;
                MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN
                 (ASSUME `integral_domain (r:A ring)`)] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `a:A`; `x:B`]
        MODULE_SMUL_UNIT_EQ_ID) THEN
      ASM_SIMP_TAC[FIELD_UNIT; FST; SND];
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
      ASM_SIMP_TAC[RING_1; GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING]];
    ASM_MESON_TAC[FLAT_MODULE_PID; FIELD_IMP_PID; FST]]);;

(* ------------------------------------------------------------------------- *)
(* A flat module M preserves monomorphisms: if u: N -> F is injective, then  *)
(* so is u (x) 1: N (x) M -> F (x) M. The proof takes this section and the   *)
(* next two. Here F is a free module and the values of u are supported in a  *)
(* fixed finite set t of coordinates. Induction on t: split off one          *)
(* coordinate i, whose image is an ideal j, and chase                        *)
(* N0 (x) M -> N (x) M -> j (x) M with N0 = {x | u x i = 0}.                 *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) t.
        flat_module r M /\ module r M /\ FINITE t
        ==> !(N:C group#(A->C->C)) u.
                module r N /\ module_monomorphism r (N,free_module r k) u /\
                (!x i. x IN group_carrier(FST N) /\ i IN k /\ ~(i IN t)
                       ==> u x i = ring_0 r)
                ==> module_monomorphism r
                     (tensor_module r (N,M),
                      tensor_module r (free_module r k,M))
                     (tensor_module_map r (N,M) (free_module r k,M)
                                        u (\x. x))`,
  let lemma = prove
   (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
       (P:E group#(A->E->E)) (Q:F group#(A->F->F)) f g h a b c.
          module_exactness r (M1,M2,M3) (f,g) /\
          module_homomorphism r (M2,P) b /\ module_homomorphism r (P,Q) h /\
          module_monomorphism r (M1,P) a /\ module_monomorphism r (M3,Q) c /\
          (!x. x IN group_carrier(FST M1) ==> b(f x) = a x) /\
          (!y. y IN group_carrier(FST M2) ==> c(g y) = h(b y))
          ==> module_monomorphism r (M2,P) b`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
      `G3:D group`; `e3:A->D->D`; `GP:E group`; `eP:A->E->E`;
      `GQ:F group`; `eQ:A->F->F`;
      `f:B->C`; `g:C->D`; `h:E->F`; `a:B->E`; `b:C->E`; `c:D->F`] THEN
    REWRITE_TAC[module_monomorphism; module_exactness;
                GROUP_MONOMORPHISM_ALT] THEN
    STRIP_TAC THEN
    ASSUM_LIST(fun ths ->
      MAP_EVERY
       (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
       (filter (can (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
               ths)) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                group_image; group_kernel]) THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x. x IN group_carrier G1 /\ (f:B->C) x = y`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (t:K->bool)` THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                [MODULE_MONOMORPHISM_INJECTIVE]) THEN
    SUBGOAL_THEN
     `group_carrier(FST(N:C group#(A->C->C))) = {group_id(FST N)}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
      X_GEN_TAC `x:C` THEN EQ_TAC THENL
       [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN MESON_TAC[GROUP_ID]] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FREE_MODULE] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CONJUNCT1 FREE_MODULE;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_FREE_MODULE;
                 MODULE_HOMOMORPHISM_ID; IN_SING;
                 REWRITE_RULE[trivial_group] TENSOR_MODULE_TRIVIAL_LEFT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(i:K) IN k` THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_INSERT]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) (free_module r (k:K->bool),ring_module r)
                        (\y:K->A. y i)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module(r:A ring)`;
                   `i:K`] MODULE_HOMOMORPHISM_SUM_PROJECTION) THEN
    ASM_REWRITE_TAC[GSYM free_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) (N:C group#(A->C->C),ring_module r)
                        (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x:C. (u:C->K->A) x i) = (\y:K->A. y i) o u`
    SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (r:A ring) (k:K->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `j = IMAGE (\x:C. (u:C->K->A) x i)
    (group_carrier(FST(N:C group#(A->C->C))))` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN EXPAND_TAC "j" THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER_GEN];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) j,
         ring_mul (r:A ring))` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
   (REWRITE_RULE[GSYM ring_module]
     (REWRITE_RULE[module_on; ring_module] MODULE_RING_IDEAL))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE] o check
      (fun th -> rand(concl th) = `\x:A. x`)) THEN
  SUBGOAL_THEN `group_carrier(FST(J:A group#(A->A->A))) = j` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_RING_IDEAL;
             ASSUME `ring_ideal r (j:A->bool)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (r:A ring)
                 (N:C group#(A->C->C),J:A group#(A->A->A))
                   (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `ring_module(r:A ring)`;
                   `j:A->bool`; `\x:C. (u:C->K->A) x i`]
      (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    REWRITE_TAC[ring_module; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_epimorphism (r:A ring)
                 (N:C group#(A->C->C),J:A group#(A->A->A))
                   (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE]; ALL_TAC] THEN
  ABBREV_TAC
   `n0 = {x | x IN group_carrier(FST(N:C group#(A->C->C))) /\
              (u:C->K->A) x i = ring_0 r}` THEN
  SUBGOAL_THEN
   `!x:C. x IN n0 <=>
          x IN group_carrier(FST(N:C group#(A->C->C))) /\
          (u:C->K->A) x i = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (r:A ring) (N:C group#(A->C->C)) n0` ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
                   `\x:C. (u:C->K->A) x i`] SUBMODULE_GROUP_KERNEL) THEN
    REWRITE_TAC[PAIR; GSYM ring_module; MODULE_RING_MODULE; group_kernel;
                RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `N0 = (subgroup_generated (FST(N:C group#(A->C->C))) n0,SND N)` THEN
  SUBGOAL_THEN `module (r:A ring) (N0:C group#(A->C->C))` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `n0:C->bool`]
                     MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(N0:C group#(A->C->C))) = n0` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN REWRITE_TAC[FST] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `n0:C->bool`]
                (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE] o check
      (fun th -> rand(concl th) = `\x:C. x`)) THEN
  SUBGOAL_THEN `module_monomorphism (r:A ring)
                 (N0:C group#(A->C->C),free_module r (k:K->bool)) (u:C->K->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN CONJ_TAC THENL
     [EXPAND_TAC "N0" THEN MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
        check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N0:C group#(A->C->C)`; `u:C->K->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `l:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `l:K = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_exactness (r:A ring)
     (N0:C group#(A->C->C),N:C group#(A->C->C),J:A group#(A->A->A))
     ((\x:C. x),(\x:C. (u:C->K->A) x i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_exactness] THEN
    ASM_REWRITE_TAC[group_image; group_kernel; IMAGE_ID] THEN
    EXPAND_TAC "J" THEN
    REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(N:C group#(A->C->C))) n0,
      SND(N:C group#(A->C->C)))`;
    `N:C group#(A->C->C)`;
    `(subgroup_generated (ring_additive_group r) (j:A->bool),
      ring_mul(r:A ring))`;
    `M:B group#(A->B->B)`; `\x:C. x`; `\x:C. (u:C->K->A) x i`]
   TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] FLAT_MODULE_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:A->bool`) THEN
  REWRITE_TAC[module_on; ring_module] THEN REWRITE_TAC[GSYM ring_module] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `ring_module(r:A ring)`;
                 `M:B group#(A->B->B)`; `\y:K->A. y i`; `\x:B. x`]
                TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
               MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `u:C->K->A`; `\x:B. x`]
                TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module (r:A ring)
                                 (N0:C group#(A->C->C),M:B group#(A->B->B))))
        ==> tensor_module_map r (N:C group#(A->C->C),M)
          (free_module r k,M) u (\x. x)
              (tensor_module_map r (N0,M) (N,M) (\x:C. x) (\z:B. z) w) =
            tensor_module_map r (N0,M) (free_module r k,M) (u:C->K->A)
                              (\x:B. x) w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N0:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
      `\x:C. x`; `\z:B. z`; `u:C->K->A`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_TAC THEN X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module (r:A ring)
                                 (N:C group#(A->C->C),M:B group#(A->B->B))))
        ==> tensor_module_map r (J:A group#(A->A->A),M) (ring_module r,M)
                              (\x:A. x) (\x:B. x)
              (tensor_module_map r (N,M) (J,M) (\x:C. (u:C->K->A) x i)
                                 (\z:B. z) z) =
            tensor_module_map r (free_module r k,M) (ring_module r,M)
                              (\y:K->A. y i) (\x:B. x)
              (tensor_module_map r (N,M) (free_module r k,M) u (\x:B. x) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(C#B->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `ring_module(r:A ring)`; `M:B group#(A->B->B)`;
      `\x:C. (u:C->K->A) x i`; `\z:B. z`; `\x:A. x`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
      `ring_module(r:A ring)`; `M:B group#(A->B->B)`;
      `u:C->K->A`; `\x:B. x`; `\y:K->A. y i`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
                 MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_THEN(MP_TAC o SPEC `z:(C#B->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:(C#B->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (N0:C group#(A->C->C),M:B group#(A->B->B))`;
    `tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B))`;
    `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))`;
    `tensor_module r (free_module (r:A ring) (k:K->bool),M:B group#(A->B->B))`;
    `tensor_module r (ring_module(r:A ring),M:B group#(A->B->B))`;
    `tensor_module_map (r:A ring) (N0:C group#(A->C->C),M:B group#(A->B->B))
                       (N:C group#(A->C->C),M) (\x:C. x) (\z:B. z)`;
    `tensor_module_map (r:A ring) (N:C group#(A->C->C),M:B group#(A->B->B))
                       (J:A group#(A->A->A),M)
                         (\x:C. (u:C->K->A) x i) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     (free_module r (k:K->bool),M:B group#(A->B->B))
                       (ring_module r,M) (\y:K->A. y i) (\x:B. x)`;
    `tensor_module_map (r:A ring) (N0:C group#(A->C->C),M:B group#(A->B->B))
                       (free_module r (k:K->bool),M) (u:C->K->A) (\x:B. x)`;
    `tensor_module_map (r:A ring) (N:C group#(A->C->C),M:B group#(A->B->B))
                       (free_module r (k:K->bool),M) (u:C->K->A) (\x:B. x)`;
    `tensor_module_map (r:A ring) (J:A group#(A->A->A),M:B group#(A->B->B))
                       (ring_module r,M) (\x:A. x) (\x:B. x)`]
   lemma) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Next, F is any free module. Each element of N (x) M comes from some       *)
(* N_t (x) M, where N_t is the submodule of the x whose images under u are   *)
(* supported in the finite set t; the images of the N_t (x) M in N (x) M     *)
(* form a directed family of submodules that contains the pure tensors.      *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FREE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:C group#(A->C->C)) u.
        flat_module r M /\ module r M /\ module r N /\
        module_monomorphism r (N,free_module r k) u
        ==> module_monomorphism r
             (tensor_module r (N,M),tensor_module r (free_module r k,M))
             (tensor_module_map r (N,M) (free_module r k,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:C group#(A->C->C)))
        ==> (u:C->K->A) x IN group_carrier(FST(free_module (r:A ring) k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = \t:K->bool.
          {x | x IN group_carrier(FST(N:C group#(A->C->C))) /\
               !i. i IN k /\ ~(i IN t) ==> (u:C->K->A) x i = ring_0 r}` THEN
  SUBGOAL_THEN
   `!t. submodule r (N:C group#(A->C->C)) ((n:(K->bool)->C->bool) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`; `u:C->K->A`;
      `{y | y IN group_carrier(FST(free_module r k)) /\
            !i. i IN k /\ ~(i IN t) ==> (y:K->A) i = ring_0 r}`]
     SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[PAIR; SUBMODULE_FREE_MODULE_SUPPORT;
                    MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    EXPAND_TAC "n" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. group_carrier(subgroup_generated (FST(N:C group#(A->C->C)))
                       ((n:(K->bool)->C->bool) t)) = n t`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module r (subgroup_generated (FST(N:C group#(A->C->C)))
                   ((n:(K->bool)->C->bool) t),SND N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `(n:(K->bool)->C->bool) t`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module_homomorphism r
         ((subgroup_generated (FST(N:C group#(A->C->C)))
                              ((n:(K->bool)->C->bool) t),SND N),N) (\x. x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                   `(n:(K->bool)->C->bool) t`]
                  (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
    SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> module_monomorphism r
             (tensor_module r
               ((subgroup_generated (FST(N:C group#(A->C->C)))
                                    ((n:(K->bool)->C->bool) t),SND N),M),
              tensor_module r (free_module r k,M))
             (tensor_module_map r
               ((subgroup_generated (FST N) (n t),SND N),M)
               (free_module r k,M) (u:C->K->A) (\x:B. x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`; `t:K->bool`]
                  FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; FST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC
         (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "n" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
        ASM_REWRITE_TAC[]];
      EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `im = \t. IMAGE (tensor_module_map r
                     ((subgroup_generated (FST(N:C group#(A->C->C)))
                                          ((n:(K->bool)->C->bool) t),SND N),M)
                     (N,M) (\x:C. x) (\y:B. y))
                   (group_carrier(FST(tensor_module r
                     ((subgroup_generated (FST N) (n t),SND N),
                      M:B group#(A->B->B)))))` THEN
  SUBGOAL_THEN
   `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET im (t1 UNION t2)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t1:K->bool`; `t2:K->bool`] THEN
    EXPAND_TAC "im" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    SUBGOAL_THEN
     `module_homomorphism r
       ((subgroup_generated (FST(N:C group#(A->C->C)))
                            ((n:(K->bool)->C->bool) t1),SND N),
        (subgroup_generated (FST N) (n (t1 UNION t2)),SND N)) (\x:C. x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; IMAGE_ID] THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) t1),SND N)`;
      `M:B group#(A->B->B)`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
      `M:B group#(A->B->B)`; `\x:C. x`; `\y:B. y`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC
     `tensor_module_map r
       ((subgroup_generated (FST(N:C group#(A->C->C)))
                            ((n:(K->bool)->C->bool) t1),SND N),M)
       ((subgroup_generated (FST N) (n (t1 UNION t2)),SND N),M)
       (\x:C. x) (\y:B. y) w` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) t1),SND N)`;
      `M:B group#(A->B->B)`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
      `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `\x:C. x`; `\y:B. y`; `\x:C. x`; `\y:B. y`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r
                      (N:C group#(A->C->C),M:B group#(A->B->B))))
    SUBSET UNIONS {(im:(K->bool)->((C#B->A)->bool)->bool) t | FINITE t}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
                  MODULE_SPAN_PURE_TENSOR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))`;
      `SND(tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS_DIRECTED THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) {}` THEN
        EXISTS_TAC `{}:K->bool` THEN REWRITE_TAC[FINITE_EMPTY];
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:((C#B->A)->bool)->bool` THEN
        DISCH_THEN(X_CHOOSE_THEN `t:K->bool` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "im" THEN
        MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC
         `tensor_module r ((subgroup_generated (FST(N:C group#(A->C->C)))
                    ((n:(K->bool)->C->bool) t),SND N),
                           M:B group#(A->B->B))` THEN
        ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                     MODULE_HOMOMORPHISM_ID] THEN
        SIMP_TAC[SUBMODULE_CARRIER_GEN; MODULE_TENSOR_MODULE];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC
         [`s1:((C#B->A)->bool)->bool`; `s2:((C#B->A)->bool)->bool`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `t1:K->bool` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `t2:K->bool` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) (t1 UNION t2)` THEN
        CONJ_TAC THENL
         [EXISTS_TAC `t1 UNION t2:K->bool` THEN ASM_REWRITE_TAC[FINITE_UNION];
          ASM_REWRITE_TAC[UNION_SUBSET] THEN
          ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_UNIONS] THEN
      X_GEN_TAC `z:(C#B->A)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:C` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
      ABBREV_TAC `t = {i | i IN k /\ ~((u:C->K->A) x i = ring_0 r)}` THEN
      EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) t` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `t:K->bool` THEN REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
        MP_TAC(SPEC `x:C` (ASSUME
         `!x. x IN group_carrier(FST(N:C group#(A->C->C)))
              ==> (u:C->K->A) x IN
                group_carrier(FST(free_module (r:A ring) k))`)) THEN
        SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM;
                 ASSUME `(x:C) IN group_carrier(FST(N:C group#(A->C->C)))`];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:C) IN (n:(K->bool)->C->bool) t` ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `pure_tensor r ((subgroup_generated (FST(N:C group#(A->C->C)))
                          ((n:(K->bool)->C->bool) t),SND N),
                       M:B group#(A->B->B))
                      (x:C) (y:B)` THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated (FST(N:C group#(A->C->C)))
                             ((n:(K->bool)->C->bool) t),SND N)`;
        `M:B group#(A->B->B)`] PURE_TENSOR_BILINEAR_GEN) THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated (FST(N:C group#(A->C->C)))
                             ((n:(K->bool)->C->bool) t),SND N)`;
        `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
        `\x:C. x`; `\y:B. y`] TENSOR_MODULE_MAP_GEN) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; FST]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `free_module (r:A ring) (k:K->bool)`;
                   `M:B group#(A->B->B)`; `u:C->K->A`; `\x:B. x`]
                  TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:(C#B->A)->bool`; `z':(C#B->A)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `group_carrier(FST(tensor_module r
                      (N:C group#(A->C->C),M:B group#(A->B->B))))
    SUBSET UNIONS {(im:(K->bool)->((C#B->A)->bool)->bool) t | FINITE t}` THEN
  REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `z':(C#B->A)->bool` th) THEN
                       MP_TAC(SPEC `z:(C#B->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:K->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z:(C#B->A)->bool) IN (im:(K->bool)->((C#B->A)->bool)->bool)
    (t1 UNION t2) /\
    (z':(C#B->A)->bool) IN im (t1 UNION t2)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`t1:K->bool`; `t2:K->bool`] (ASSUME
       `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET
                im (t1 UNION t2)`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBST1_TAC(ISPECL [`t1:K->bool`; `t2:K->bool`] UNION_COMM) THEN
      MP_TAC(SPECL [`t2:K->bool`; `t1:K->bool`] (ASSUME
       `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET
                im (t1 UNION t2)`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:(C#B->A)->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `w':(C#B->A)->bool` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (lhs(concl th) = `z:(C#B->A)->bool` ||
     lhs(concl th) = `z':(C#B->A)->bool`)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(N:C group#(A->C->C)))
                         ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
    `\x:C. x`; `\y:B. y`; `u:C->K->A`; `\x:B. x`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `t1 UNION t2:K->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "FINITE")) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "module_monomorphism")) (concl th))) THEN
  REWRITE_TAC[FINITE_UNION; MODULE_MONOMORPHISM_INJECTIVE;
              ASSUME `FINITE(t1:K->bool)`; ASSUME `FINITE(t2:K->bool)`] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Last, u: N' -> N is a monomorphism of modules of any types. First the     *)
(* inclusion of a submodule, by the four lemma applied to a free             *)
(* presentation F -> N restricted to F' -> N'; then any monomorphism, by     *)
(* factoring through its image. So flatness is equivalent to the             *)
(* preservation of monomorphisms between modules of the type of r            *)
(* (FLAT_MODULE_EQ_TENSOR_MONOMORPHISM). The tensor product u (x) v of two   *)
(* monomorphisms u: M -> M' and v: N -> N' is a monomorphism when N and M'   *)
(* are flat, or M and N' (MODULE_MONOMORPHISM_TENSOR_MODULE_MAP).            *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:D group#(A->D->D)) n.
        flat_module r M /\ module r M /\ module r N /\ submodule r N n
        ==> module_monomorphism r
             (tensor_module r (module_on N n,M),tensor_module r (N,M))
             (tensor_module_map r (module_on N n,M) (N,M) (\x. x) (\z. z))`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `ph = \w:D->A. group_sum (FST(N:D group#(A->D->D)))
                     (group_carrier(FST N)) (\y. SND N (w y) y)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (free_module r (group_carrier(FST(N:D group#(A->D->D)))),N)
     (ph:(D->A)->D)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(N:D group#(A->D->D)))`;
                   `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
                   `\i:D. i`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(N:D group#(A->D->D)))
        ==> free_module_basis r (group_carrier(FST N)) y IN
            group_carrier(FST(free_module r (group_carrier(FST N)))) /\
            (ph:(D->A)->D) (free_module_basis r (group_carrier(FST N)) y) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(N:D group#(A->D->D)))`;
                   `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
                   `\i:D. i`; `y:D`] GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))`;
    `SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))`;
    `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
    `ph:(D->A)->D`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `f' = {w | w IN group_carrier(FST(free_module (r:A ring)
                              (group_carrier(FST(N:D group#(A->D->D)))))) /\
              (ph:(D->A)->D) w IN n}` THEN
  ABBREV_TAC
   `kk = {w | w IN group_carrier(FST(free_module (r:A ring)
                              (group_carrier(FST(N:D group#(A->D->D)))))) /\
              (ph:(D->A)->D) w IN {group_id(FST N)}}` THEN
  SUBGOAL_THEN
   `submodule (r:A ring)
    (free_module r (group_carrier(FST(N:D group#(A->D->D)))))
              (f':(D->A)->bool) /\
    submodule r (free_module r (group_carrier(FST N))) (kk:(D->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f'"; "kk"] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | w IN group_carrier(FST(free_module (r:A ring)
                                 (group_carrier(FST(N:D group#(A->D->D)))))) /\
         (ph:(D->A)->D) w = group_id(FST N)} = kk`
  ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module (r:A ring)
                                (group_carrier(FST(N:D group#(A->D->D))))))
        ==> (ph:(D->A)->D) w IN group_carrier(FST N)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `ph:(D->A)->D`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `n SUBSET group_carrier(FST(N:D group#(A->D->D))) /\
                group_id(FST N) IN n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`; `n:D->bool`]
                  SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kk:(D->A)->bool) SUBSET f' /\
    IMAGE (ph:(D->A)->D) f' = n /\
    IMAGE ph (group_carrier(FST(free_module (r:A ring)
                                 (group_carrier(FST(N:D group#(A->D->D))))))) =
    group_carrier(FST N) /\
    {w | w IN f' /\ ph w = group_id(FST N)} = kk`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f'"; "kk"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:D` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC `free_module_basis (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D)))) y` THEN
        UNDISCH_TAC `n SUBSET group_carrier(FST(N:D group#(A->D->D)))` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:D`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
      X_GEN_TAC `y:D` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC `free_module_basis (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D)))) y` THEN
        ASM_SIMP_TAC[]];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:D->A` THEN
      ASM_CASES_TAC
       `(ph:(D->A)->D) w = group_id(FST(N:D group#(A->D->D)))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool)) = f' /\
    group_carrier(subgroup_generated
       (FST(free_module r (group_carrier(FST N)))) (kk:(D->A)->bool)) = kk /\
    group_carrier(subgroup_generated (FST N) n) = n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN EXISTS_TAC `r:A ring` THENL
     [EXISTS_TAC `SND(free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D)))))`;
      EXISTS_TAC `SND(free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D)))))`;
      EXISTS_TAC `SND(N:D group#(A->D->D))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),SND(free_module r (group_carrier(FST N)))) /\
    module r (subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST N))))
       (kk:(D->A)->bool),SND(free_module r (group_carrier(FST N)))) /\
    module r (subgroup_generated (FST N) n,SND N) /\
    module r (subgroup_generated (FST N) {group_id(FST N)},SND N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
    ((subgroup_generated
      (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
      (kk:(D->A)->bool),
      SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
     free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))
    (\x:D->A. x) /\
    module_homomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))))
      (\x:D->A. x) /\
    module_monomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))
      (\x:D->A. x) /\
    module_homomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N))
      (ph:(D->A)->D) /\
    module_homomorphism r
      ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),N) (\x:D. x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
                     `free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D))))`;
                     `kk:(D->A)->bool`]
        (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
      SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE];
      MATCH_MP_TAC
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`;
                       `free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))`;
                       `kk:(D->A)->bool`]
          (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
        SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE];
        ASM_REWRITE_TAC[FST; IMAGE_ID]];
      REWRITE_TAC[REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION];
      MATCH_MP_TAC
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC
         (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FST; SUBSET_REFL]];
      MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `n:D->bool`]
        (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
      SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring)
    ((subgroup_generated
      (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
      (f':(D->A)->bool),
      SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
     (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (ph:(D->A)->D) /\
    module_epimorphism r
      (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),N)
      (ph:(D->A)->D) /\
    module_exactness r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N))
      ((\x:D->A. x),(ph:(D->A)->D)) /\
    module_exactness r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),N)
      ((\x:D->A. x),(ph:(D->A)->D))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[group_image] MODULE_EPIMORPHISM;
                    module_exactness; FST;
                    group_image; group_kernel; IMAGE_ID] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (kk:(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (f':(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,
      SND(N:D group#(A->D->D)))`;
    `M:B group#(A->B->B)`; `(\x:D->A. x)`;
    `(ph:(D->A)->D)`] TENSOR_MODULE_RIGHT_EXACT) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (kk:(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))`;
    `N:D group#(A->D->D)`; `M:B group#(A->B->B)`; `(\x:D->A. x)`;
    `(ph:(D->A)->D)`] TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `group_carrier(FST(N:D group#(A->D->D)))`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `(\x:D->A. x)`] FLAT_MODULE_TENSOR_MONOMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`;
                 `f':(D->A)->bool`]
        (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) {group_id(FST N)},SND N)`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring) ((N:D group#(A->D->D)),M:B group#(A->B->B))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) {group_id(FST N)},SND N)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B)) (\x:D->A. x) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B)) (ph:(D->A)->D) (\z:B. z)`;
    `(\w:(D#B->A)->bool. group_id(FST (subgroup_generated
                                       (FST(N:D group#(A->D->D)))
                                       {group_id(FST N)},SND N)))`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) (\x:D->A. x) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) ((N:D group#(A->D->D)),M:B group#(A->B->B))
     (ph:(D->A)->D) (\z:B. z)`;
    `(\w:(D#B->A)->bool. group_id(FST (subgroup_generated
                                       (FST(N:D group#(A->D->D)))
                                       {group_id(FST N)},SND N)))`;
    `(\x:((D->A)#B->A)->bool. x)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) (\x:D->A. x) (\x:B. x)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B)) ((N:D group#(A->D->D)),M:B group#(A->B->B))
     (\x:D. x) (\z:B. z)`; `(\x:D. x)`]
   MODULE_FOUR_LEMMA_MONO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[group_image] MODULE_EPIMORPHISM;
                MODULE_HOMOMORPHISM_ID; IMAGE_ID];
    MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                   `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`; `(\x:D. x)`; `(\z:B. z)`]
         TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; MODULE_HOMOMORPHISM_ID] THEN
    MESON_TAC[];
    REWRITE_TAC[module_exactness] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated
                     (FST(free_module (r:A ring)
                          (group_carrier(FST(N:D group#(A->D->D))))))
                     (f':(D->A)->bool),
                     SND(free_module (r:A ring)
                         (group_carrier(FST(N:D group#(A->D->D))))))`;
                   `M:B group#(A->B->B)`;
                   `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                   `M:B group#(A->B->B)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
           TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    MP_TAC(ISPECL [`r:A ring`;
                   `tensor_module (r:A ring)
                    ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
                     M:B group#(A->B->B))`;
                   `(subgroup_generated (FST(N:D group#(A->D->D)))
                     {group_id(FST N)},SND N)`] MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[FST];
    REWRITE_TAC[group_image; group_kernel; FST] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
      [REWRITE_RULE[group_image] MODULE_EPIMORPHISM] th)]) o check (fun th ->
        can (find_term ((=)
                        `(subgroup_generated (FST(N:D group#(A->D->D))) n,
                          SND N)`)) (concl th) &&
        can (find_term ((=) `(ph:(D->A)->D)`)) (concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_epimorphism" &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_module")) (concl th))) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM]];
    REWRITE_TAC[module_exactness] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `free_module (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D))))`;
                   `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
           TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE];
    MP_TAC(ISPECL [`r:A ring`;
                   `tensor_module (r:A ring)
                    (N:D group#(A->D->D),M:B group#(A->B->B))`;
                   `(subgroup_generated (FST(N:D group#(A->D->D)))
                     {group_id(FST N)},SND N)`]
                  MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[FST];
    REWRITE_TAC[group_image; group_kernel; FST] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
      [REWRITE_RULE[group_image] MODULE_EPIMORPHISM] th)]) o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_epimorphism" &&
        can (find_term ((=)
          `tensor_module (r:A ring)
                         (N:D group#(A->D->D),M:B group#(A->B->B))`))
            (concl th))) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM]];
    X_GEN_TAC `x:((D->A)#B->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (kk:(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`;
                 `M:B group#(A->B->B)`;
                 `(\x:D->A. x)`; `(\z:B. z)`; `(\x:D->A. x)`; `(\x:B. x)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((D->A)#B->A)->bool`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((D->A)#B->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`;
                 `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`;
                 `(\x:D->A. x)`; `(\x:B. x)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                 `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`;
                 `(ph:(D->A)->D)`; `(\z:B. z)`; `(\x:D. x)`; `(\z:B. z)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((D->A)#B->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPEC `y:((D->A)#B->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let FLAT_MODULE_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (N',M),tensor_module r (N,M))
             (tensor_module_map r (N',M) (N,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
    check (fun th -> rand(concl th) = `u:C->D`)) THEN
  ABBREV_TAC
   `n = IMAGE (u:C->D) (group_carrier(FST(N':C group#(A->C->C))))` THEN
  SUBGOAL_THEN `submodule r (N:D group#(A->D->D)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `N':C group#(A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(N:D group#(A->D->D))) n) = n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:D group#(A->D->D))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r
                (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`; `n:D->bool`]
                     MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (N',(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (u:C->D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC
      (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `n:D->bool`]
                (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (N',(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (u:C->D)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; GROUP_ISOMORPHISM;
                 FST] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N':C group#(A->C->C)`;
      `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`; `u:C->D`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,
      SND(N:D group#(A->D->D)))`;
    `M:B group#(A->B->B)`; `u:C->D`; `\x:B. x`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_ID] THEN
  SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_TENSOR_MODULE] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `n:D->bool`] FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; module_on] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
    `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
    `u:C->D`; `\x:B. x`; `\x:D. x`; `\z:B. z`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
                   `u:C->D`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:(C#B->A)->bool`; `z':(C#B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    type_of(lhand(rand c)) = `:(C#B->A)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    type_of(lhand(rand c)) = `:(D#B->A)->bool`)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     can (find_term ((=) `u:C->D`)) (concl th))) THEN
  ASM_SIMP_TAC[]);;

(* The same with the flat module as the left factor: 1 (x) u is injective.   *)
let FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (M,N'),tensor_module r (M,N))
             (tensor_module_map r (M,N') (M,N) (\x. x) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`; `u:C->D`]
                MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN ASM_REWRITE_TAC[]);;

let FLAT_MODULE_EQ_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !(N':A group#(A->A->A)) (N:A group#(A->A->A)) u.
                module r N' /\ module r N /\ module_monomorphism r (N',N) u
                ==> module_monomorphism r
                     (tensor_module r (N',M),tensor_module r (N,M))
                     (tensor_module_map r (N',M) (N,M) u (\x. x)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_INCLUSION] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_MONOMORPHISM_INCLUSION;
                 SUBMODULE_RING_MODULE; MODULE_RING_MODULE]]);;

let MODULE_MONOMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        (flat_module r N /\ flat_module r M' \/
         flat_module r M /\ flat_module r N') /\
        module_monomorphism r (M,M') u /\ module_monomorphism r (N,N') v
        ==> module_monomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:B group#(A->B->B),M':D group#(A->D->D))
                          (u:B->D) /\
    module_homomorphism r (N:C group#(A->C->C),N':E group#(A->E->E))
                          (v:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `M':D group#(A->D->D)`; `u:B->D`]
      FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`; `N:C group#(A->C->C)`;
                   `N':E group#(A->E->E)`; `v:C->E`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = tensor_module_map r
           (M':D group#(A->D->D),N:C group#(A->C->C))
           (M',N':E group#(A->E->E)) (\x:D. x) (v:C->E)` THEN
    ABBREV_TAC
     `w' = tensor_module_map r
            (M:B group#(A->B->B),N:C group#(A->C->C))
            (M':D group#(A->D->D),N) (u:B->D) (\x:C. x)` THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN STRIP_TAC THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `M':D group#(A->D->D)`; `N:C group#(A->C->C)`;
                   `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                   `u:B->D`; `\x:C. x`; `\x:D. x`; `v:C->E`]
      TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    SUBGOAL_THEN `(\x:D. x) o (u:B->D) = u /\ (v:C->E) o (\x:C. x) = v`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier(FST(tensor_module r
               (M:B group#(A->B->B),N:C group#(A->C->C))))
          ==> (w':((B#C->A)->bool)->((D#C->A)->bool)) z IN
              group_carrier(FST(tensor_module r (M':D group#(A->D->D),N)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `N':E group#(A->E->E)`; `M:B group#(A->B->B)`;
                   `M':D group#(A->D->D)`; `u:B->D`]
      FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `N':E group#(A->E->E)`; `v:C->E`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = tensor_module_map r
           (M:B group#(A->B->B),N':E group#(A->E->E))
           (M':D group#(A->D->D),N') (u:B->D) (\x:E. x)` THEN
    ABBREV_TAC
     `w' = tensor_module_map r
            (M:B group#(A->B->B),N:C group#(A->C->C))
            (M,N':E group#(A->E->E)) (\x:B. x) (v:C->E)` THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN STRIP_TAC THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `M:B group#(A->B->B)`; `N':E group#(A->E->E)`;
                   `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                   `\x:B. x`; `v:C->E`; `u:B->D`; `\x:E. x`]
      TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    SUBGOAL_THEN `(u:B->D) o (\x:B. x) = u /\ (\x:E. x) o (v:C->E) = v`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier(FST(tensor_module r
               (M:B group#(A->B->B),N:C group#(A->C->C))))
          ==> (w':((B#C->A)->bool)->((B#E->A)->bool)) z IN
              group_carrier(FST(tensor_module r (M,N':E group#(A->E->E))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trivial modules, retracts, finite products and direct sums. A trivial     *)
(* module is flat, and so is a retract of a flat module, in particular a     *)
(* direct summand (FLAT_MODULE_RETRACT). A binary product is flat if and     *)
(* only if both factors are (FLAT_MODULE_PROD_MODULE): under the isomorphism *)
(* (M1 x M2) (x) N ~= (M1 (x) N) x (M2 (x) N) of Algebra/tensor.ml           *)
(* (MODULE_ISOMORPHISM_TENSOR_PROD_MODULE) tensoring with an injection acts  *)
(* componentwise, and each factor is a retract of the product. Since         *)
(* product_module (a INSERT k) M ~= M a x product_module k M                 *)
(* (ISOMORPHIC_PRODUCT_MODULE_INSERT of Algebra/modules.ml), a product of    *)
(* finitely many modules is flat if and only if all of them are              *)
(* (FLAT_MODULE_PRODUCT_MODULE). The same holds for a direct sum over any    *)
(* index set (FLAT_MODULE_SUM_MODULE): every element of j (x) sum_module k M *)
(* is fixed by the map induced by the truncation of the sum to some finite   *)
(* t SUBSET k, which factors through j (x) product_module t M, and the maps  *)
(* j (x) N -> N are natural in N; each summand is a retract of the sum.      *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_IMP_FLAT_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ trivial_group(FST M) ==> flat_module r M`,
  REWRITE_TAC[trivial_group] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `u:A->A`]
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N':A group#(A->A->A)`]
    TENSOR_MODULE_TRIVIAL_LEFT) THEN
  ASM_REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `N:A group#(A->A->A)`; `\z:B. z`;
                 `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_MONOMORPHISM_INJECTIVE] THEN
  ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[]);;

let FLAT_MODULE_RETRACT = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) i p.
        flat_module r P /\ module r P /\
        module_homomorphism r (M,P) i /\ module_homomorphism r (P,M) p /\
        (!x. x IN group_carrier(FST M) ==> p(i x) = x)
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `P:C group#(A->C->C)`; `M:B group#(A->B->B)`; `p:C->B`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `u:A->A`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `\x:A. x`; `i:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `\x:A. x`; `p:C->B`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N:A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `\x:A. x`; `i:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `N:A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `u:A->A`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `i:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (N':A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_module_map r (N',P) (N',M) (\x:A. x) (p:C->B)
             (tensor_module_map r (N',M) (N',P:C group#(A->C->C))
                (\x:A. x) (i:B->C) z) = z`
  (LABEL_TAC "a") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (N':A group#(A->A->A),M:B group#(A->B->B))`;
      `\z. tensor_module_map r (N',P) (N',M) (\x:A. x) (p:C->B)
             (tensor_module_map r (N',M) (N':A group#(A->A->A),
                                           P:C group#(A->C->C))
                (\x:A. x) (i:B->C) z)`;
      `\z:((A#B)->A)->bool. z`]
     MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN)) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (N':A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_module_map r (N,M) (N:A group#(A->A->A),P) (\x:A. x)
              (i:B->C)
             (tensor_module_map r (N',M) (N,M) (u:A->A) (\x:B. x) z) =
            tensor_module_map r (N',P) (N,P:C group#(A->C->C)) u (\x:C. x)
             (tensor_module_map r (N',M) (N',P) (\x:A. x) i z)`
  (LABEL_TAC "b") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (N:A group#(A->A->A),P:C group#(A->C->C))`;
      `\z. tensor_module_map r (N,M) (N:A group#(A->A->A),P) (\x:A. x)
              (i:B->C)
             (tensor_module_map r (N',M) (N,M:B group#(A->B->B))
                (u:A->A) (\x:B. x) z)`;
      `\z. tensor_module_map r (N',P) (N,P:C group#(A->C->C))
             (u:A->A) (\x:C. x)
             (tensor_module_map r (N',M:B group#(A->B->B))
                (N':A group#(A->A->A),P) (\x:A. x) (i:B->C) z)`]
     MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN)) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N:A group#(A->A->A),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:((A#B)->A)->bool`; `w:((A#B)->A)->bool`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "a" (fun th -> MP_TAC(SPEC `w:((A#B)->A)->bool` th) THEN
                             MP_TAC(SPEC `z:((A#B)->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REMOVE_THEN "b" (fun th -> MP_TAC(SPEC `w:((A#B)->A)->bool` th) THEN
                             MP_TAC(SPEC `z:((A#B)->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let FLAT_MODULE_PROD_MODULE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)).
        module r M1 /\ module r M2
        ==> (flat_module r (prod_module M1 M2) <=>
             flat_module r M1 /\ flat_module r M2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M1:B group#(A->B->B))`; `SND(M1:B group#(A->B->B))`;
      `FST(M2:C group#(A->C->C))`; `SND(M2:C group#(A->C->C))`]
     MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS) THEN
    ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`r:A ring`; `M1:B group#(A->B->B)`;
        `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
        `\x:B. x,group_id(FST(M2:C group#(A->C->C)))`; `FST:B#C->B`]
       FLAT_MODULE_RETRACT);
      MATCH_MP_TAC(ISPECL
       [`r:A ring`; `M2:C group#(A->C->C)`;
        `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
        `\y:C. group_id(FST(M1:B group#(A->B->B))),y`; `SND:B#C->C`]
       FLAT_MODULE_RETRACT)] THEN
    ASM_REWRITE_TAC[MODULE_PROD_MODULE;
                    MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`]
         FLAT_MODULE_EQ_TENSOR_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `prod_module (M1:B group#(A->B->B))
                  (M2:C group#(A->C->C))`; `u:A->A`]
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier(FST(prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C))))
         ==> FST w IN group_carrier(FST M1) /\
             SND w IN group_carrier(FST M2)) /\
    (!q. q IN group_carrier(FST(prod_module
                                (tensor_module r
                                 (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))))
         ==> FST q IN group_carrier(FST(tensor_module r
                                        (M1:B group#(A->B->B),
                                         N':A group#(A->A->A)))) /\
             SND q IN group_carrier(FST(tensor_module r
                                        (M2:C group#(A->C->C),
                                         N':A group#(A->A->A))))) /\
    (!p. p IN group_carrier(FST N')
         ==> (u:A->A) p IN group_carrier(FST(N:A group#(A->A->A))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; prod_module; PROD_GROUP; FST; SND;
                  IN_CROSS];
      REWRITE_TAC[FORALL_PAIR_THM; prod_module; PROD_GROUP; FST; SND;
                  IN_CROSS];
      FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> concl th =
          `module_homomorphism r (N':A group#(A->A->A),N) (u:A->A)`)) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`]
                MODULE_ISOMORPHISM_TENSOR_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph1 = tensor_lift r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N':A group#(A->A->A))
           (prod_module (tensor_module r
                         (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N')))
           (\w z. pure_tensor r (M1,N') (FST w) z,
                  pure_tensor r (M2,N') (SND w) z)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N:A group#(A->A->A)`]
                MODULE_ISOMORPHISM_TENSOR_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph2 = tensor_lift r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N:A group#(A->A->A))
           (prod_module (tensor_module r
                         (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N)))
           (\w z. pure_tensor r (M1,N) (FST w) z,
                  pure_tensor r (M2,N) (SND w) z)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
                 `N':A group#(A->A->A)`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
                 `N:A group#(A->A->A)`; `\z:B#C. z`;
                 `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N':A group#(A->A->A)`;
                 `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `M1:B group#(A->B->B)`; `N:A group#(A->A->A)`;
                 `\x:B. x`; `u:A->A`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N':A group#(A->A->A)`;
                 `M2:C group#(A->C->C)`; `N:A group#(A->A->A)`;
                 `\x:C. x`; `u:A->A`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ABBREV_TAC
   `U = tensor_module_map r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N':A group#(A->A->A)) (prod_module M1 M2,N:A group#(A->A->A))
          (\z:B#C. z) (u:A->A)` THEN
  ABBREV_TAC
   `v1 = tensor_module_map r (M1:B group#(A->B->B),N':A group#(A->A->A))
           (M1,N:A group#(A->A->A)) (\x:B. x) (u:A->A)` THEN
  ABBREV_TAC
   `v2 = tensor_module_map r (M2:C group#(A->C->C),N':A group#(A->A->A))
           (M2,N:A group#(A->A->A)) (\x:C. x) (u:A->A)` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
                               (prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C)),N':A group#(A->A->A))))
        ==> FST((ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
                ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)) =
          (v1:((B#A->A)->bool)->((B#A->A)->bool))
          (FST((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x))`
  (LABEL_TAC "fst") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N))`;
                 `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           (ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
           ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)`;
        `FST:(((B#A->A)->bool)#((C#A->A)->bool))->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN EXISTS_TAC
        `tensor_module r
         (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
          N:A group#(A->A->A))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A))`;
        `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           FST((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x)`;
        `v1:((B#A->A)->bool)->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))`;
                 `tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A))`;
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`;
        `FST:(((B#A->A)->bool)#((C#A->A)->bool))->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
                               (prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C)),N':A group#(A->A->A))))
        ==> SND((ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
                ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)) =
          (v2:((C#A->A)->bool)->((C#A->A)->bool))
          (SND((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x))`
  (LABEL_TAC "snd") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N))`;
                 `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           (ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
           ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)`;
        `SND:(((B#A->A)->bool)#((C#A->A)->bool))->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN EXISTS_TAC
        `tensor_module r
         (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
          N:A group#(A->A->A))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `tensor_module r (M2:C group#(A->C->C),N':A group#(A->A->A))`;
        `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           SND((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x)`;
        `v2:((C#A->A)->bool)->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B))
                                  (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))`;
                 `tensor_module r (M2:C group#(A->C->C),N':A group#(A->A->A))`;
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`;
        `SND:(((B#A->A)->bool)#((C#A->A)->bool))->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:((B#C)#A->A)->bool`; `y:((B#C)#A->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))) x IN
    group_carrier(FST(prod_module
                      (tensor_module r
                       (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N')))) /\
    ph1 y IN group_carrier(FST(prod_module
                               (tensor_module r
                                (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> rand(concl th) =
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM o
    check (fun th -> rand(concl th) =
      `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`)) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
      check (fun th -> rand(concl th) =
             `v1:((B#A->A)->bool)->((B#A->A)->bool)`)) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "fst" (fun th -> MP_TAC(SPEC `x:((B#C)#A->A)->bool` th) THEN
                              MP_TAC(SPEC `y:((B#C)#A->A)->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
      check (fun th -> rand(concl th) =
             `v2:((C#A->A)->bool)->((C#A->A)->bool)`)) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "snd" (fun th -> MP_TAC(SPEC `x:((B#C)#A->A)->bool` th) THEN
                              MP_TAC(SPEC `y:((B#C)#A->A)->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let FLAT_MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\ (!i. i IN k ==> module r (M i))
        ==> (flat_module r (product_module k M) <=>
             !i. i IN k ==> flat_module r (M i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN GEN_TAC THEN
    MATCH_MP_TAC TRIVIAL_IMP_FLAT_MODULE THEN
    SIMP_TAC[MODULE_PRODUCT_MODULE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[trivial_group; product_module; PRODUCT_GROUP;
                CARTESIAN_PRODUCT_EMPTY; FST] THEN
    REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`; FUN_EQ_THM; RESTRICTION;
                NOT_IN_EMPTY];
    MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `M:K->B group#(A->B->B)` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `product_module (a INSERT k) (M:K->B group#(A->B->B))`;
      `prod_module ((M:K->B group#(A->B->B)) a) (product_module k M)`]
     ISOMORPHIC_MODULE_FLATNESS) THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; FORALL_IN_INSERT;
                 ISOMORPHIC_PRODUCT_MODULE_INSERT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FLAT_MODULE_PROD_MODULE; MODULE_PRODUCT_MODULE]]);;

let FLAT_MODULE_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i))
        ==> (flat_module r (sum_module k M) <=>
             !i. i IN k ==> flat_module r (M i))`,
  let lemma = prove
   (`!r j (N:B group#(A->B->B)) (N':C group#(A->C->C)) f.
          ring_ideal r j /\ module r N /\ module r N' /\
          module_homomorphism r (N,N') f
          ==> !z. z IN group_carrier(FST(tensor_module r
                         (module_on (ring_module r) j,N)))
                  ==> tensor_lift r (module_on (ring_module r) j,N') N'
                                  (SND N')
                       (tensor_module_map r (module_on (ring_module r) j,N)
                                            (module_on (ring_module r) j,N')
                                            (\a. a) f z) =
                      f(tensor_lift r (module_on (ring_module r) j,N) N
                                    (SND N) z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `N:B group#(A->B->B)`]
      MODULE_BILINEAR_RING_IDEAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `N':C group#(A->C->C)`]
      MODULE_BILINEAR_RING_IDEAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`; `j:A->bool`]
      CARRIER_MODULE_ON_SUBMODULE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MODULE_RING_IDEAL) THEN
    ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN
    ABBREV_TAC `J = module_on (ring_module r) (j:A->bool)` THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:B group#(A->B->B)`;
                   `N:B group#(A->B->B)`; `SND(N:B group#(A->B->B))`]
      TENSOR_LIFT_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N':C group#(A->C->C)`;
                   `N':C group#(A->C->C)`; `SND(N':C group#(A->C->C))`]
      TENSOR_LIFT_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:B group#(A->B->B)`;
                   `J:A group#(A->A->A)`; `N':C group#(A->C->C)`;
                   `\a:A. a`; `f:B->C`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `N:B group#(A->B->B)`;
      `N':C group#(A->C->C)`;
      `tensor_lift r (J:A group#(A->A->A),N':C group#(A->C->C)) N' (SND N') o
       tensor_module_map r (J,N:B group#(A->B->B)) (J,N') (\a. a) (f:B->C)`;
      `(f:B->C) o
       tensor_lift r (J:A group#(A->A->A),N:B group#(A->B->B)) N (SND N)`]
     MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),N':C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `N:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:B` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `f:B->C`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_homomorphism] o
        check (fun th -> rand(concl th) = `f:B->C`)) THEN
      ASM SET_TAC[]]) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(M:K->B group#(A->B->B)) i`;
      `sum_module k (M:K->B group#(A->B->B))`;
      `\x:B. RESTRICTION k
              (\j. if j = i then x
                   else group_id(FST((M:K->B group#(A->B->B)) j)))`;
      `\x:K->B. x i`] FLAT_MODULE_RETRACT) THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_HOMOMORPHISM_SUM_INJECTION;
                 MODULE_HOMOMORPHISM_SUM_PROJECTION; RESTRICTION];
    DISCH_TAC] THEN
  SUBGOAL_THEN `module r (sum_module k (M:K->B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SUM_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `e = \t (y:K->B).
          RESTRICTION k
           (\i. if i IN t then y i
                else group_id(FST((M:K->B group#(A->B->B)) i)))` THEN
  SUBGOAL_THEN
   `!t. t SUBSET k
        ==> module_homomorphism r
             (sum_module k (M:K->B group#(A->B->B)),product_module t M)
             (RESTRICTION t)`
  (LABEL_TAC "restr") THENL
   [X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `sum_module k (M:K->B group#(A->B->B))`;
      `M:K->B group#(A->B->B)`; `\(i:K) (x:K->B). x i`; `t:K->bool`]
     MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_SUM_PROJECTION THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET k
        ==> module_homomorphism r
             (product_module t (M:K->B group#(A->B->B)),sum_module k M)
             ((e:(K->bool)->(K->B)->(K->B)) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SUM_MODULE; PRODUCT_MODULE; IN_ELIM_THM] THEN
    EXPAND_TAC "e" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:K->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[RESTRICTION] THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_SMUL_ID_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. (e:(K->bool)->(K->B)->(K->B)) t o RESTRICTION t = e t) /\
    (!t x. x IN group_carrier(FST(sum_module k (M:K->B group#(A->B->B)))) /\
           {i | i IN k /\ ~(x i = group_id(FST(M i)))} SUBSET t
           ==> e t x = x) /\
    (!x. x IN group_carrier(FST(sum_module k (M:K->B group#(A->B->B))))
         ==> FINITE {i | i IN k /\ ~(x i = group_id(FST(M i)))})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN EXPAND_TAC "e" THEN
      REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`t:K->bool`; `x:K->B`] THEN
      REWRITE_TAC[SUM_MODULE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; SUBSET] THEN
      STRIP_TAC THEN EXPAND_TAC "e" THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUM_MODULE; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET k
        ==> module_homomorphism r
             (sum_module k (M:K->B group#(A->B->B)),sum_module k M)
             ((e:(K->bool)->(K->B)->(K->B)) t) /\
            module r (product_module t M) /\
            flat_module r (product_module t M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `product_module t (M:K->B group#(A->B->B))` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN ASM_MESON_TAC[SUBSET];
      MP_TAC(ISPECL [`r:A ring`; `t:K->bool`; `M:K->B group#(A->B->B)`]
        FLAT_MODULE_PRODUCT_MODULE) THEN
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[flat_module] THEN X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `sum_module k (M:K->B group#(A->B->B))`]
    MODULE_BILINEAR_RING_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MODULE_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = module_on (ring_module r) (j:A->bool)` THEN
  ABBREV_TAC `S = sum_module k (M:K->B group#(A->B->B))` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`; `S:(K->B)group#(A->(K->B)->(K->B))`;
    `S:(K->B)group#(A->(K->B)->(K->B))`;
    `SND(S:(K->B)group#(A->(K->B)->(K->B)))`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET k
        ==> group_homomorphism
             (FST(tensor_module r
                   (J:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))),
              FST(tensor_module r (J,S)))
             (tensor_module_map r (J,S) (J,S) (\a. a)
                                ((e:(K->bool)->(K->B)->(K->B)) t)) /\
            (!a x. a IN group_carrier(FST J) /\ x IN group_carrier(FST S)
                   ==> tensor_module_map r (J,S) (J,S) (\a. a) (e t)
                        (pure_tensor r (J,S) a x) =
                       pure_tensor r (J,S) a (e t x))`
  (LABEL_TAC "maps") THENL
   [X_GEN_TAC `t:K->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`;
      `S:(K->B)group#(A->(K->B)->(K->B))`; `J:A group#(A->A->A)`;
      `S:(K->B)group#(A->(K->B)->(K->B))`; `\a:A. a`;
      `(e:(K->bool)->(K->B)->(K->B)) t`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((A#(K->B))->A)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))))
        ==> ?t. FINITE t /\ t SUBSET k /\
                !t'. FINITE t' /\ t SUBSET t' /\ t' SUBSET k
                     ==> tensor_module_map r (J,S) (J,S) (\a. a)
                           ((e:(K->bool)->(K->B)->(K->B)) t') z = z`
  (MP_TAC o SPEC `z:((A#(K->B))->A)->bool`) THENL
   [MP_TAC(ISPECL
     [`FST(tensor_module r
            (J:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B))))`;
      `\z. ?t. FINITE t /\ t SUBSET k /\
               !t'. FINITE t' /\ t SUBSET t' /\ t' SUBSET k
                    ==> tensor_module_map r
                          (J:A group#(A->A->A),
                           S:(K->B)group#(A->(K->B)->(K->B))) (J,S) (\a. a)
                          ((e:(K->bool)->(K->B)->(K->B)) t') z = z`;
      `{pure_tensor r
         (J:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B))) a x |
        a,x | a IN group_carrier(FST J) /\ x IN group_carrier(FST S)}`]
     SUBGROUP_GENERATED_INDUCT_STRONG) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`;
      `S:(K->B)group#(A->(K->B)->(K->B))`]
     SUBGROUP_GENERATED_PURE_TENSOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:((A#(K->B))->A)->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `x:K->B` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC
       `{i | i IN k /\
             ~((x:K->B) i = group_id(FST((M:K->B group#(A->B->B)) i)))}` THEN
      ASM_SIMP_TAC[] THEN SET_TAC[];
      EXISTS_TAC `{}:K->bool` THEN REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
      X_GEN_TAC `t':K->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "maps" (MP_TAC o SPEC `t':K->bool`) THEN
      ASM_REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
      X_GEN_TAC `w:((A#(K->B))->A)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t:K->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `t:K->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t':K->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "maps" (MP_TAC o SPEC `t':K->bool`) THEN
      ASM_REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`w1:((A#(K->B))->A)->bool`; `w2:((A#(K->B))->A)->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `t1:K->bool` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `t2:K->bool` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `t1 UNION t2:K->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      X_GEN_TAC `t':K->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "maps" (MP_TAC o SPEC `t':K->bool`) THEN
      ASM_REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:K->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `t:K->bool`)))) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`;
    `S:(K->B)group#(A->(K->B)->(K->B))`; `J:A group#(A->A->A)`;
    `product_module t (M:K->B group#(A->B->B))`; `J:A group#(A->A->A)`;
    `S:(K->B)group#(A->(K->B)->(K->B))`; `\a:A. a`;
    `RESTRICTION (t:K->bool):(K->B)->(K->B)`; `\a:A. a`;
    `(e:(K->bool)->(K->B)->(K->B)) t`] TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((A#(K->B))->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `tensor_module_map r
     (J:A group#(A->A->A),S:(K->B)group#(A->(K->B)->(K->B)))
     (J,product_module t (M:K->B group#(A->B->B))) (\a. a) (RESTRICTION t)
     z =
    group_id(FST(tensor_module r (J,product_module t M)))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`;
      `product_module t (M:K->B group#(A->B->B))`; `J:A group#(A->A->A)`;
      `S:(K->B)group#(A->(K->B)->(K->B))`; `\a:A. a`;
      `(e:(K->bool)->(K->B)->(K->B)) t`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    SIMP_TAC[group_homomorphism]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`;
    `S:(K->B)group#(A->(K->B)->(K->B))`; `J:A group#(A->A->A)`;
    `product_module t (M:K->B group#(A->B->B))`; `\a:A. a`;
    `RESTRICTION (t:K->bool):(K->B)->(K->B)`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1) THEN
  SUBGOAL_THEN `flat_module r (product_module t (M:K->B group#(A->B->B)))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[flat_module] THEN DISCH_THEN(MP_TAC o SPEC `j:A->bool`) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `j:A->bool`; `S:(K->B)group#(A->(K->B)->(K->B))`;
    `product_module t (M:K->B group#(A->B->B))`;
    `RESTRICTION (t:K->bool):(K->B)->(K->B)`] lemma) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((A#(K->B))->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "restr" (MP_TAC o SPEC `t:K->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Base change preserves flatness: for a ring homomorphism h: r -> s and a   *)
(* flat r-module M the s-module base_change_module (r,s) h M is flat. By the *)
(* cancellation isomorphism N (x)_s (s (x)_r M) ~= N (x)_r M                 *)
(* (TENSOR_MODULE_BASE_CHANGE_CANCEL of Algebra/tensor.ml), tensoring it     *)
(* with a monomorphism of s-modules is tensoring M over r with that          *)
(* monomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->B) (M:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module r M /\ flat_module r M
        ==> flat_module s (base_change_module (r,s) h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM;
               MODULE_BASE_CHANGE_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`N':B group#(B->B->B)`; `N:B group#(B->B->B)`; `u:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N':B group#(B->B->B)`;
                 `M:C group#(A->C->C)`]
                (REWRITE_RULE[restrict_scalars]
                   TENSOR_MODULE_BASE_CHANGE_CANCEL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:B group#(B->B->B)`;
                 `M:C group#(A->C->C)`]
                (REWRITE_RULE[restrict_scalars]
                   TENSOR_MODULE_BASE_CHANGE_CANCEL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `module r (FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)) /\
    module r (FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a)) /\
    module_homomorphism r
     ((FST N',\a. SND N' (h a)),(FST N,\a. SND N (h a))) (u:B->B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(N':B group#(B->B->B))`; `SND(N':B group#(B->B->B))`]
                    MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(N:B group#(B->B->B))`; `SND(N:B group#(B->B->B))`]
                    MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism r
     ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
      (FST N,\a. SND (N:B group#(B->B->B)) (h a))) (u:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_INJECTIVE]) THEN
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:C group#(A->C->C)`;
    `(FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a))`;
    `(FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a))`;
    `u:B->B`] FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a))`;
    `M:C group#(A->C->C)`;
    `(FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a))`;
    `M:C group#(A->C->C)`; `u:B->B`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `N':B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (M:C group#(A->C->C))`;
    `N:B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (M:C group#(A->C->C))`;
    `u:B->B`; `\x:(B#C->A)->bool. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                       M:C group#(A->C->C)),
      (FST(tensor_module s (N',base_change_module (r,s) h M)),
       \a. SND(tensor_module s (N',base_change_module (r,s) h M)) (h a)))
     (g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)) /\
    module_homomorphism r
     ((FST(tensor_module s (N',base_change_module (r,s) h M)),
       \a. SND(tensor_module s (N',base_change_module (r,s) h M)) (h a)),
      (FST(tensor_module s (N:B group#(B->B->B),
                            base_change_module (r,s) h M)),
       \a. SND(tensor_module s (N,base_change_module (r,s) h M)) (h a)))
     (tensor_module_map s (N',base_change_module (r,s) h M)
       (N,base_change_module (r,s) h M) (u:B->B) (\x. x)) /\
    module_homomorphism r
     (tensor_module r ((FST N,\a. SND N (h a)),M),
      (FST(tensor_module s (N,base_change_module (r,s) h M)),
       \a. SND(tensor_module s (N,base_change_module (r,s) h M)) (h a)))
     (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[restrict_scalars]
       MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE) THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[restrict_scalars]
       MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE) THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. m IN group_carrier(FST(M:C group#(A->C->C)))
         ==> pure_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),M)
              (ring_1 s) m IN
             group_carrier(FST(tensor_module r (algebra_module (r,s) h,M)))) /\
    (!p. p IN group_carrier(FST(N':B group#(B->B->B)))
         ==> (u:B->B) p IN group_carrier(FST(N:B group#(B->B->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                     `M:C group#(A->C->C)`] PURE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1];
      FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> concl th =
          `module_homomorphism s (N':B group#(B->B->B),N) (u:B->B)`)) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
              ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
               M:C group#(A->C->C))))
        ==> tensor_module_map s (N',base_change_module (r,s) h M)
             (N:B group#(B->B->B),base_change_module (r,s) h M)
             (u:B->B) (\x. x)
             ((g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)) x) =
            (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
             (tensor_module_map r ((FST N',\a. SND N' (h a)),M)
               ((FST N,\a. SND N (h a)),M) u (\x. x) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `(FST(tensor_module s (N:B group#(B->B->B),
            base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))),
       \a. SND(tensor_module s (N,base_change_module (r,s) h M)) (h a))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                          M:C group#(A->C->C))`;
        `(FST(tensor_module s (N':B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))),
          \a. SND(tensor_module s (N',base_change_module (r,s) h M)) (h a))`;
        `(FST(tensor_module s (N:B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))),
          \a. SND(tensor_module s (N,base_change_module (r,s) h M)) (h a))`;
        `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`;
        `tensor_module_map s
          (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                 (M:C group#(A->C->C)))
          (N:B group#(B->B->B),base_change_module (r,s) h M)
          (u:B->B) (\x. x)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                          M:C group#(A->C->C))`;
        `tensor_module r ((FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a)),
                          M:C group#(A->C->C))`;
        `(FST(tensor_module s (N:B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (M:C group#(A->C->C)))),
          \a. SND(tensor_module s (N,base_change_module (r,s) h M)) (h a))`;
        `tensor_module_map r
          ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
           M:C group#(A->C->C))
          ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),M) (u:B->B) (\x. x)`;
        `g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = tensor_module_map s
         (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                (M:C group#(A->C->C)))
         (N:B group#(B->B->B),base_change_module (r,s) h M) (u:B->B)
         (\x. x)` THEN
  ABBREV_TAC
   `w' = tensor_module_map r
          ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
           M:C group#(A->C->C))
          ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),M) (u:B->B)
          (\x. x)` THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                       (M:C group#(A->C->C)))))
        ==> (f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z IN
            group_carrier(FST(tensor_module r
              ((FST N',\a. SND N' (h a)),M)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) =
        `f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                LEFT_TENSOR_MODULE; restrict_scalars; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(tensor_module r
              ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
               M:C group#(A->C->C))))
        ==> (w':((B#C->A)->bool)->((B#C->A)->bool)) y IN
            group_carrier(FST(tensor_module r
              ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),M)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        let c,args = strip_comb(concl th) in
        is_const c && fst(dest_const c) = "module_homomorphism" &&
        last args = `w':((B#C->A)->bool)->((B#C->A)->bool)`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                       (M:C group#(A->C->C)))))
        ==> (w:((B#((B#C->A)->bool)->B)->bool)->
               ((B#((B#C->A)->bool)->B)->bool)) z =
            (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
             ((w':((B#C->A)->bool)->((B#C->A)->bool))
               ((f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B#((B#C->A)->bool)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `z = (g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
           ((f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z1:(B#((B#C->A)->bool)->B)->bool`;
                       `z2:(B#((B#C->A)->bool)->B)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `(w:((B#((B#C->A)->bool)->B)->bool)->((B#((B#C->A)->bool)->B)->bool)) z1 =
    w z2` THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z1 = f1 z2`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_INJECTIVE] o check (fun th -> rand(concl th) =
        `w':((B#C->A)->bool)->((B#C->A)->bool)`)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM
     `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`) THEN
    ASM_SIMP_TAC[]]);;
