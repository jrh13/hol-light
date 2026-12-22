(* ========================================================================= *)
(* Modules with a group action (G-modules).                                  *)
(*                                                                           *)
(* A G-module over a commutative ring r is a module M over r, a pair as in   *)
(* Algebra/modules.ml, with an action act of a group G on its carrier by     *)
(* module homomorphisms (group_module r G M act; act g x is g x). This is a  *)
(* module over the group ring r[G], given without that ring, and for the     *)
(* ring of integers a G-module in the usual sense (Serre, Local Fields;      *)
(* Brown, Cohomology of Groups; Neukirch-Schmidt-Wingberg, Cohomology of     *)
(* Number Fields). A homomorphism of G-modules is a module homomorphism f    *)
(* with f(g x) = g (f x) (group_module_homomorphism r G (M,N) (act,act') f), *)
(* and an isomorphism of G-modules is one that is a module isomorphism. A    *)
(* subgroup h of G is a set, and a module for h is a module for              *)
(* subgroup_generated G h. The group of a module is written                  *)
(* multiplicatively, as in Algebra/modules.ml; the comments write it         *)
(* additively.                                                               *)
(*                                                                           *)
(* The file has G-submodules, products, direct sums and quotients, and the   *)
(* module of homomorphisms with the action by conjugation; the invariants    *)
(* M^G (group_invariants), and the invariants of a normal subgroup N as a    *)
(* module for G/N; the norm of a finite group (group_module_norm) and the    *)
(* relative norm of a subgroup of finite index; reduction modulo n of        *)
(* G-modules over the integers; co-induced modules (group_coinduced) with    *)
(* Frobenius reciprocity, the trace and the short exact sequence of the      *)
(* dimension shift (GROUP_DIMENSION_SHIFT_SHORT_EXACT); the decomposition of *)
(* a module into co-induced modules (GROUP_MODULE_DECOMPOSITION_COINDUCED);  *)
(* and permutation modules.                                                  *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;

(* ------------------------------------------------------------------------- *)
(* G-modules. For a group G and a module M over r, group_module r G M act    *)
(* says that act is an action of G on the carrier of M (group_action of      *)
(* Library/grouptheory.ml) and that every act g is a module homomorphism     *)
(* from M to M; then g^-1 acts as the inverse of g. GROUP_MODULE_ACTION has  *)
(* the laws one by one, and GROUP_MODULE is the definition in that form. The *)
(* trivial action makes every module a G-module; a homomorphism chi from G   *)
(* to the units of r makes r a G-module by g a = chi(g) a, and twists the    *)
(* action of any G-module to x |-> chi(g) (g x); and every G-module is one   *)
(* over the integers.                                                        *)
(* ------------------------------------------------------------------------- *)

let group_module = new_definition
 `group_module (r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B) <=>
        module r M /\
        group_action G (group_carrier(FST M)) act /\
        !g. g IN group_carrier G ==> module_homomorphism r (M,M) (act g)`;;

let GROUP_MODULE_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module r M /\
            (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> act g x IN group_carrier(FST M)) /\
            (!x. x IN group_carrier(FST M) ==> act (group_id G) x = x) /\
            (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                     x IN group_carrier(FST M)
                     ==> act (group_mul G g h) x = act g (act h x)) /\
            (!g x y. g IN group_carrier G /\ x IN group_carrier(FST M) /\
                     y IN group_carrier(FST M)
                     ==> act g (group_mul (FST M) x y) =
                         group_mul (FST M) (act g x) (act g y)) /\
            (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> act g (group_inv (FST M) x) =
                       group_inv (FST M) (act g x)) /\
            (!g. g IN group_carrier G
                 ==> act g (group_id(FST M)) = group_id(FST M)) /\
            (!g a x. g IN group_carrier G /\ a IN ring_carrier r /\
                     x IN group_carrier(FST M)
                     ==> act g (SND M a x) = SND M a (act g x))`,
  REWRITE_TAC[group_module; group_action; module_homomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE])
  THEN ASM_SIMP_TAC[]);;

let GROUP_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act <=>
        module r M /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x IN group_carrier(FST M)) /\
        (!x. x IN group_carrier(FST M) ==> act (group_id G) x = x) /\
        (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                 x IN group_carrier(FST M)
                 ==> act (group_mul G g h) x = act g (act h x)) /\
        (!g x y. g IN group_carrier G /\ x IN group_carrier(FST M) /\
                 y IN group_carrier(FST M)
                 ==> act g (group_mul (FST M) x y) =
                     group_mul (FST M) (act g x) (act g y)) /\
        (!g a x. g IN group_carrier G /\ a IN ring_carrier r /\
                 x IN group_carrier(FST M)
                 ==> act g (SND M a x) = SND M a (act g x))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    ASM_REWRITE_TAC[group_module; group_action; module_homomorphism;
                    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_IMP_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act ==> module r M`,
  SIMP_TAC[group_module]);;

let GROUP_MODULE_IMP_GROUP_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> group_action G (group_carrier(FST M)) act`,
  SIMP_TAC[group_module]);;

let GROUP_MODULE_ACTION_MUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g h x.
        group_module r G M act /\
        g IN group_carrier G /\ h IN group_carrier G /\
        x IN group_carrier(FST M)
        ==> act (group_mul G g h) x = act g (act h x)`,
  SMT_TAC[GROUP_MODULE_ACTION]);;

let GROUP_MODULE_ACTION_INV = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g x.
        group_module r G M act /\ g IN group_carrier G /\
        x IN group_carrier(FST M)
        ==> act (group_inv G g) (act g x) = x /\
            act g (act (group_inv G g) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G (group_inv G g) g) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G g) (g:K) = group_id G`
    SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LINV];
    TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G g (group_inv G g)) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (g:K) (group_inv G g) = group_id G`
    SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

let GROUP_MODULE_IMP_ABELIAN_GROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act ==> abelian_group(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; group_module; FST] THEN
  MESON_TAC[MODULE_IMP_ABELIAN_GROUP]);;

let GROUP_MODULE_TRIVIAL = prove
 (`!r G (M:B group#(A->B->B)).
        module r M ==> group_module r (G:K group) M (\g x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM; group_module; group_action; FST] THEN
  SIMP_TAC[MODULE_HOMOMORPHISM_ID]);;

let GROUP_MODULE_RING_CHARACTER = prove
 (`!(k:K ring) (G:H group) (chi:H->K).
        group_homomorphism(G,unit_group k) chi
        ==> group_module k G (ring_additive_group k,ring_mul k)
                             (\g. ring_mul k (chi g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> (chi:H->K) g IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action; module_homomorphism;
              GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; FST] THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_LID; RING_1;
               RING_MUL_RZERO; RING_ADD_LDISTRIB; GROUP_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_SYM]);;

let GROUP_MODULE_CHARACTER_TWIST = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) (chi:K->A).
        group_module k G M act /\ group_homomorphism(G,unit_group k) chi
        ==> group_module k G M (\g x. SND M (chi g) (act g x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> (chi:K->A) g IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_SMUL_GEN th) THEN
    ASSUME_TAC(MATCH_MP MODULE_MUL_SMUL_GEN th) THEN
    ASSUME_TAC(MATCH_MP MODULE_1_SMUL_GEN th)) THEN
  ASM_SIMP_TAC[group_module; group_action] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. SND (M:B group#(A->B->B)) ((chi:K->A) g) ((act:K->B->B) g x)) =
    SND M (chi g) o act g`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `M:B group#(A->B->B)` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN
  UNDISCH_TAC `group_module k G (M:B group#(A->B->B)) (act:K->B->B)` THEN
  ASM_SIMP_TAC[group_module]);;

let GROUP_MODULE_ZMODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
     group_module r G M act
     ==> group_module integer_ring G (zmodule(FST M)) act`,
  REWRITE_TAC[zmodule] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
  REWRITE_TAC[group_module; FST] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[zmodule] MODULE_ZMODULE] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
  ASM_SIMP_TAC[REWRITE_RULE[zmodule] MODULE_ZMODULE] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
  EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* G-submodules: the submodules that are stable under the action             *)
(* (group_submodule). A G-submodule s of M is a G-module under the same      *)
(* action, as the module module_on M s. The trivial submodule and M are      *)
(* G-submodules, and so are the intersection and the sum of two              *)
(* G-submodules, the multiples a M for a scalar a, and the span of a set     *)
(* whose elements the action takes into the span. The G-submodules of        *)
(* module_on M s are the G-submodules of M inside s.                         *)
(* ------------------------------------------------------------------------- *)

let group_submodule = new_definition
 `group_submodule (r:A ring) (G:K group) (M:B group#(A->B->B))
                  (act:K->B->B) s <=>
        submodule r M s /\
        !g x. g IN group_carrier G /\ x IN s ==> act g x IN s`;;

let GROUP_SUBMODULE_IMP_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_submodule r G M act s ==> s subgroup_of FST M`,
  SIMP_TAC[group_submodule; submodule]);;

let GROUP_SUBMODULE_IMP_GROUP_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\ group_submodule r G M act s
        ==> group_module r G (module_on M s) act`,
  PURE_REWRITE_TAC[module_on] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `s:B->bool`] THEN
  REWRITE_TAC[group_submodule] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  ASM_SIMP_TAC[group_module; group_action; MODULE_SUBMODULE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated (V:B group) s,(e:A->B->B))`;
                 `(V:B group,e:A->B->B)`; `s:B->bool`; `(act:K->B->B) g`]
    (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`; `(V:B group,e:A->B->B)`;
                 `s:B->bool`; `(act:K->B->B) g`]
    (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE)) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[group_module]);;

let GROUP_SUBMODULE_TRIVIAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> group_submodule r G M act {group_id(FST M)} /\
            group_submodule r G M act (group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[group_submodule; SUBMODULE_TRIVIAL; SUBMODULE_CARRIER] THEN
  SIMP_TAC[IN_SING] THEN ASM_MESON_TAC[]);;

let GROUP_SUBMODULE_INTER = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s t.
        group_submodule r G M act s /\ group_submodule r G M act t
        ==> group_submodule r G M act (s INTER t)`,
  SIMP_TAC[group_submodule; SUBMODULE_INTER; IN_INTER]);;

let GROUP_SUBMODULE_SETMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s t.
        group_module r G M act /\
        group_submodule r G M act s /\ group_submodule r G M act t
        ==> group_submodule r G M act (group_setmul (FST M) s t)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `s:B->bool`; `t:B->bool`] THEN
  REWRITE_TAC[group_submodule] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`(act:K->B->B) g x'`; `(act:K->B->B) g y`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(x':B) IN group_carrier V /\ (y:B) IN group_carrier V`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]);;

let GROUP_SUBMODULE_MODULE_SPAN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\
        (!g x. g IN group_carrier G /\ x IN s /\ x IN group_carrier(FST M)
               ==> act g x IN module_span r M s)
        ==> group_submodule r G M act (module_span r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `s:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[group_submodule; SUBMODULE_MODULE_SPAN] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span (r:A ring) (V,e:A->B->B) s SUBSET
    {x:B | x IN group_carrier V /\ act (g:K) x IN module_span r (V,e) s}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`V:B group`; `e:A->B->B`] THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
      UNDISCH_TAC
       `group_module (r:A ring) (G:K group) (V:B group,e:A->B->B)
                     (act:K->B->B)` THEN
      ASM_SIMP_TAC[group_module; ETA_AX];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ASM SET_TAC[]]);;

let GROUP_SUBMODULE_OF_SUBMODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s t.
        group_submodule r G M act s
        ==> (group_submodule r G (module_on M s) act t <=>
             group_submodule r G M act t /\ t SUBSET s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_submodule; submodule; module_on;
              SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONV_TAC TAUT);;

let GROUP_SUBMODULE_IMAGE_SMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) a.
        group_module r G M act /\ a IN ring_carrier r
        ==> group_submodule r G M act
             (IMAGE (SND M a) (group_carrier(FST M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `a:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMAGE_SMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(act:K->B->B) g x` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms of G-modules: the module homomorphisms that commute with    *)
(* the actions (group_module_homomorphism r G (M,N) (act,act') f; usually    *)
(* called G-homomorphisms). The property depends only on the values of f on  *)
(* the carrier of M. Homomorphisms of G-modules are closed under composition *)
(* and under the pointwise operations of the target; multiplication by an    *)
(* integer or by a scalar is one from M to M; kernels and images are         *)
(* G-submodules; a homomorphism restricts to module_on M s, and to           *)
(* module_on N t when its values lie in t; and a homomorphism whose image    *)
(* lies in that of a monomorphism u factors through u.                       *)
(* ------------------------------------------------------------------------- *)

let group_module_homomorphism = new_definition
 `group_module_homomorphism (r:A ring) (G:K group)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
        (f:B->C) <=>
        module_homomorphism r (M,N) f /\
        !g x. g IN group_carrier G /\ x IN group_carrier(FST M)
              ==> f(act g x) = act' g (f x)`;;

let GROUP_MODULE_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module_homomorphism r G (M,N) (act,act') f
        ==> module_homomorphism r (M,N) f`,
  SIMP_TAC[group_module_homomorphism]);;

let GROUP_MODULE_HOMOMORPHISM_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f
    g x.
        group_module_homomorphism r G (M,N) (act,act') f /\
        g IN group_carrier G /\ x IN group_carrier(FST M)
        ==> f(act g x) = act' g (f x)`,
  SIMP_TAC[group_module_homomorphism]);;

let GROUP_MODULE_HOMOMORPHISM_EQ = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f f'.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x)
        ==> group_module_homomorphism r G (M,N) (act,act') f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `f:B->C`; `f':B->C`]
      MODULE_HOMOMORPHISM_EQ) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_module];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) g x IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module; group_action]; ASM_SIMP_TAC[]]]);;

let GROUP_MODULE_HOMOMORPHISM_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act
        ==> (group_module_homomorphism r G (M,N) (act,act')
               (RESTRICTION (group_carrier(FST M)) f) <=>
             group_module_homomorphism r G (M,N) (act,act') f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_RESTRICTION;
               RESTRICTION]);;

let GROUP_MODULE_HOMOMORPHISM_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module_homomorphism r G (M,M) (act,act) (\x. x)`,
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_ID]);;

let GROUP_MODULE_HOMOMORPHISM_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act:K->B->B) act' act'' f g.
        group_module_homomorphism r G (M,N) (act,act') f /\
        group_module_homomorphism r G (N,P) (act',act'') g
        ==> group_module_homomorphism r G (M,P) (act,act'') (g o f)`,
  REWRITE_TAC[group_module_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(f:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `module_homomorphism r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)) f`)) THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_HOMOMORPHISM_OPERATIONS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        group_module r G N act'
        ==> group_module_homomorphism r G (M,N) (act,act')
              (\x. group_id(FST N)) /\
            (!h. group_module_homomorphism r G (M,N) (act,act') h
                 ==> group_module_homomorphism r G (M,N) (act,act')
                       (\x. group_inv (FST N) (h x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(W:C group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; FST] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`;
                     `(W:C group,e':A->C->C)`] MODULE_HOMOMORPHISM_ZERO) THEN
      ASM_REWRITE_TAC[FST];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `h:B->C` THEN REWRITE_TAC[group_module_homomorphism; FST] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `W:C group` THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
      ASM_SMT_TAC[module_homomorphism];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:B->C)((e:A->B->B) a x) = e' a (h x) /\
                    h x IN group_carrier W`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[module_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER;
                      FST];
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_INV
          (ASSUME `module r (W:C group,e':A->C->C)`)) THEN
        ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:B->C) x IN group_carrier W` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_GROUP_MUL = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' u1 u2.
        group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u1 /\
        group_module_homomorphism r G (M,N) (act,act') u2
        ==> group_module_homomorphism r G (M,N) (act,act')
              (\y. group_mul (FST N) (u1 y) (u2 y))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN
    ASM_SMT_TAC[group_module];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring) (N:C group#(A->C->C),N)
        ((act':K->C->C) g)`
    MP_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]]);;

let GROUP_MODULE_HOMOMORPHISM_GROUP_DIV = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C)) act act' f g.
        group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        group_module_homomorphism r G (M,N) (act,act') g
        ==> group_module_homomorphism r G (M,N) (act,act')
              (\x. group_div (FST N) (f x) (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
            (g:B->C) x IN group_carrier(FST N)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_INV]);;

let GROUP_MODULE_HOMOMORPHISM_ZPOWERING = prove
 (`!r (G:K group) (M:B group#(A->B->B)) act k.
        group_module r G M act
        ==> group_module_homomorphism r G (M,M) (act,act)
              (\x. group_zpow (FST M) x k)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `k:int`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism; FST] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_ZPOWERING] THEN CONJ_TAC THENL
   [MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:B group`; `V:B group`; `(act:K->B->B) g`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
      REWRITE_TAC[module_homomorphism] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let GROUP_MODULE_HOMOMORPHISM_SMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) a.
        group_module r G M act /\ a IN ring_carrier r
        ==> group_module_homomorphism r G (M,M) (act,act) (SND M a)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `a:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[group_module_homomorphism; module_homomorphism; FST] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL; MODULE_SMUL_SMUL_SYM]);;

let GROUP_SUBMODULE_GROUP_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f
        ==> group_submodule r G M act (group_kernel (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`; `f:B->C`] THEN
  REWRITE_TAC[group_module_homomorphism; group_submodule; FST] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
    ASM_SMT_TAC[GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (G:K group) (V,e:A->B->B) (act:K->B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (G:K group) (W,e':A->C->C) (act':K->C->C)`)) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let GROUP_SUBMODULE_GROUP_IMAGE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') f
        ==> group_submodule r G N act' (group_image (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`; `f:B->C`] THEN
  REWRITE_TAC[group_module_homomorphism; group_submodule; FST] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    ASM_SMT_TAC[GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (G:K group) (V,e:A->B->B) (act:K->B->B)`)) THEN
  REWRITE_TAC[group_image; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(act':K->C->C) g (f y) = f((act:K->B->B) g y)` SUBST1_TAC
  THENL [ASM_SIMP_TAC[]; MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' t f.
        group_module_homomorphism r G (M,N) (act,act') f /\
        IMAGE f (group_carrier(FST M)) SUBSET t
        ==> group_module_homomorphism r G (M,module_on N t) (act,act') f`,
  REWRITE_TAC[group_module_homomorphism; module_on] THEN
  SIMP_TAC[PURE_REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE]);;

let GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' s f.
        group_module_homomorphism r G (M,N) (act,act') f
        ==> group_module_homomorphism r G (module_on M s,N) (act,act') f`,
  REWRITE_TAC[group_module_homomorphism; module_on; FST] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_FROM_SUBMODULE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]]);;

let GROUP_MODULE_HOMOMORPHISM_FACTOR = prove
 (`!r G (P:C group#(A->C->C)) (actP:K->C->C) (M:B group#(A->B->B)) actM
    (N:D group#(A->D->D)) actN u w.
        group_module r G P actP /\ group_module r G M actM /\
        group_module_homomorphism r G (M,N) (actM,actN) u /\
        module_monomorphism r (M,N) u /\
        group_module_homomorphism r G (P,N) (actP,actN) w /\
        IMAGE w (group_carrier(FST P)) SUBSET IMAGE u (group_carrier(FST M))
        ==> ?f. group_module_homomorphism r G (P,M) (actP,actM) f /\
                !x. x IN group_carrier(FST P) ==> u(f x) = w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
        (concl th))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?f. !x. x IN group_carrier(FST(P:C group#(A->C->C)))
            ==> (f:C->B) x IN group_carrier(FST(M:B group#(A->B->B))) /\
                (u:B->D)(f x) = (w:C->D) x`
  (X_CHOOSE_TAC `f:C->B`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_MESON_TAC[];
    EXISTS_TAC `f:C->B` THEN ASM_SIMP_TAC[]] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> concl th = t)))
   [`group_module r G (P:C group#(A->C->C)) (actP:K->C->C)`;
    `group_module r G (M:B group#(A->B->B)) (actM:K->B->B)`] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_module_homomorphism; module_homomorphism;
                   GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> concl th = t)))
   [`group_module_homomorphism r G
      (M:B group#(A->B->B),N:D group#(A->D->D)) (actM:K->B->B,actN:K->D->D)
      (u:B->D)`;
    `group_module_homomorphism r G
      (P:C group#(A->C->C),N:D group#(A->D->D)) (actP:K->C->C,actN:K->D->D)
      (w:C->D)`] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
      check (fun th -> concl th = t)))
   [`module r (P:C group#(A->C->C))`; `module r (M:B group#(A->B->B))`] THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms of G-modules: the homomorphisms of G-modules that are        *)
(* isomorphisms of modules. There is no constant for them: a statement has   *)
(* the two conjuncts group_module_homomorphism r G (M,N) (act,act') f and    *)
(* module_isomorphism r (M,N) f. Composites and inverses of isomorphisms of  *)
(* G-modules are isomorphisms of G-modules, and a function that is inverse   *)
(* to a homomorphism of G-modules is one; two G-modules with trivial groups  *)
(* are isomorphic; and an injective function from the carrier of a G-module  *)
(* into any type carries the structure to that type.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_ISOMORPHISM_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act:K->B->B) act' act'' f g.
     group_module_homomorphism r G (M,N) (act,act') f /\
     module_isomorphism r (M,N) f /\
     group_module_homomorphism r G (N,P) (act',act'') g /\
     module_isomorphism r (N,P) g
     ==> group_module_homomorphism r G (M,P) (act,act'') (g o f) /\
         module_isomorphism r (M,P) (g o f)`,
  SMT_TAC[GROUP_MODULE_HOMOMORPHISM_COMPOSE; MODULE_ISOMORPHISM_COMPOSE]);;

let GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        module_isomorphism r (M,N) f
        ==> ?g. group_module_homomorphism r G (N,M) (act',act) g /\
                module_isomorphism r (N,M) g /\
                (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
                (!y. y IN group_carrier(FST N) ==> f(g y) = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:C->B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC [`h:K`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `g:C->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th ->
      concl th = `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  SUBGOAL_THEN `(act':K->C->C) h y = f((act:K->B->B) h ((g:C->B) y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_INVERSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) f g.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        (!y. y IN group_carrier(FST N)
             ==> g y IN group_carrier(FST M) /\ f(g y) = y) /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x)
        ==> group_module_homomorphism r G (N,M) (act',act) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `f:B->C`; `g:C->B`]
                  MODULE_ISOMORPHISM_INVERSE) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_ISOMORPHISM; GROUP_ISOMORPHISM] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        EQ_TAC THENL
         [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ASM_SMT_TAC[]];
        ASM_SMT_TAC[]];
      SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    MAP_EVERY X_GEN_TAC [`h:K`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act':K->C->C) h y = (f:B->C)((act:K->B->B) h ((g:C->B) y))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

let GROUP_MODULE_ISOMORPHISM_TRIVIAL = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        group_module r G M act /\ group_module r G N act' /\
        trivial_group(FST M) /\ trivial_group(FST N)
        ==> ?f. group_module_homomorphism r G (M,N) (act,act') f /\
                module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`] THEN
  STRIP_TAC THEN EXISTS_TAC `\x:B. group_id(W:C group)` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`;
                 `(W:C group,e':A->C->C)`] MODULE_HOMOMORPHISM_ZERO) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r (V:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_module_homomorphism; FST;
               MODULE_ISOMORPHISM_GROUP_ISOMORPHISM] THEN
  REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_SIMP_TAC[GROUP_MONOMORPHISM_FROM_TRIVIAL_GROUP;
               GROUP_EPIMORPHISM_TO_TRIVIAL_GROUP] THEN
  ASM_SMT_TAC[module_homomorphism]);;

let GROUP_MODULE_ISOMORPHIC_COPY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (f:B->C).
        group_module r G M act /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               f x = f y ==> x = y)
        ==> ?(N:C group#(A->C->C)) act'.
               group_module r G N act' /\
               group_module_homomorphism r G (M,N) (act,act') f /\
               module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `f:B->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:C->B`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def] o
    check (fun th ->
      concl th = `module (r:A ring) (V:B group,e:A->B->B)`)) THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->B`; `V:B group`; `IMAGE (f:B->C) (group_carrier V)`;
    `(f:B->C)(group_id V)`; `\y. (f:B->C)(group_inv V ((g:C->B) y))`;
    `\y1 y2. (f:B->C)(group_mul V ((g:C->B) y1) (g y2))`]
   CREATE_ISOMORPHIC_COPY_OF_GROUP) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_ID; FORALL_IN_IMAGE] THEN
  ABBREV_TAC
   `W = group(IMAGE (f:B->C) (group_carrier V),f(group_id V),
              (\y. f(group_inv V ((g:C->B) y))),
              (\y1 y2. f(group_mul V (g y1) (g y2))))` THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`W:C group`; `\a:A y. (f:B->C)((e:A->B->B) a ((g:C->B) y))`;
    `\s:K y. (f:B->C)((act:K->B->B) s ((g:C->B) y))`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_module; module_def; group_action;
                  group_module_homomorphism;
                  MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM
                   (ASSUME `module (r:A ring) (V:B group,e:A->B->B)`);
                  module_homomorphism; FORALL_IN_IMAGE; FUN_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
  ASM_SIMP_TAC[abelian_group; FORALL_IN_IMAGE; GROUP_HOMOMORPHISM; SUBSET;
               FUN_IN_IMAGE; GROUP_MUL; GROUP_INV; GROUP_ID] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_MUL; GROUP_INV; GROUP_ID; RING_ADD;
               RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Change of group. A G-module is a module for G' along a homomorphism i     *)
(* from G' to G, with g acting as i(g), and a homomorphism of G-modules      *)
(* stays one. In particular a G-module is a module for every subgroup of G:  *)
(* for a subset h of G the group is subgroup_generated G h, and the action   *)
(* is the same function act. An action of G that is trivial on the kernel of *)
(* an epimorphism p from G onto D gives an action of D, in which d acts as a *)
(* chosen g with p(g) = d, so that p(g) acts as g.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PULLBACK = prove
 (`!r G (Gv:E group) (M:B group#(A->B->B)) (act:H->B->B) (i:E->H).
        group_module r G M act /\ group_homomorphism(Gv,G) i
        ==> group_module r Gv M (\g. act (i g))`,
  REWRITE_TAC[group_module; group_action; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  SMT_TAC[]);;

let GROUP_MODULE_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act
        ==> group_module r (subgroup_generated G h) M act`,
  REWRITE_TAC[group_module; group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let GROUP_MODULE_HOMOMORPHISM_PULLBACK = prove
 (`!r G Gv (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'
    (i:E->K) f.
        group_module_homomorphism r G (M,N) (act,act') f /\
        group_homomorphism(Gv,G) i
        ==> group_module_homomorphism r Gv (M,N)
              ((\g. act (i g)),(\g. act' (i g))) f`,
  REWRITE_TAC[group_module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED = prove
 (`!r G h (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module_homomorphism r G (M,N) (act,act') f
        ==> group_module_homomorphism r (subgroup_generated G h) (M,N)
              (act,act') f`,
  REWRITE_TAC[group_module_homomorphism] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let GROUP_MODULE_EPIMORPHISM_DESCENT = prove
 (`!r G (D:L group) (M:B group#(A->B->B)) (act:K->B->B) (p:K->L).
        group_module r G M act /\ group_epimorphism (G,D) p /\
        (!g x. g IN group_kernel (G,D) p /\ x IN group_carrier(FST M)
               ==> act g x = x)
        ==> group_module r D M
              (\d. act (@g. g IN group_carrier G /\ p g = d)) /\
            (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> act (@g'. g' IN group_carrier G /\ p g' = p g) x =
                       act g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] GROUP_MODULE_ACTION_INV)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier D
        ==> (@g. g IN group_carrier G /\ p g = d) IN group_carrier G /\
            (p:K->L) (@g. g IN group_carrier G /\ p g = d) = d`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:L` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `IMAGE (p:K->L) (group_carrier G) = group_carrier D` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    ABBREV_TAC `g0 = @g'. g' IN group_carrier G /\ (p:K->L) g' = p g` THEN
    SUBGOAL_THEN `(g0:K) IN group_carrier G /\ (p:K->L) g0 = p g`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g0" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(act:K->B->B) (group_mul G (group_inv G g0) g) x = x`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_LINV];
      ASM_SIMP_TAC[GROUP_INV] THEN
      DISCH_THEN(MP_TAC o AP_TERM `(act:K->B->B) g0`) THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MODULE] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `group_id D = (p:K->L)(group_id G)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[GROUP_ID]];
      MAP_EVERY X_GEN_TAC [`d1:L`; `d2:L`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul D d1 d2 =
        (p:K->L) (group_mul G (@g. g IN group_carrier G /\ p g = d1)
                              (@g. g IN group_carrier G /\ p g = d2))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[GROUP_MUL]]]]);;

(* ------------------------------------------------------------------------- *)
(* Products and direct sums. The product of a family of G-modules M i, for i *)
(* in k, is a G-module under the componentwise action (g x) i = g (x i),     *)
(* which is written \g x. RESTRICTION k (\i. act i g (x i)); so is the       *)
(* direct sum of the family, a G-submodule of the product, and the           *)
(* injections into the direct sum and the projections from it are            *)
(* homomorphisms of G-modules. For the product of two G-modules, where g     *)
(* takes (x,y) to (g x,g y), the projections and the injections are          *)
(* homomorphisms of G-modules, and the product of two isomorphisms of        *)
(* G-modules is one.                                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PRODUCT_MODULE = prove
 (`!r G k (M:J->B group#(A->B->B)) (act:J->K->B->B).
        (!i. i IN k ==> group_module r G (M i) (act i))
        ==> group_module r G (product_module k M)
                         (\g x. RESTRICTION k (\i. act i g (x i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> module r ((M:J->B group#(A->B->B)) i) /\
            group_action G (group_carrier(FST(M i))) ((act:J->K->B->B) i) /\
            !g. g IN group_carrier G
                ==> module_homomorphism r (M i,M i) (act i g)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  REWRITE_TAC[group_module] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN
     `(!i g x. i IN k /\ g IN group_carrier G /\
               x IN group_carrier(FST((M:J->B group#(A->B->B)) i))
               ==> (act:J->K->B->B) i g x IN group_carrier(FST(M i))) /\
      (!i x. i IN k /\ x IN group_carrier(FST(M i))
             ==> act i (group_id G) x = x) /\
      (!i g h x. i IN k /\ g IN group_carrier G /\ h IN group_carrier G /\
                 x IN group_carrier(FST(M i))
                 ==> act i (group_mul G g h) x = act i g (act i h x))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:J`) THEN
      ASM_REWRITE_TAC[group_action] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_action; product_module; PRODUCT_GROUP; FST] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:J->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MESON[IN]
     `!s (f:J->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `product_module k (M:J->B group#(A->B->B))`;
                   `M:J->B group#(A->B->B)`;
                   `\i (x:J->B). (act:J->K->B->B) i g (x i)`; `k:J->bool`]
      MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x. (act:J->K->B->B) i g (x i)) = act i g o (\x. x i)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(M:J->B group#(A->B->B)) i` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION]]);;

let GROUP_MODULE_SUM_MODULE = prove
 (`!r G k (M:I->B group#(A->B->B)) (act:I->K->B->B).
        (!i. i IN k ==> group_module r G (M i) (act i))
        ==> group_module r G (sum_module k M)
                         (\g x. RESTRICTION k (\i. act i g (x i)))`,
  let lemma = prove
   (`!k (H:I->B group) (f:I->B->B) x.
          (!i y. i IN k /\ y IN group_carrier(H i)
                 ==> f i y IN group_carrier(H i)) /\
          (!i. i IN k ==> f i (group_id(H i)) = group_id(H i)) /\
          x IN cartesian_product k (\i. group_carrier(H i)) /\
          FINITE {i | i IN k /\ ~(x i = group_id(H i))}
          ==> RESTRICTION k (\i. f i (x i)) IN
              cartesian_product k (\i. group_carrier(H i)) /\
              FINITE {i | i IN k /\
                          ~(RESTRICTION k (\i. f i (x i)) i =
                            group_id(H i))}`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:I` THEN
    ASM_CASES_TAC `(i:I) IN k` THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum_module k (M:I->B group#(A->B->B)) =
    module_on (product_module k M)
     {x | x IN cartesian_product k (\i. group_carrier(FST(M i))) /\
          FINITE {i | i IN k /\ ~(x i = group_id(FST(M i)))}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[sum_module; sum_group; module_on; product_module; FST; SND];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN
  ASM_SIMP_TAC[GROUP_MODULE_PRODUCT_MODULE] THEN
  REWRITE_TAC[group_submodule; submodule] THEN
  REWRITE_TAC[product_module; FST; SND; SUBGROUP_SUM_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `x:I->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:I->bool`; `\i:I. FST((M:I->B group#(A->B->B)) i)`;
      `\i:I. SND((M:I->B group#(A->B->B)) i) (a:A)`; `x:I->B`] lemma);
    MAP_EVERY X_GEN_TAC [`g:K`; `x:I->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:I->bool`; `\i:I. FST((M:I->B group#(A->B->B)) i)`;
      `\i:I. (act:I->K->B->B) i g`; `x:I->B`] lemma)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `i:I` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[MODULE_SMUL_GEN; MODULE_SMUL_ID_GEN]);;

let GROUP_MODULE_HOMOMORPHISM_SUM_INJECTION = prove
 (`!r G k (M:I->B group#(A->B->B)) (act:I->K->B->B) j.
        (!i. i IN k ==> group_module r G (M i) (act i))
        ==> group_module_homomorphism r G (M j,sum_module k M)
             (act j,(\g x. RESTRICTION k (\i. act i g (x i))))
             (\v. RESTRICTION k
                   (\i. if i = j then v else group_id(FST(M i))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_SUM_INJECTION THEN
    ASM_MESON_TAC[GROUP_MODULE_IMP_MODULE];
    MAP_EVERY X_GEN_TAC [`g:K`; `v:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:I` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_SUM_PROJECTION = prove
 (`!r G k (M:I->B group#(A->B->B)) (act:I->K->B->B) j.
        j IN k
        ==> group_module_homomorphism r G (sum_module k M,M j)
             ((\g x. RESTRICTION k (\i. act i g (x i))),act j)
             (\x. x j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUM_PROJECTION; RESTRICTION]);;

let GROUP_MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        group_module_homomorphism r G (prod_module M N,M)
         ((\g z. act g (FST z),act' g (SND z)),act) FST /\
        group_module_homomorphism r G (prod_module M N,N)
         ((\g z. act g (FST z),act' g (SND z)),act') SND`,
  REWRITE_TAC[group_module_homomorphism;
              MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS]);;

let GROUP_MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        group_module r G M act /\ group_module r G N act'
        ==> group_module_homomorphism r G (M,prod_module M N)
             (act,(\g z. act g (FST z),act' g (SND z)))
             (\x. x,group_id(FST N)) /\
            group_module_homomorphism r G (N,prod_module M N)
             (act',(\g z. act g (FST z),act' g (SND z)))
             (\y. group_id(FST M),y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION)) THEN
  REWRITE_TAC[group_module_homomorphism; FST; SND; PAIR_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
                 `e':A->C->C`] MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS) THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_ISOMORPHISM_PROD_MODULE = prove
 (`!r G (M1:B group#(A->B->B)) (N1:C group#(A->C->C))
    (M2:D group#(A->D->D)) (N2:E group#(A->E->E))
    (act1:K->B->B) act1' act2 act2' f1 f2.
        group_module_homomorphism r G (M1,N1) (act1,act1') f1 /\
        module_isomorphism r (M1,N1) f1 /\
        group_module_homomorphism r G (M2,N2) (act2,act2') f2 /\
        module_isomorphism r (M2,N2) f2
        ==> group_module_homomorphism r G
             (prod_module M1 M2,prod_module N1 N2)
             ((\g z. act1 g (FST z),act2 g (SND z)),
              (\g z. act1' g (FST z),act2' g (SND z)))
             (\(x,y). f1 x,f2 y) /\
            module_isomorphism r (prod_module M1 M2,prod_module N1 N2)
             (\(x,y). f1 x,f2 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:D group#(A->D->D)`;
    `N1:C group#(A->C->C)`; `N2:E group#(A->E->E)`; `f1:B->C`; `f2:D->E`]
   MODULE_ISOMORPHISM_PROD_MODULE_PAIRED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module_homomorphism])) THEN
  REWRITE_TAC[prod_module; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Quotients. For a G-submodule s of M, G acts on the quotient module M/s,   *)
(* whose elements are the cosets right_coset (FST M) s x, through            *)
(* representatives (group_module_quotient_action), with g (x + s) = g x + s. *)
(* M/s is a G-module, and 0 -> s -> M -> M/s -> 0 is a short exact sequence  *)
(* of homomorphisms of G-modules; so is 0 -> M -> N -> N/u(M) -> 0 for a     *)
(* monomorphism u of G-modules. A homomorphism f of G-modules that maps s    *)
(* into a G-submodule t of N induces the homomorphism x + s |-> f x + t from *)
(* M/s to N/t, which is written with a chosen element of the coset.          *)
(* ------------------------------------------------------------------------- *)

let group_module_quotient_action = new_definition
 `group_module_quotient_action (M:B group#(A->B->B)) s (act:K->B->B) g
                               (X:B->bool) =
        right_coset (FST M) s (act g (@x. x IN X))`;;

let GROUP_MODULE_QUOTIENT_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s g x.
        group_module r G M act /\ group_submodule r G M act s /\
        g IN group_carrier G /\ x IN group_carrier(FST M)
        ==> group_module_quotient_action M s act g
             (right_coset (FST M) s x) =
            right_coset (FST M) s (act g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_submodule] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  REWRITE_TAC[group_module_quotient_action] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `s:B->bool`; `x:B`]
                RIGHT_COSET_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = @y. y IN right_coset (FST(M:B group#(A->B->B))) s x` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RIGHT_COSET_EQ; group_div] THEN
  SUBGOAL_THEN
   `group_mul (FST M) ((act:K->B->B) g y) (group_inv (FST M) (act g x)) =
    act g (group_mul (FST(M:B group#(A->B->B))) y (group_inv (FST M) x))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[]]);;

let GROUP_MODULE_QUOTIENT_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\ group_submodule r G M act s
        ==> group_module r G (quotient_module M s)
                             (group_module_quotient_action M s act) /\
            group_carrier(FST(quotient_module M s)) =
            {right_coset (FST M) s x | x | x IN group_carrier(FST M)} /\
            group_module_homomorphism r G (M,quotient_module M s)
             (act,group_module_quotient_action M s act)
             (right_coset (FST M) s) /\
            group_module r G (module_on M s) act /\
            group_module_homomorphism r G (module_on M s,M) (act,act)
             (\x. x) /\
            short_exact_module_sequence r
             (module_on M s,M,quotient_module M s)
             ((\x. x),right_coset (FST M) s)`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) normal_subgroup_of FST(M:B group#(A->B->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(quotient_module (M:B group#(A->B->B)) s)) =
    {right_coset (FST M) s x | x | x IN group_carrier(FST M)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[quotient_module; QUOTIENT_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`]
                MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:B->bool`] GROUP_MODULE_QUOTIENT_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(M:B group#(A->B->B))) s) = s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_module] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[group_action; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ID] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `(act:K->B->B) g x` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[quotient_module; SND] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; GROUP_MUL] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN TRY(EXISTS_TAC `(act:K->B->B) g x`) THEN
      ASM_SIMP_TAC[]];
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_EPIMORPHISM_SURJECTIVE]) THEN
    ASM_SIMP_TAC[group_module_homomorphism];
    REWRITE_TAC[group_module; FST; SND] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_action] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC
          (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        ASM_SMT_TAC[group_module];
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FST]]];
    REWRITE_TAC[group_module_homomorphism; FST] THEN
    MATCH_MP_TAC
      (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID]]);;

let GROUP_MODULE_SHORT_EXACT_QUOTIENT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' u.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        module_monomorphism r (M,N) u
        ==> group_submodule r G N act' (group_image (FST M,FST N) u) /\
            group_module r G
             (quotient_module N (group_image (FST M,FST N) u))
             (group_module_quotient_action N
               (group_image (FST M,FST N) u) act') /\
            group_module_homomorphism r G
             (N,quotient_module N (group_image (FST M,FST N) u))
             (act',group_module_quotient_action N
                     (group_image (FST M,FST N) u) act')
             (right_coset (FST N) (group_image (FST M,FST N) u)) /\
            short_exact_module_sequence r
             (M,N,quotient_module N (group_image (FST M,FST N) u))
             (u,right_coset (FST N) (group_image (FST M,FST N) u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism]) THEN
  SUBGOAL_THEN
   `module (r:A ring) (M:B group#(A->B->B)) /\
    module r (N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  ABBREV_TAC
   `s = group_image (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                    (u:B->C)` THEN
  SUBGOAL_THEN
   `group_submodule r G (N:C group#(A->C->C)) (act':K->C->C) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC GROUP_SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `act:K->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(s:C->bool) normal_subgroup_of FST(N:C group#(A->C->C))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`]
      MODULE_IMP_ABELIAN_GROUP_GEN) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `s:C->bool`]
                GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[short_exact_module_sequence;
                              module_exactness]) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[group_kernel; quotient_module; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN X_GEN_TAC `x:C` THEN
  ASM_CASES_TAC `x IN group_carrier(FST(N:C group#(A->C->C)))` THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_MODULE_QUOTIENT_MAP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'
    s t f.
        group_module r G M act /\ group_module r G N act' /\
        group_submodule r G M act s /\ group_submodule r G N act' t /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        (!x. x IN s ==> f x IN t)
        ==> group_module_homomorphism r G
             (quotient_module M s,quotient_module N t)
             (group_module_quotient_action M s act,
              group_module_quotient_action N t act')
             (\X. right_coset (FST N) t (f(@x. x IN X))) /\
            (!x. x IN group_carrier(FST M)
                 ==> right_coset (FST N) t
                       (f(@y. y IN right_coset (FST M) s x)) =
                     right_coset (FST N) t (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `s:B->bool`;
                 `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
                 `t:C->bool`; `f:B->C`] MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[group_module; group_submodule; group_module_homomorphism];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (G:K group) (M:B group#(A->B->B)) act`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism]) THEN
  SUBGOAL_THEN `(f:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:B->bool`; `g:K`; `x:B`]
    GROUP_MODULE_QUOTIENT_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `t:C->bool`; `g:K`; `(f:B->C) x`]
    GROUP_MODULE_QUOTIENT_ACTION) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module of homomorphisms. G acts on hom_module r (M,N), the module of  *)
(* the module homomorphisms from M to N that are EXTENSIONAL on the carrier  *)
(* of M, by conjugation: (g f)(x) = g (f(g^-1 x)) for x in M                 *)
(* (hom_module_action). This makes it a G-module, and composition with a     *)
(* homomorphism of G-modules on either side is a homomorphism of G-modules.  *)
(* For a character chi of G, the dual module of M is a G-module with         *)
(* (g f)(x) = chi(g) f(g^-1 x). The module of homomorphisms into a product   *)
(* is the product of the modules of homomorphisms, as G-modules; and for a   *)
(* divisible G-module C over the integers, Hom(-,C) takes a short exact      *)
(* sequence R -> P -> X of G-modules with P finitely generated to a short    *)
(* exact sequence of G-modules (by Baer's lemma for finitely generated       *)
(* modules).                                                                 *)
(* ------------------------------------------------------------------------- *)

let hom_module_action = new_definition
 `hom_module_action (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                    (act':K->C->C) g (f:B->C) =
        RESTRICTION (group_carrier(FST M))
                    (\x. act' g (f (act (group_inv G g) x)))`;;

let GROUP_MODULE_HOM_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act'.
        group_module r G M act /\ group_module r G N act'
        ==> group_module r G (hom_module r (M,N))
                             (hom_module_action G M act act')`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
     REWRITE_RULE[FST] o GEN_REWRITE_RULE I [group_module] o
     check (fun th -> concl th = t)))
   [`group_module r G (V:B group,e:A->B->B) (act:K->B->B)`;
    `group_module r G (W:C group,e':A->C->C) (act':K->C->C)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`; `(W:C group,e':A->C->C)`]
    HOM_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier G /\
          f IN EXTENSIONAL (group_carrier V) /\
          module_homomorphism r ((V,e),(W,e')) f
          ==> hom_module_action G (V,e) act act' g f IN
              EXTENSIONAL (group_carrier V) /\
              module_homomorphism r ((V:B group,e:A->B->B),
                                     (W:C group,e':A->C->C))
               (hom_module_action G (V,e) (act:K->B->B) (act':K->C->C) g f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; RESTRICTION_IN_EXTENSIONAL; FST] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `\x. (act':K->C->C) g ((f:B->C) ((act:K->B->B) (group_inv G g) x))` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(W:C group,e':A->C->C)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(V:B group,e:A->B->B)` THEN ASM_SIMP_TAC[GROUP_INV; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->C` THEN REWRITE_TAC[IN_ELIM_THM; IN] THEN STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; FST; RESTRICTION_UNIQUE] THEN
    ASM_REWRITE_TAC[GROUP_INV_ID] THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`; `f:B->C`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; FST; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:B->C) ((act:K->B->B) (group_inv G h) (act (group_inv G g) x)) IN
      group_carrier W`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_INV_MUL; GROUP_MUL];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`f1:B->C`; `f2:B->C`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[hom_module_action; FST; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(act:K->B->B) (group_inv G g) x IN group_carrier V`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM (ASSUME
       `module_homomorphism r ((V:B group,e:A->B->B),(W:C group,e':A->C->C))
                            (f1:B->C)`)) THEN
      MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM (ASSUME
       `module_homomorphism r ((V:B group,e:A->B->B),(W:C group,e':A->C->C))
                            (f2:B->C)`)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `f:B->C`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[hom_module_action; FST; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(act:K->B->B) (group_inv G g) x IN group_carrier V`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM (ASSUME
       `module_homomorphism r ((V:B group,e:A->B->B),(W:C group,e':A->C->C))
                            (f:B->C)`)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL o
        C MATCH_MP (ASSUME `(g:K) IN group_carrier G`) o check (fun th ->
        can (find_term ((=) `act':K->C->C`)) (concl th) &&
        is_forall(concl th))) THEN
      ASM_SIMP_TAC[]]]);;

let GROUP_MODULE_HOMOMORPHISM_HOM_MODULE_POSTCOMPOSE = prove
 (`!r G (V:C group#(A->C->C)) (actV:K->C->C) (M:B group#(A->B->B))
       (N:D group#(A->D->D)) actM actN u.
        group_module r G V actV /\ group_module r G M actM /\
        group_module r G N actN /\
        group_module_homomorphism r G (M,N) (actM,actN) u
        ==> group_module_homomorphism r G
             (hom_module r (V,M),hom_module r (V,N))
             (hom_module_action G V actV actM,
              hom_module_action G V actV actN)
             (\f. RESTRICTION (group_carrier(FST V)) (u o f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (V:C group#(A->C->C)) /\ module r (M:B group#(A->B->B)) /\
    module r (N:D group#(A->D->D))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE HOM_MODULE_POSTCOMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `f:C->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `f:C->B`] HOM_MODULE_IMP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `actV:K->C->C`)) THEN
  REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_INV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]);;

let GROUP_MODULE_HOMOMORPHISM_HOM_MODULE_PRECOMPOSE = prove
 (`!r G (V:C group#(A->C->C)) (W:D group#(A->D->D)) (actV:K->C->C) actW
       (M:B group#(A->B->B)) actM u.
        group_module r G V actV /\ group_module r G W actW /\
        group_module r G M actM /\
        group_module_homomorphism r G (W,V) (actW,actV) u
        ==> group_module_homomorphism r G
             (hom_module r (V,M),hom_module r (W,M))
             (hom_module_action G V actV actM,
              hom_module_action G W actW actM)
             (\f. RESTRICTION (group_carrier(FST W)) (f o u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (V:C group#(A->C->C)) /\ module r (W:D group#(A->D->D)) /\
    module r (M:B group#(A->B->B))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE HOM_MODULE_PRECOMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `f:C->B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `actW:K->D->D`)) THEN
  REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `y:D` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_INV]);;

(* The action is the same function for every subgroup of G, and it commutes  *)
(* with the change of group along a homomorphism iv.                         *)
let HOM_MODULE_ACTION_SUBGROUP_GENERATED = prove
 (`!(G:K group) s (M:B group#(A->B->B)) (act:K->B->B) (act':K->C->C).
        hom_module_action (subgroup_generated G s) M act act' =
        hom_module_action G M act act'`,
  REWRITE_TAC[FUN_EQ_THM; hom_module_action; SUBGROUP_GENERATED]);;

let HOM_MODULE_ACTION_PULLBACK = prove
 (`!G (Gv:E group) (M:B group#(A->B->B)) (act:H->B->B) (act':H->C->C)
    (iv:E->H) g (f:B->C).
        group_homomorphism(Gv,G) iv /\ g IN group_carrier Gv
        ==> hom_module_action Gv M (\g. act (iv g)) (\g. act' (iv g)) g f =
            hom_module_action G M act act' (iv g) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module_action] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:E` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* On the endomorphisms of M the action fixes the multiplication by a scalar *)
(* c, and an element of G that acts on M as a scalar fixes every             *)
(* endomorphism.                                                             *)
let HOM_MODULE_ACTION_SCALAR = prove
 (`!r G (V:B group) (e:A->B->B) (act:K->B->B) g c.
        group_module r G (V,e) act /\ g IN group_carrier G /\
        c IN ring_carrier r
        ==> hom_module_action G (V,e) act act g
              (RESTRICTION (group_carrier V) (e c)) =
            RESTRICTION (group_carrier V) (e c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[hom_module_action; FST; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G g (group_inv G g)) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

let HOM_MODULE_ACTION_SMUL_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g c f.
        group_module r G M act /\ g IN group_carrier G /\
        c IN ring_carrier r /\
        (!x. x IN group_carrier(FST M) ==> act g x = SND M c x) /\
        f IN group_carrier(FST(hom_module r (M,M)))
        ==> hom_module_action G M act act g f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`]
    HOM_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->B) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),M)))` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_EXTENSIONAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[hom_module_action; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(act:K->B->B) (group_inv G g) x IN
                group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) g (act (group_inv G g) x) = x` MP_TAC THENL
   [TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G g (group_inv G g)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  ASM_SIMP_TAC[]);;

(* With G acting on r by a |-> chi(g) a, an element g that acts trivially on *)
(* M acts on the dual module of M as the scalar chi(g).                      *)
let HOM_MODULE_ACTION_TRIVIAL_CHARACTER = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (chi:K->A) g f.
        group_module r G M act /\ g IN group_carrier G /\
        (!x. x IN group_carrier(FST M) ==> act g x = x)
        ==> hom_module_action G M act (\g. ring_mul r (chi g)) g f =
            SND(dual_module r M) (chi g) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    DUAL_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hom_module_action; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `(act:K->B->B) (group_inv G g) (act g x)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G (group_inv G g) g) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_LINV]]]);;

let GROUP_MODULE_DUAL_TWIST = prove
 (`!k (G:H group) (M:X group#(K->X->X)) (act:H->X->X) (chi:H->K).
        group_module k G M act /\ group_homomorphism(G,unit_group k) chi
        ==> group_module k G (dual_module k M)
              (hom_module_action G M act (\g. ring_mul k (chi g)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `dual_module k (M:X group#(K->X->X)) =
    hom_module k (M,(ring_additive_group k,ring_mul k))`
  SUBST1_TAC THENL
   [SPEC_TAC(`M:X group#(K->X->X)`,`M:X group#(K->X->X)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; dual_module; ring_module];
    MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
    ASM_SIMP_TAC[GROUP_MODULE_RING_CHARACTER]]);;

let HOM_MODULE_PRODUCT_MODULE_ISOMORPHISM = prove
 (`!r G k (V:C group#(A->C->C)) (actV:K->C->C)
   (M:J->B group#(A->B->B)) (act:J->K->B->B).
        group_module r G V actV /\
        (!i. i IN k ==> group_module r G (M i) (act i))
        ==> group_module_homomorphism r G
             (hom_module r (V,product_module k M),
              product_module k (\i. hom_module r (V,M i)))
             (hom_module_action G V actV
                (\g x. RESTRICTION k (\i. act i g (x i))),
              \g x. RESTRICTION k
                      (\i. hom_module_action G V actV (act i) g (x i)))
             (\f. RESTRICTION k
                   (\i. RESTRICTION (group_carrier(FST V)) (\v. f v i))) /\
            module_isomorphism r
             (hom_module r (V,product_module k M),
              product_module k (\i. hom_module r (V,M i)))
             (\f. RESTRICTION k
                   (\i. RESTRICTION (group_carrier(FST V)) (\v. f v i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (V:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k ==> module r ((M:J->B group#(A->B->B)) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r G (product_module k (M:J->B group#(A->B->B)))
      (\g x. RESTRICTION k (\i. (act:J->K->B->B) i g (x i)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_PRODUCT_MODULE]; ALL_TAC] THEN
  (* each component: postcomposition with the projection *)
  SUBGOAL_THEN
   `!i. i IN k
        ==> group_module_homomorphism r G
             (hom_module r ((V:C group#(A->C->C)),
                            product_module k (M:J->B group#(A->B->B))),
              hom_module r (V,M i))
             (hom_module_action G V (actV:K->C->C)
                (\g x. RESTRICTION k (\i. (act:J->K->B->B) i g (x i))),
              hom_module_action G V actV (act i))
             (\f. RESTRICTION (group_carrier(FST V)) (\v. f v i))`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `V:C group#(A->C->C)`; `actV:K->C->C`;
      `product_module k (M:J->B group#(A->B->B))`;
      `(M:J->B group#(A->B->B)) i`;
      `\g x. RESTRICTION k (\i. (act:J->K->B->B) i g (x i))`;
      `(act:J->K->B->B) i`; `\x:J->B. x i`]
     GROUP_MODULE_HOMOMORPHISM_HOM_MODULE_POSTCOMPOSE) THEN
    ASM_SIMP_TAC[o_DEF; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (hom_module r ((V:C group#(A->C->C)),
                    product_module k (M:J->B group#(A->B->B))),
      product_module k (\i. hom_module r (V,M i)))
     (\f. RESTRICTION k
           (\i. RESTRICTION (group_carrier(FST V)) (\v. f v i)))`
  (LABEL_TAC "hom") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "comp" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:J) IN k`))) THEN
    REWRITE_TAC[group_module_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_module_homomorphism] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `f:C->J->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "comp" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:J) IN k`))) THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:K`; `f:C->J->B`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_HOM_MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[]]);;

(* Hom(-,C) is exact on R -> P -> X when C is divisible and P is finitely    *)
(* generated: a homomorphism from R to C extends along R -> P.               *)
let GROUP_MODULE_HOM_MODULE_SHORT_EXACT_DIVISIBLE = prove
 (`!(D:K group) (R:E group#(int->E->E)) actR (P:Q group#(int->Q->Q)) actP
    (X:Y group#(int->Y->Y)) actX (C:B group#(int->B->B)) actC
    (j:E->Q) (q:Q->Y).
        group_module integer_ring D R actR /\
        group_module integer_ring D P actP /\
        group_module integer_ring D X actX /\
        group_module integer_ring D C actC /\
        group_module_homomorphism integer_ring D (R,P) (actR,actP) j /\
        group_module_homomorphism integer_ring D (P,X) (actP,actX) q /\
        short_exact_module_sequence integer_ring (R,P,X) (j,q) /\
        finitely_generated_module integer_ring P /\
        (!n y. ~(n = &0) /\ y IN group_carrier(FST C)
               ==> ?z. z IN group_carrier(FST C) /\ SND C n z = y)
        ==> group_module_homomorphism integer_ring D
             (hom_module integer_ring (X,C),hom_module integer_ring (P,C))
             (hom_module_action D X actX actC,hom_module_action D P actP actC)
             (\f. RESTRICTION (group_carrier(FST P)) (f o q)) /\
            group_module_homomorphism integer_ring D
             (hom_module integer_ring (P,C),hom_module integer_ring (R,C))
             (hom_module_action D P actP actC,hom_module_action D R actR actC)
             (\f. RESTRICTION (group_carrier(FST R)) (f o j)) /\
            short_exact_module_sequence integer_ring
             (hom_module integer_ring (X,C),hom_module integer_ring (P,C),
              hom_module integer_ring (R,C))
             ((\f. RESTRICTION (group_carrier(FST P)) (f o q)),
              (\f. RESTRICTION (group_carrier(FST R)) (f o j)))`,
  let ext = prove
   (`!s (f:A->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`,
    REWRITE_TAC[IN]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module integer_ring (R:E group#(int->E->E)) /\
    module integer_ring (P:Q group#(int->Q->Q)) /\
    module integer_ring (X:Y group#(int->Y->Y)) /\
    module integer_ring (C:B group#(int->B->B))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_HOM_MODULE_PRECOMPOSE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [short_exact_module_sequence]) THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
              module_exactness; MODULE_EPIMORPHISM; group_image;
              group_kernel] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE; IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULE_VAR_RULE HOM_MODULE_PRECOMPOSE] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f1:Y->B`; `f2:Y->B`] THEN
    ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(X:Y group#(int->Y->Y)))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:Y` THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:Y->B` THEN
    ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION; RESTRICTION_EXTENSION;
                 RESTRICTION; o_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `X:Y group#(int->Y->Y)` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      SIMP_TAC[group_homomorphism]];
    X_GEN_TAC `g:Q->B` THEN
    ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `P:Q group#(int->Q->Q)`; `X:Y group#(int->Y->Y)`;
      `C:B group#(int->B->B)`; `q:Q->Y`; `g:Q->B`]
     MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    REWRITE_TAC[MODULE_EPIMORPHISM; group_image; group_kernel] THEN
    ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE; IN_IMAGE;
                    IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `p:Q` THEN DISCH_THEN(fun th ->
        REWRITE_TAC[th] THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:Y->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(X:Y group#(int->Y->Y)))) (h:Y->B)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; MODULE_HOMOMORPHISM_RESTRICTION;
                 RESTRICTION_UNIQUE_ALT; ext; RESTRICTION; o_THM];
    X_GEN_TAC `g:Q->B` THEN
    ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION] THEN
    STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:Q group#(int->Q->Q)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:E->B` THEN ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`;
      `FST(P:Q group#(int->Q->Q))`; `SND(P:Q group#(int->Q->Q))`;
      `FST(C:B group#(int->B->B))`; `SND(C:B group#(int->B->B))`;
      `FST(R:E group#(int->E->E))`; `SND(R:E group#(int->E->E))`;
      `j:E->Q`; `k:E->B`]
     MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_INJECTIVE) THEN
    ASM_REWRITE_TAC[PAIR; PID_INTEGER_RING; INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `hg:Q->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(P:Q group#(int->Q->Q)))) (hg:Q->B)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; MODULE_HOMOMORPHISM_RESTRICTION;
                 RESTRICTION_UNIQUE_ALT; ext; RESTRICTION; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Invariants. group_invariants G M act is the set M^G of the elements of M  *)
(* that every element of G fixes, a submodule of M. For a subgroup N of G,   *)
(* the invariants of subgroup_generated G N are the elements that the        *)
(* elements of N fix: fewer for a larger N, and all of M when N acts         *)
(* trivially. A group that acts through an epimorphism from G has the        *)
(* invariants of G. A homomorphism of G-modules maps invariants to           *)
(* invariants; the invariants of the module of homomorphisms are the         *)
(* homomorphisms of G-modules in it; and x |-> g x - x is a module           *)
(* homomorphism, whose kernel is M^G when g generates G.                     *)
(* ------------------------------------------------------------------------- *)

let group_invariants = new_definition
 `group_invariants (G:K group) (M:B group#(A->B->B)) (act:K->B->B) =
        {x | x IN group_carrier(FST M) /\
             !g. g IN group_carrier G ==> act g x = x}`;;

let IN_GROUP_INVARIANTS = prove
 (`!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) x.
        x IN group_invariants G M act <=>
        x IN group_carrier(FST M) /\
        !g. g IN group_carrier G ==> act g x = x`,
  REWRITE_TAC[group_invariants; IN_ELIM_THM]);;

let SUBMODULE_GROUP_INVARIANTS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act ==> submodule r M (group_invariants G M act)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `H:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[submodule; subgroup_of; group_invariants; SUBSET; IN_ELIM_THM;
              FST] THEN
  SIMP_TAC[] THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  MODULE_ASM_SIMP_TAC[]);;

(* The N-invariants are the carrier of the module module_on M of them, and   *)
(* they are the elements of M that every element of N fixes.                 *)
let GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N subgroup_of G
        ==> group_carrier(subgroup_generated (FST M)
               (group_invariants (subgroup_generated G N) M act)) =
            group_invariants (subgroup_generated G N) M act /\
            group_invariants (subgroup_generated G N) M act =
            {x | x IN group_carrier(FST M) /\ !g. g IN N ==> act g x = x}`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
                  SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; submodule];
    ASM_SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_INVARIANTS_TRIVIAL_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k.
        group_module r G M act /\ k subgroup_of G /\
        (!g x. g IN k /\ x IN group_carrier(FST M) ==> act g x = x)
        ==> group_invariants (subgroup_generated G k) M act =
            group_carrier(FST M) /\
            module_on M (group_invariants (subgroup_generated G k) M act) =
            M`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `k:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR]]);;

let GROUP_INVARIANTS_SUBGROUP_GENERATED_MONO = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) h k.
        h SUBSET k
        ==> group_invariants (subgroup_generated G k) M act SUBSET
            group_invariants (subgroup_generated G h) M act`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_invariants; SUBSET; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `k:K->bool`]
    SUBGROUP_GENERATED_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

let GROUP_INVARIANTS_EPIMORPHISM = prove
 (`!G (D:L group) (M:B group#(A->B->B)) (act:K->B->B) actD (p:K->L).
        group_epimorphism (G,D) p /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> actD (p g) x = act g x)
        ==> group_invariants D M actD = group_invariants G M act`,
  REWRITE_TAC[group_epimorphism] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_HOMOMORPHISM_INVARIANTS = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f x.
        group_module_homomorphism r G (M,N) (act,act') f /\
        x IN group_invariants G M act
        ==> f x IN group_invariants G N act'`,
  REWRITE_TAC[group_module_homomorphism; IN_GROUP_INVARIANTS] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ASM_MESON_TAC[]]);;

let GROUP_INVARIANTS_HOM_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\ group_module r G N act'
        ==> (f IN group_invariants G (hom_module r (M,N))
                                     (hom_module_action G M act act') <=>
             f IN EXTENSIONAL (group_carrier(FST M)) /\
             group_module_homomorphism r G (M,N) (act,act') f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`; `(W:C group,e':A->C->C)`]
    HOM_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_invariants; group_module_homomorphism; IN_ELIM_THM;
                  FST] THEN
  ASM_CASES_TAC `(f:B->C) IN EXTENSIONAL (group_carrier V)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `module_homomorphism r ((V:B group,e:A->B->B),
                                        (W:C group,e':A->C->C)) (f:B->C)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[hom_module_action; FST] THEN
  ASSUME_TAC(GEN_REWRITE_RULE I [IN]
   (ASSUME `(f:B->C) IN EXTENSIONAL (group_carrier V)`)) THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
      MP_TAC(SPEC `(act:K->B->B) g x`
        (MP (SPEC `g:K` th) (ASSUME `(g:K) IN group_carrier G`)))) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(act:K->B->B) (group_inv G g) (act g x) = x` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G (group_inv G g) g) x` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_LINV]];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    DISCH_THEN(fun th -> X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`g:K`; `(act:K->B->B) (group_inv G g) x`] th)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G g (group_inv G g)) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_RINV]]]);;

let MODULE_HOMOMORPHISM_GROUP_MODULE_DIFFERENCE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g.
        group_module r G M act /\ g IN group_carrier G
        ==> module_homomorphism r (M,M) (\x. group_div (FST M) (act g x) x)`,
  PURE_REWRITE_TAC[group_div] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `g:K`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `module (r:A ring) (V:B group,e:A->B->B) /\
    module_homomorphism r ((V,e),(V,e)) ((act:K->B->B) g)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_module r (G:K group) (V:B group,e:A->B->B)
                              (act:K->B->B)` THEN
    REWRITE_TAC[group_module] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((V:B group,e:A->B->B),(V,e)) (group_inv V)`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_MUL] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group] o
        check (fun th -> concl th = `abelian_group (V:B group)`)) THEN
      ASM_SIMP_TAC[GROUP_INV];
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_INV th]) o
        check (fun th ->
          concl th = `module (r:A ring) (V:B group,e:A->B->B)`))];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                 `e:A->B->B`; `(act:K->B->B) g`; `group_inv (V:B group)`]
                MODULE_HOMOMORPHISM_GROUP_MUL) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_INVARIANTS_CYCLIC = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\
        s IN group_carrier G /\ subgroup_generated G {s} = G
        ==> group_invariants G M act =
            group_kernel (FST M,FST M) (\x. group_div (FST M) (act s x) x)`,
  PURE_REWRITE_TAC[group_div] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `s:K`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `group_action (G:K group) (group_carrier V) (act:K->B->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_module r (G:K group) (V:B group,e:A->B->B)
                              (act:K->B->B)` THEN
    SIMP_TAC[group_module; FST];
    ALL_TAC] THEN
  REWRITE_TAC[group_invariants; group_kernel; EXTENSION; IN_ELIM_THM; FST] THEN
  X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN group_carrier V` THEN
  ASM_REWRITE_TAC[GSYM group_div] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN
  EQ_TAC THENL
   [DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `group_carrier V:B->bool`; `act:K->B->B`;
                 `x:B`] SUBGROUP_OF_GROUP_STABILIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `group_stabilizer G (act:K->B->B) x`;
                 `{s:K}`] SUBGROUP_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SING_SUBSET; SUBSET; group_stabilizer; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The invariants of a normal subgroup. For N normal in G, g x is            *)
(* N-invariant whenever x is, so that M^N is a G-submodule, and the elements *)
(* of a coset of N act alike on M^N. So group_quotient_action act, which     *)
(* lets a coset act through a chosen element, makes the module of the        *)
(* N-invariants, module_on M of them, a module for the quotient group G/N;   *)
(* when N acts trivially, it makes M itself one. The G/N-invariants of M^N   *)
(* are the G-invariants of M; more generally, for a subgroup U of G that     *)
(* contains a normal subgroup V of G, the invariants of U/V in M^V are the   *)
(* U-invariants of M. A homomorphism of G-modules restricts to a             *)
(* homomorphism of the G/N-modules of N-invariants.                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_NORMAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N g x.
        group_module r G M act /\ N normal_subgroup_of G /\
        g IN group_carrier G /\
        x IN group_invariants (subgroup_generated G N) M act
        ==> act g x IN group_invariants (subgroup_generated G N) M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `x IN group_invariants (subgroup_generated (G:K group) N)
                                     (M:B group#(A->B->B)) (act:K->B->B)` THEN
  ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = group_mul G (group_inv G g) (group_mul G y (g:K))` THEN
  SUBGOAL_THEN `(c:K) IN N` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[IN_NORMAL_SUBGROUP_CONJUGATE_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G y g = group_mul G g (c:K)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G y g) x` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let GROUP_SUBMODULE_GROUP_INVARIANTS_NORMAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G
        ==> group_submodule r G M act
              (group_invariants (subgroup_generated G N) M act)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ASM_MESON_TAC[GROUP_INVARIANTS_NORMAL]]);;

let GROUP_INVARIANTS_RIGHT_COSET = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N g y x.
        group_module r G M act /\ N normal_subgroup_of G /\
        g IN group_carrier G /\ y IN right_coset G N g /\
        x IN group_invariants (subgroup_generated G N) M act
        ==> act y x = act g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(act:K->B->B) g x IN
    group_invariants (subgroup_generated G N) (M:B group#(A->B->B)) act`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN group_invariants (subgroup_generated (G:K group) N)
                                     (M:B group#(A->B->B)) (act:K->B->B)` THEN
  UNDISCH_TAC `y IN right_coset (G:K group) N g` THEN
  ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:K` (X_CHOOSE_THEN `w:K` STRIP_ASSUME_TAC)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let group_quotient_action = new_definition
 `group_quotient_action (act:K->B->B) (X:K->bool) (x:B) = act (@g. g IN X) x`;;

let GROUP_QUOTIENT_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N g x.
        group_module r G M act /\ N normal_subgroup_of G /\
        g IN group_carrier G /\
        x IN group_invariants (subgroup_generated G N) M act
        ==> group_quotient_action act (right_coset G N g) x = act g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_quotient_action] THEN
  MATCH_MP_TAC GROUP_INVARIANTS_RIGHT_COSET THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `N:K->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let GROUP_MODULE_QUOTIENT_GROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G
        ==> group_module r (quotient_group G N)
             (module_on M (group_invariants (subgroup_generated G N) M act))
             (group_quotient_action act)`,
  PURE_REWRITE_TAC[module_on] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `N:K->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `s = group_invariants (subgroup_generated (G:K group) N)
                         (V:B group,e:A->B->B) (act:K->B->B)` THEN
  SUBGOAL_THEN `submodule (r:A ring) (V:B group,e:A->B->B) s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN s
          ==> group_quotient_action (act:K->B->B) (right_coset G N g) x =
              act g x /\
              act g x IN s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `(V:B group,e:A->B->B)`];
      EXPAND_TAC "s" THEN MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN
      EXISTS_TAC `r:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s ==> group_quotient_action (act:K->B->B) N x = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `N = right_coset (G:K group) N (group_id G)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIGHT_COSET_ID THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_module; MODULE_SUBMODULE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_SIMP_TAC[group_action; QUOTIENT_GROUP_ID; QUOTIENT_GROUP; IMP_CONJ;
               RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET; GROUP_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(act:K->B->B) g` THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated (V:B group) s,(e:A->B->B))`;
    `(V:B group,e:A->B->B)`; `s:B->bool`; `(act:K->B->B) g`]
   (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(V:B group,e:A->B->B)`; `(V:B group,e:A->B->B)`;
    `s:B->bool`; `(act:K->B->B) g`]
   (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE)) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[group_module]);;

let GROUP_MODULE_QUOTIENT_GROUP_TRIVIAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G /\
        (!g x. g IN N /\ x IN group_carrier(FST M) ==> act g x = x)
        ==> group_module r (quotient_group G N) M
                         (group_quotient_action act) /\
            group_invariants (quotient_group G N) M
                             (group_quotient_action act) =
            group_invariants G M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `group_invariants (subgroup_generated G N) M (act:K->B->B) =
    group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on; SUBGROUP_GENERATED_GROUP_CARRIER; PAIR] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `x IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_quotient_action (act:K->B->B) (right_coset G N g) x =
            act g x`
  (fun th -> SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
  ASM_REWRITE_TAC[]);;

let GROUP_INVARIANTS_QUOTIENT_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V.
        group_module r G M act /\ U subgroup_of G /\
        V normal_subgroup_of G /\ V SUBSET U
        ==> group_invariants
             (subgroup_generated (quotient_group G V)
                {right_coset G V x | x IN U})
             (module_on M (group_invariants (subgroup_generated G V) M act))
             (group_quotient_action act) =
            group_invariants (subgroup_generated G U) M act`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
    lhand(concl th) = `U:K->bool`)) THEN
  SUBGOAL_THEN
   `{right_coset G V x | x IN U} subgroup_of quotient_group G (V:K->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:K group` THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN U}:(K->bool)->bool`]
   GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`]
   GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_IN_GSPEC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
   GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_quotient_action (act:K->B->B) (right_coset G (V:K->bool) x)
        (y:B)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(act:K->B->B) x y` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[SUBSET]];
        ASM_SIMP_TAC[]]]]);;

let GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G
        ==> group_invariants (quotient_group G N)
             (module_on M (group_invariants (subgroup_generated G N) M act))
             (group_quotient_action act) =
            group_invariants G M act`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `group_carrier G:K->bool`; `N:K->bool`]
    GROUP_INVARIANTS_QUOTIENT_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; NORMAL_SUBGROUP_IMP_SUBGROUP;
               SUBGROUP_OF_IMP_SUBSET; GSYM(CONJUNCT1 QUOTIENT_GROUP);
               SUBGROUP_GENERATED_GROUP_CARRIER]);;

let GROUP_MODULE_HOMOMORPHISM_INVARIANTS_QUOTIENT = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) u N.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        N normal_subgroup_of G
        ==> group_module_homomorphism r (quotient_group G N)
             (module_on M1
               (group_invariants (subgroup_generated G N) M1 act1),
              module_on M2
               (group_invariants (subgroup_generated G N) M2 act2))
             (group_quotient_action act1,group_quotient_action act2) u`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]))) THEN
  MP_TAC(REWRITE_RULE[group_module_homomorphism] (ASSUME
   `group_module_homomorphism r G (M1:B group#(A->B->B),M2:C group#(A->C->C))
      (act1:K->B->B,act2:K->C->C) (u:B->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "equ")) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
        ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN group_carrier(quotient_group G (N:K->bool))
        ==> (@x:K. x IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[RIGHT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
        (!g. g IN N ==> (act1:K->B->B) g x = x)
        ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C))) /\
            (!g. g IN N ==> (act2:K->C->C) g (u x) = u x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(u:B->C)((act1:K->B->B) g x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "equ" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_quotient_action] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `x:B`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "equ" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm. group_module_norm G M act x is the sum of the g x over the      *)
(* elements g of G. For a finite group G it is a module homomorphism from M  *)
(* to M with values in M^G, the norms of x and of g x are the same, and the  *)
(* norm of an invariant x is |G| x. The norm commutes with homomorphisms of  *)
(* G-modules, and on a product of G-modules it is the norm in each           *)
(* component. If every invariant of M is a norm, the same holds for a        *)
(* G-module that is isomorphic to M.                                         *)
(* ------------------------------------------------------------------------- *)

let group_module_norm = new_definition
 `group_module_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B) x =
        group_sum (FST M) (group_carrier G) (\g. act g x)`;;

let GROUP_MODULE_NORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G)
        ==> module_homomorphism r (M,M) (group_module_norm G M act) /\
            (!x. x IN group_carrier(FST M)
                 ==> group_module_norm G M act x IN
                     group_invariants G M act) /\
            (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> group_module_norm G M act (act g x) =
                       group_module_norm G M act x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_homomorphism (V,V) ((act:K->B->B) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; FST;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; group_invariants; IN_ELIM_THM] THEN
  REWRITE_TAC[group_module_norm; FST; GROUP_SUM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G)
       (\g. group_mul V ((act:K->B->B) g x) (act g y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
      ASM_SIMP_TAC[FINITE_RESTRICT]];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G)
      (\g. (e:A->B->B) a ((act:K->B->B) g x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`V:B group`; `V:B group`; `(e:A->B->B) a`; `group_carrier(G:K group)`;
      `\g:K. (act:K->B->B) g x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM; SUBSET;
                   FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[MODULE_SMUL; MODULE_SMUL_MUL];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`V:B group`; `V:B group`; `(act:K->B->B) h`; `group_carrier(G:K group)`;
      `\g:K. (act:K->B->B) g x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G)
       (\g. (\k. (act:K->B->B) k x) (group_mul G h g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:K group`; `V:B group`; `h:K`;
                     `\k:K. (act:K->B->B) k x`] GROUP_SUM_LEFT_TRANSLATE) THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G)
       (\g'. (\k. (act:K->B->B) k x) (group_mul G g' g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:K group`; `V:B group`; `g:K`;
                     `\k:K. (act:K->B->B) k x`] GROUP_SUM_RIGHT_TRANSLATE) THEN
      ASM_REWRITE_TAC[]]]);;

let GROUP_MODULE_NORM_INVARIANT = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) x.
        FINITE(group_carrier G) /\ x IN group_invariants G M act
        ==> group_module_norm G M act x =
            group_pow (FST M) x (CARD(group_carrier G))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[group_module_norm] THEN
  TRANS_TAC EQ_TRANS `group_sum (FST(M:B group#(A->B->B)))
                        (group_carrier(G:K group)) (\g. x:B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_NORM = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' u.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        FINITE(group_carrier G)
        ==> !x. x IN group_carrier(FST M)
                ==> u(group_module_norm G M act x) =
                    group_module_norm G N act' (u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  UNDISCH_TAC
   `group_module_homomorphism r (G:K group)
     (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act') u` THEN
  REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `u:B->C`; `group_carrier(G:K group)`;
                 `\g:K. (act:K->B->B) g x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
      ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]);;

let GROUP_MODULE_NORM_PRODUCT_MODULE = prove
 (`!r G k (M:J->B group#(A->B->B)) (act:J->K->B->B) x.
        FINITE(group_carrier G) /\
        (!i. i IN k ==> group_module r G (M i) (act i)) /\
        x IN group_carrier(FST(product_module k M))
        ==> group_module_norm G (product_module k M)
             (\g x. RESTRICTION k (\i. act i g (x i))) x =
            RESTRICTION k (\i. group_module_norm G (M i) (act i) (x i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (r:A ring) (G:K group)
     (product_module k (M:J->B group#(A->B->B)))
     (\g x. RESTRICTION k (\i. (act:J->K->B->B) i g (x i)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_PRODUCT_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `product_module k (M:J->B group#(A->B->B))`;
                 `\g x. RESTRICTION k (\i. (act:J->K->B->B) i g (x i))`]
    GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:J->B` o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REWRITE_TAC[group_module_norm; FST_PRODUCT_MODULE] THEN
  MP_TAC(ISPECL [`product_group k (\i. FST((M:J->B group#(A->B->B)) i))`;
                 `FST((M:J->B group#(A->B->B)) i)`; `\y:J->B. y i`;
                 `group_carrier(G:K group)`;
                 `\g. RESTRICTION k (\i. (act:J->K->B->B) i g (x i))`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM_PRODUCT_PROJECTION;
                 ABELIAN_PRODUCT_GROUP] THEN
    SUBGOAL_THEN
     `!i. i IN k ==> abelian_group(FST((M:J->B group#(A->B->B)) i))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ASM_SIMP_TAC[]] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g:K`; `x:J->B`] o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        can (find_term ((=) `product_module k (M:J->B group#(A->B->B))`))
            (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_module"
                                 with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[FST_PRODUCT_MODULE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let GROUP_INVARIANTS_SUBSET_NORMS_ISOMORPHISM = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        module_isomorphism r (M,N) f /\ FINITE(group_carrier G) /\
        group_invariants G M act SUBSET
        group_image (FST M,FST M) (group_module_norm G M act)
        ==> group_invariants G N act' SUBSET
            group_image (FST N,FST N) (group_module_norm G N act')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `f:B->C`] GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SUBSET; group_image; IN_IMAGE] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(g:C->B) y` o
    GEN_REWRITE_RULE I [SUBSET]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_INVARIANTS THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `N:C group#(A->C->C)`; `act':K->C->C`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[group_image; IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(f:B->C) z` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `f:B->C`] GROUP_MODULE_HOMOMORPHISM_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GROUP_INVARIANTS]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Partial norms. For an element s of G, group_partial_norm G M act s k x is *)
(* the sum N_k x of the s^i x over i < k, so that                            *)
(* N_(j+k) x = N_j x + s^j (N_k x) and N_k (s m - m) = s^k m - m. When G is  *)
(* finite and generated by s, the partial norm of length |G| is the norm,    *)
(* and N_k x depends only on s^k when the norm of x is 0.                    *)
(* ------------------------------------------------------------------------- *)

let group_partial_norm = new_definition
 `group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B) s k x =
        group_sum (FST M) {i | i < k} (\i. act (group_pow G s i) x)`;;

let GROUP_PARTIAL_NORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x.
        group_module r G M act /\ s IN group_carrier G /\
        x IN group_carrier(FST M)
        ==> (!k. group_partial_norm G M act s k x IN group_carrier(FST M)) /\
            group_partial_norm G M act s 0 x = group_id(FST M) /\
            (!k. group_partial_norm G M act s (SUC k) x =
                 group_mul (FST M) (group_partial_norm G M act s k x)
                                   (act (group_pow G s k) x)) /\
            (!j k. group_partial_norm G M act s (j + k) x =
                   group_mul (FST M) (group_partial_norm G M act s j x)
                    (act (group_pow G s j)
                         (group_partial_norm G M act s k x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!k. group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                           s k x IN group_carrier(FST M)`
  ASSUME_TAC THENL [REWRITE_TAC[group_partial_norm; GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                       s 0 x = group_id(FST M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_partial_norm; NUMSEG_CLAUSES_LT;
                GROUP_SUM_CLAUSES_EXISTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                           s (SUC k) x =
        group_mul (FST M) (group_partial_norm G M act s k x)
                          (act (group_pow G s k) x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[group_partial_norm; NUMSEG_CLAUSES_LT] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
                              ABELIAN_GROUP_SUM_CLAUSES (lhand w))) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                 GROUP_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_mul (FST(M:B group#(A->B->B)))`))
          (concl th) &&
      (let ls = snd(strip_forall(concl th)) in is_imp ls &&
       let c = rand ls in is_eq c && rand(lhs c) = rand(rator(rhs c))))) THEN
    ASM_SIMP_TAC[GROUP_SUM; GROUP_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; GROUP_POW; GROUP_MUL_RID];
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW; GSYM GROUP_MUL_ASSOC]]);;

let GROUP_PARTIAL_NORM_ORDER = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x.
        group_module r G M act /\ FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G
        ==> group_partial_norm G M act s (CARD(group_carrier G)) x =
            group_module_norm G M act x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`G:K group`; `s:K`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[group_partial_norm; group_module_norm] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) o
    check (fun th -> is_eq(concl th) &&
                     lhs(concl th) = `group_carrier(G:K group)`)) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `group_pow G (s:K)`;
                 `\g:K. (act:K->B->B) g x`;
                 `{k:num | k < CARD(group_carrier(G:K group))}`]
                GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[CONG_IMP_EQ];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* The identity (a - b) + (c - a) = c - b of abelian groups, by which the    *)
(* sum of the s^i (s m - m) telescopes.                                      *)
let ABELIAN_GROUP_DIV_TELESCOPE = prove
 (`!G a b c:A.
        abelian_group G /\
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> group_mul G (group_mul G a (group_inv G b))
                        (group_mul G c (group_inv G a)) =
            group_mul G c (group_inv G b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G c (group_inv G a))
                (group_mul G a (group_inv G (b:A)))` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[abelian_group; GROUP_MUL; GROUP_INV];
                  ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

let GROUP_PARTIAL_NORM_TELESCOPE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s m k.
        group_module r G M act /\ s IN group_carrier G /\
        m IN group_carrier(FST M)
        ==> group_partial_norm G M act s k (group_div (FST M) (act s m) m) =
            group_div (FST M) (act (group_pow G s k) m) m`,
  PURE_REWRITE_TAC[group_div] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`;
                 `group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) s m)
                            (group_inv (FST M) m)`]
                GROUP_PARTIAL_NORM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN STRIP_TAC THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; GROUP_MUL_RINV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_pow G s (SUC k) = group_mul G (group_pow G s k) (s:K)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC ABELIAN_GROUP_DIV_TELESCOPE THEN
  ASM_SIMP_TAC[GROUP_POW]);;

let GROUP_PARTIAL_NORM_CONG = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x j k.
        group_module r G M act /\ FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        x IN group_carrier(FST M) /\
        group_module_norm G M act x = group_id(FST M) /\
        group_pow G s j = group_pow G s k
        ==> group_partial_norm G M act s j x =
            group_partial_norm G M act s k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`; `x:B`] GROUP_PARTIAL_NORM_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `s:K`] SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(group_carrier(G:K group)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `s:K`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`; `x:B`] GROUP_PARTIAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q i. group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
            s (i + CARD(group_carrier G) * q) x =
          group_partial_norm G M act s i x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[ADD_ASSOC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. group_partial_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
          s l x =
        group_partial_norm G M act s (l MOD CARD(group_carrier G)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN
    MP_TAC(SPECL [`l:num`; `CARD(group_carrier(G:K group))`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
                          [CONJUNCT1 th]) THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a * n + b:num = b + n * a`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `group_pow G s j = group_pow G (s:K) k` THEN
  ASM_REWRITE_TAC[CONG]);;

(* ------------------------------------------------------------------------- *)
(* The relative norm. For a subgroup h of G,                                 *)
(* group_module_relative_norm G h M act x is the sum over the left cosets X  *)
(* of h of g x, for the chosen element g = @g. g IN X of X. On the           *)
(* h-invariants g x depends only on the coset of g, so that the sum over any *)
(* transversal is the same. When h has finite index                          *)
(* (FINITE(group_cosets G h)), the values on M^h are G-invariant, since left *)
(* multiplication permutes the cosets, and the relative norm is a module     *)
(* homomorphism from M^h to M^G; on M^G it is multiplication by the index.   *)
(* In the cohomology of groups this is the corestriction in degree 0.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_LEFT_COSET = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h g y x.
        group_module r G M act /\ h subgroup_of G /\
        g IN group_carrier G /\ y IN left_coset G g h /\
        x IN group_invariants (subgroup_generated G h) M act
        ==> act y x = act g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `x IN group_invariants (subgroup_generated (G:K group) h)
                                     (M:B group#(A->B->B)) (act:K->B->B)` THEN
  UNDISCH_TAC `y IN left_coset (G:K group) g h` THEN
  ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:K` (X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC)) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let group_module_relative_norm = new_definition
 `group_module_relative_norm (G:K group) h (M:B group#(A->B->B))
                             (act:K->B->B) (x:B) =
        group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                  (\X. act (@g. g IN X) x)`;;

let GROUP_MODULE_RELATIVE_NORM_TRANSVERSAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h t x.
        group_module r G M act /\ h subgroup_of G /\
        x IN group_invariants (subgroup_generated G h) M act /\
        t SUBSET group_carrier G /\
        (!a b. a IN t /\ b IN t /\ left_coset G a h = left_coset G b h
               ==> a = b) /\
        (!g. g IN group_carrier G
             ==> ?a. a IN t /\ left_coset G g h = left_coset G a h)
        ==> group_module_relative_norm G h M act x =
            group_sum (FST M) t (\g. act g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_relative_norm] THEN
  SUBGOAL_THEN
   `{left_coset G g h |g| g IN group_carrier G} =
    IMAGE (\a:K. left_coset G a h) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `\a:K. left_coset G a h`;
                 `\X:K->bool. (act:K->B->B) (@g. g IN X) x`; `t:K->bool`]
         GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_INVARIANTS_LEFT_COSET THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                        `h:K->bool`] THEN
  ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE]);;

let GROUP_MODULE_RELATIVE_NORM_INVARIANT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        x IN group_invariants (subgroup_generated G h) M act
        ==> group_module_relative_norm G h M act x IN
            group_invariants G M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC
  THENL
   [UNDISCH_TAC
     `x IN group_invariants (subgroup_generated (G:K group) h)
                            (M:B group#(A->B->B)) (act:K->B->B)` THEN
    SIMP_TAC[group_invariants; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[group_invariants; IN_ELIM_THM; group_module_relative_norm;
              GROUP_SUM] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`] LEFT_COSETS_LEFT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cinj" o EQT_INTRO)) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
    `(act:K->B->B) g`; `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
    `\X:K->bool. (act:K->B->B) (@y. y IN X) x`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_SMT_TAC[group_module];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset G g h |g| g IN group_carrier (G:K group)}
     (\X. (act:K->B->B) (@y. y IN left_coset G g X) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`]
                  LEFT_COSET_REPRESENTATIVE) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `group_mul G g (a:K)`]
                  LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `left_coset G g (left_coset G a h) =
      left_coset G (group_mul G g a) (h:K->bool)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `a:K`;
                   `@y. y IN left_coset (G:K group) a h`; `x:B`]
           GROUP_INVARIANTS_LEFT_COSET) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `group_mul G g (a:K)`;
                   `@y. y IN left_coset (G:K group) (group_mul G g a) h`;
                   `x:B`]
           GROUP_INVARIANTS_LEFT_COSET) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `left_coset (G:K group) g`;
    `\X:K->bool. (act:K->B->B) (@y. y IN X) x`;
    `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
   GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let MODULE_HOMOMORPHISM_GROUP_MODULE_RELATIVE_NORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h)
        ==> module_homomorphism r
             (module_on M (group_invariants (subgroup_generated G h) M act),
              module_on M (group_invariants G M act))
             (group_module_relative_norm G h M act)`,
  PURE_REWRITE_TAC[module_on] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `h:K->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_invariants (subgroup_generated G h) (V:B group,e:A->B->B)
                     (act:K->B->B) subgroup_of V /\
    group_invariants (G:K group) (V,e) act subgroup_of V`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_RELATIVE_NORM_INVARIANT THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_invariants (subgroup_generated (G:K group) h)
                              (V:B group,e:A->B->B) (act:K->B->B)
        ==> x IN group_carrier V`
  ASSUME_TAC THENL
   [SIMP_TAC[group_invariants; IN_ELIM_THM; FST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
        ==> (@g:K. g IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_relative_norm; FST] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum V {left_coset G g h |g| g IN group_carrier (G:K group)}
       (\X. group_mul V ((act:K->B->B) (@g. g IN X) x)
        (act (@g. g IN X) y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V {left_coset G g h |g| g IN group_carrier (G:K group)}
     (\X. (e:A->B->B) a ((act:K->B->B) (@g. g IN X) x))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`V:B group`; `V:B group`; `(e:A->B->B) a`;
    `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
    `\X:K->bool. (act:K->B->B) (@g. g IN X) x`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[MODULE_SMUL; MODULE_SMUL_MUL];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let GROUP_MODULE_RELATIVE_NORM_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        x IN group_invariants G M act
        ==> group_module_relative_norm G h M act x =
            group_pow (FST M) x (CARD(group_cosets G h))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G} /\
    CARD(group_cosets G h) =
    CARD {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS;
                 CARD_LEFT_COSETS_GROUP_COSETS];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN group_invariants (G:K group) (M:B group#(A->B->B))
                                     (act:K->B->B)` THEN
  REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[group_module_relative_norm] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset G g h |g| g IN group_carrier (G:K group)} (\X. x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Groups of units. An action of G on a ring R by ring homomorphisms makes   *)
(* the group of units of R, as a module over the integers (zmodule), a       *)
(* G-module, and likewise every subgroup of the units that the action maps   *)
(* into itself.                                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_UNIT_GROUP_ACTION = prove
 (`!G (R:B ring) (act:K->B->B).
        group_action G (ring_carrier R) act /\
        (!g. g IN group_carrier G ==> ring_homomorphism(R,R) (act g))
        ==> group_module integer_ring G (zmodule(unit_group R)) act`,
  REWRITE_TAC[zmodule] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_homomorphism (unit_group R,unit_group R) ((act:K->B->B) g)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[group_module; FST] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[zmodule] MODULE_ZMODULE; ABELIAN_UNIT_GROUP];
    REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; FST; SND; ETA_AX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; MATCH_MP GROUP_HOMOMORPHISM_ZPOW th])]);;

let GROUP_MODULE_UNIT_SUBGROUP_ACTION = prove
 (`!G (R:B ring) (act:K->B->B) s.
        group_action G (ring_carrier R) act /\
        (!g. g IN group_carrier G ==> ring_homomorphism(R,R) (act g)) /\
        s subgroup_of unit_group R /\
        (!g x. g IN group_carrier G /\ x IN s ==> act g x IN s)
        ==> group_module integer_ring G
             (zmodule(subgroup_generated (unit_group R) s)) act`,
  REWRITE_TAC[zmodule] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                 `(unit_group R,\j x. group_zpow (unit_group R) x j):
                  B group#(int->B->B)`;
                 `act:K->B->B`; `s:B->bool`]
    GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  REWRITE_TAC[module_on; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[zmodule] GROUP_MODULE_UNIT_GROUP_ACTION;
               group_submodule; submodule; FST; SND; IN_SUBGROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo n. A G-module over the integers that n annihilates is,   *)
(* with the same scalar multiplication, a G-module over integer_mod_ring n,  *)
(* and a homomorphism of G-modules over the integers is one over             *)
(* integer_mod_ring n (as module homomorphisms, isomorphisms and short exact *)
(* sequences are, by MODULE_MAPS_INTEGER_MOD_RING in Algebra/modules.ml). So *)
(* the quotient of a G-module M over the integers by a G-submodule that      *)
(* contains n M is a G-module over integer_mod_ring n, in particular the     *)
(* reduction M / p M, where p M is written                                   *)
(* IMAGE (SND M (&p)) (group_carrier(FST M)). The reductions of a short      *)
(* exact sequence M1 -> M2 -> M3 of G-modules form a short exact sequence of *)
(* G-modules over integer_mod_ring p when M3 has no p-torsion, and the       *)
(* reduction of an isomorphism of G-modules is one; the induced maps are     *)
(* written with a chosen element of the coset, as for quotients.             *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_INTEGER_MOD_RING_KILLED = prove
 (`!n G (M:B group#(int->B->B)) (act:K->B->B).
        group_module integer_ring G M act /\
        (!x. x IN group_carrier(FST M) ==> SND M (&n) x = group_id(FST M))
        ==> group_module (integer_mod_ring n) G M act`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module; module_homomorphism] THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  SMT_TAC[MODULE_INTEGER_MOD_RING_KILLED]);;

let GROUP_MODULE_HOMOMORPHISM_INTEGER_MOD_RING = prove
 (`!n G (M:B group#(int->B->B)) (N:C group#(int->C->C))
     (act:K->B->B) act' f.
        group_module_homomorphism integer_ring G (M,N) (act,act') f
        ==> group_module_homomorphism (integer_mod_ring n) G (M,N)
             (act,act') f`,
  SIMP_TAC[group_module_homomorphism; MODULE_MAPS_INTEGER_MOD_RING]);;

let GROUP_MODULE_QUOTIENT_INTEGER_MOD_RING = prove
 (`!n G (M:B group#(int->B->B)) (act:K->B->B) s.
        group_module integer_ring G M act /\
        group_submodule integer_ring G M act s /\
        IMAGE (SND M (&n)) (group_carrier(FST M)) SUBSET s
        ==> group_module (integer_mod_ring n) G (quotient_module M s)
             (group_module_quotient_action M s act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_INTEGER_MOD_RING_KILLED THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`integer_ring`; `FST(M:B group#(int->B->B))`;
                 `SND(M:B group#(int->B->B))`; `s:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[group_submodule; group_module]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`&n:int`; `x:B`]) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  SUBGOAL_THEN
   `!(P:B group#(int->B->B)) t.
        FST(quotient_module P t) = quotient_group (FST P) t /\
        (!a X. SND(quotient_module P t) a X =
               group_setmul (FST P) t (IMAGE (SND P a) X))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; quotient_module; FST; SND]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(s:B->bool) normal_subgroup_of FST(M:B group#(int->B->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                  GROUP_MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `SND(M:B group#(int->B->B)) (&n) x IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET]);;

let GROUP_MODULE_REDUCTION = prove
 (`!p G (M:B group#(int->B->B)) (act:K->B->B).
        group_module integer_ring G M act
        ==> group_module (integer_mod_ring p) G
             (quotient_module M (IMAGE (SND M (&p)) (group_carrier(FST M))))
             (group_module_quotient_action M
               (IMAGE (SND M (&p)) (group_carrier(FST M))) act)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_QUOTIENT_INTEGER_MOD_RING THEN
  ASM_SIMP_TAC[GROUP_SUBMODULE_IMAGE_SMUL; INTEGER_RING; IN_UNIV;
               SUBSET_REFL]);;

(* Reduction modulo p is exact on M1 -> M2 -> M3 when M3 has no p-torsion:   *)
(* u x in p M2 implies x in p M1, and an element y of M2 with v y in p M3    *)
(* differs from an element of u(M1) by an element of p M2.                   *)
let GROUP_MODULE_REDUCTION_SHORT_EXACT = prove
 (`!p G (M1:B group#(int->B->B)) (act1:K->B->B) (M2:C group#(int->C->C))
    act2 (M3:D group#(int->D->D)) act3 u v.
        group_module integer_ring G M1 act1 /\
        group_module integer_ring G M2 act2 /\
        group_module integer_ring G M3 act3 /\
        group_module_homomorphism integer_ring G (M1,M2) (act1,act2) u /\
        group_module_homomorphism integer_ring G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence integer_ring (M1,M2,M3) (u,v) /\
        (!z. z IN group_carrier(FST M3) /\ SND M3 (&p) z = group_id(FST M3)
             ==> z = group_id(FST M3))
        ==> group_module_homomorphism (integer_mod_ring p) G
             (quotient_module M1
               (IMAGE (SND M1 (&p)) (group_carrier(FST M1))),
              quotient_module M2
               (IMAGE (SND M2 (&p)) (group_carrier(FST M2))))
             (group_module_quotient_action M1
               (IMAGE (SND M1 (&p)) (group_carrier(FST M1))) act1,
              group_module_quotient_action M2
               (IMAGE (SND M2 (&p)) (group_carrier(FST M2))) act2)
             (\X. right_coset (FST M2)
                   (IMAGE (SND M2 (&p)) (group_carrier(FST M2)))
                   (u(@x. x IN X))) /\
            group_module_homomorphism (integer_mod_ring p) G
             (quotient_module M2
               (IMAGE (SND M2 (&p)) (group_carrier(FST M2))),
              quotient_module M3
               (IMAGE (SND M3 (&p)) (group_carrier(FST M3))))
             (group_module_quotient_action M2
               (IMAGE (SND M2 (&p)) (group_carrier(FST M2))) act2,
              group_module_quotient_action M3
               (IMAGE (SND M3 (&p)) (group_carrier(FST M3))) act3)
             (\X. right_coset (FST M3)
                   (IMAGE (SND M3 (&p)) (group_carrier(FST M3)))
                   (v(@x. x IN X))) /\
            short_exact_module_sequence (integer_mod_ring p)
             (quotient_module M1
               (IMAGE (SND M1 (&p)) (group_carrier(FST M1))),
              quotient_module M2
               (IMAGE (SND M2 (&p)) (group_carrier(FST M2))),
              quotient_module M3
               (IMAGE (SND M3 (&p)) (group_carrier(FST M3))))
             ((\X. right_coset (FST M2)
                    (IMAGE (SND M2 (&p)) (group_carrier(FST M2)))
                    (u(@x. x IN X))),
              (\X. right_coset (FST M3)
                    (IMAGE (SND M3 (&p)) (group_carrier(FST M3)))
                    (v(@x. x IN X))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n1 = IMAGE (SND(M1:B group#(int->B->B)) (&p)) (group_carrier(FST M1))` THEN
  ABBREV_TAC
   `n2 = IMAGE (SND(M2:C group#(int->C->C)) (&p)) (group_carrier(FST M2))` THEN
  ABBREV_TAC
   `n3 = IMAGE (SND(M3:D group#(int->D->D)) (&p)) (group_carrier(FST M3))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_submodule integer_ring G (M1:B group#(int->B->B)) act1 n1 /\
    group_submodule integer_ring G (M2:C group#(int->C->C)) act2 n2 /\
    group_submodule integer_ring (G:K group) (M3:D group#(int->D->D)) act3 n3`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n1"; "n2"; "n3"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMAGE_SMUL THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> concl th = t)))
   [`group_module integer_ring (G:K group) (M1:B group#(int->B->B)) act1`;
    `group_module integer_ring (G:K group) (M2:C group#(int->C->C)) act2`;
    `group_module integer_ring (G:K group) (M3:D group#(int->D->D)) act3`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [short_exact_module_sequence]) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE;
              REWRITE_RULE[group_image] MODULE_EPIMORPHISM;
              module_exactness] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(int->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(int->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(int->D->D)))) /\
    (!n x. x IN group_carrier(FST M1) ==> u(SND M1 n x) = SND M2 n (u x)) /\
    (!n y. y IN group_carrier(FST M2) ==> v(SND M2 n y) = SND M3 n (v y)) /\
    group_homomorphism (FST M1,FST M2) u /\
    group_homomorphism (FST M2,FST M3) v`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism] o
      check (fun th -> can (fun t -> fst(dest_const(fst(strip_comb t))) =
                                     "module_homomorphism") (concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "module_homomorphism"))) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(int->B->B)))
         ==> (v:C->D)((u:B->C) x) = group_id(FST(M3:D group#(int->D->D)))) /\
    (!y. y IN group_carrier(FST(M2:C group#(int->C->C))) /\
         v y = group_id(FST M3)
         ==> ?x. x IN group_carrier(FST M1) /\ u x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image (FST(M1:B group#(int->B->B)),FST(M2:C group#(int->C->C)))
                  (u:B->C) =
      group_kernel (FST M2,FST(M3:D group#(int->D->D))) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN n1 ==> (u:B->C) x IN n2) /\ (!y. y IN n2 ==> (v:C->D) y IN n3)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n1"; "n2"; "n3"] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(int->B->B))) /\ (u:B->C) x IN n2
        ==> x IN n1`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    UNDISCH_TAC `(u:B->C) x IN n2` THEN EXPAND_TAC "n2" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?z. z IN group_carrier(FST(M1:B group#(int->B->B))) /\
                      (u:B->C) z = y`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (M1:B group#(int->B->B)) (&p) z IN group_carrier(FST M1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `M1:B group#(int->B->B)`]
        MODULE_SMUL_GEN) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    EXPAND_TAC "n1" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_THEN t (K ALL_TAC))
   [`!z. z IN group_carrier(FST(M3:D group#(int->D->D))) /\
         SND M3 (&p) z = group_id(FST M3)
         ==> z = group_id(FST M3)`;
    `!x y. x IN group_carrier(FST(M1:B group#(int->B->B))) /\
           y IN group_carrier(FST M1) /\ (u:B->C) x = u y
           ==> x = y`] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M1:B group#(int->B->B)`;
                 `M2:C group#(int->C->C)`; `act1:K->B->B`; `act2:K->C->C`;
                 `n1:B->bool`; `n2:C->bool`; `u:B->C`]
    GROUP_MODULE_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M2:C group#(int->C->C)`;
                 `M3:D group#(int->D->D)`; `act2:K->C->C`; `act3:K->D->D`;
                 `n2:C->bool`; `n3:D->bool`; `v:C->D`]
    GROUP_MODULE_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M1:B group#(int->B->B)`;
                 `act1:K->B->B`; `n1:B->bool`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M2:C group#(int->C->C)`;
                 `act2:K->C->C`; `n2:C->bool`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M3:D group#(int->D->D)`;
                 `act3:K->D->D`; `n3:D->bool`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `short_exact_module_sequence integer_ring
     (quotient_module (M1:B group#(int->B->B)) n1,
      quotient_module (M2:C group#(int->C->C)) n2,
      quotient_module (M3:D group#(int->D->D)) n3)
     ((\X. right_coset (FST M2) n2 ((u:B->C) (@x. x IN X))),
      (\X. right_coset (FST M3) n3 ((v:C->D) (@x. x IN X))))`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[MODULE_MAPS_INTEGER_MOD_RING;
                 GROUP_MODULE_HOMOMORPHISM_INTEGER_MOD_RING]] THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
              REWRITE_RULE[group_image] MODULE_EPIMORPHISM;
              module_exactness] THEN
  MAP_EVERY (fun (q1,q2) ->
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_module_homomorphism] o
      check (fun th -> can (find_term ((=) q1)) (concl th) &&
                       can (find_term ((=) q2)) (concl th) &&
                       can (fun t -> fst(dest_const(fst(strip_comb t))) =
                                     "group_module_homomorphism") (concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "group_module_homomorphism")))
   [`quotient_module (M1:B group#(int->B->B)) n1`,
    `quotient_module (M2:C group#(int->C->C)) n2`;
    `quotient_module (M2:C group#(int->C->C)) n2`,
    `quotient_module (M3:D group#(int->D->D)) n3`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  SUBGOAL_THEN
   `group_id(FST(quotient_module (M3:D group#(int->D->D)) n3)) = n3`
  SUBST1_TAC THENL
   [REWRITE_TAC[quotient_module] THEN MATCH_MP_TAC QUOTIENT_GROUP_ID THEN
    ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                  GROUP_MODULE_IMP_ABELIAN_GROUP;
                  GROUP_SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(n1:B->bool) subgroup_of FST(M1:B group#(int->B->B)) /\
    (n2:C->bool) subgroup_of FST(M2:C group#(int->C->C)) /\
    (n3:D->bool) subgroup_of FST(M3:D group#(int->D->D))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `n1:B->bool`)) (concl th) &&
      can (find_term ((=) `n2:C->bool`)) (concl th) &&
      not(can (find_term ((=) `n3:D->bool`)) (concl th)) &&
      can (find_term ((=) `group_carrier(FST(M1:B group#(int->B->B)))`))
          (concl th))) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `X:C->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `Y:B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `(u:B->C) x` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RIGHT_COSET_ID THEN ASM_SMT_TAC[subgroup_of]];
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
      EXPAND_TAC "n3" THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:D` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?y'. y' IN group_carrier(FST(M2:C group#(int->C->C))) /\
                         (v:C->D) y' = w`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND (M2:C group#(int->C->C)) (&p) y' IN group_carrier(FST M2) /\
        SND M2 (&p) y' IN n2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`integer_ring`; `M2:C group#(int->C->C)`]
            MODULE_SMUL_GEN) THEN
          ANTS_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
          EXPAND_TAC "n2" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?x. x IN group_carrier(FST(M1:B group#(int->B->B))) /\
            (u:B->C) x = group_mul (FST(M2:C group#(int->C->C)))
                          (group_inv (FST M2) (SND M2 (&p) y')) y`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
          MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) o check (fun th ->
            concl th = `group_homomorphism
              (FST(M2:C group#(int->C->C)),FST(M3:D group#(int->D->D)))
              (v:C->D)`)) THEN
        MATCH_MP_TAC GROUP_MUL_LINV THEN
        MP_TAC(ISPECL [`integer_ring`; `M3:D group#(int->D->D)`]
          MODULE_SMUL_GEN) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
        ALL_TAC] THEN
      EXISTS_TAC `right_coset (FST(M1:B group#(int->B->B))) n1 x` THEN
      CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]] THEN
      ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RIGHT_COSET_RIGHT_COSET o
        rand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV] THEN ASM_SMT_TAC[subgroup_of];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`FST(M2:C group#(int->C->C))`; `n2:C->bool`;
        `group_inv (FST(M2:C group#(int->C->C))) (SND M2 (&p) y')`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[subgroup_of]];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Z:D->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `Y:C->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `(v:C->D) y` THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?y. y IN group_carrier(FST(M2:C group#(int->C->C))) /\
                        (v:C->D) y = z`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `right_coset (FST(M2:C group#(int->C->C))) n2 y` THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[]]]);;

let GROUP_MODULE_REDUCTION_ISOMORPHISM = prove
 (`!p G (M:B group#(int->B->B)) (N:C group#(int->C->C)) (act:K->B->B) act' f.
        group_module integer_ring G M act /\
        group_module integer_ring G N act' /\
        group_module_homomorphism integer_ring G (M,N) (act,act') f /\
        module_isomorphism integer_ring (M,N) f
        ==> group_module_homomorphism (integer_mod_ring p) G
             (quotient_module M (IMAGE (SND M (&p)) (group_carrier(FST M))),
              quotient_module N (IMAGE (SND N (&p)) (group_carrier(FST N))))
             (group_module_quotient_action M
               (IMAGE (SND M (&p)) (group_carrier(FST M))) act,
              group_module_quotient_action N
               (IMAGE (SND N (&p)) (group_carrier(FST N))) act')
             (\X. right_coset (FST N)
                   (IMAGE (SND N (&p)) (group_carrier(FST N)))
                   (f(@x. x IN X))) /\
            module_isomorphism (integer_mod_ring p)
             (quotient_module M (IMAGE (SND M (&p)) (group_carrier(FST M))),
              quotient_module N (IMAGE (SND N (&p)) (group_carrier(FST N))))
             (\X. right_coset (FST N)
                   (IMAGE (SND N (&p)) (group_carrier(FST N)))
                   (f(@x. x IN X)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `N:C group#(int->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `f:B->C`] GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M:B group#(int->B->B)))
         ==> (f:B->C) x IN group_carrier(FST(N:C group#(int->C->C))) /\
             f(SND M (&p) x) = SND N (&p) (f x)) /\
    (!y. y IN group_carrier(FST N)
         ==> (g:C->B) y IN group_carrier(FST M) /\
             g(SND N (&p) y) = SND M (&p) (g y))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IN_CARRIER] THEN
    RULE_ASSUM_TAC
     (REWRITE_RULE[module_homomorphism; INTEGER_RING; IN_UNIV]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN IMAGE (SND(M:B group#(int->B->B)) (&p)) (group_carrier(FST M))
         ==> (f:B->C) x IN
             IMAGE (SND(N:C group#(int->C->C)) (&p)) (group_carrier(FST N))) /\
    (!y. y IN IMAGE (SND N (&p)) (group_carrier(FST N))
         ==> (g:C->B) y IN IMAGE (SND M (&p)) (group_carrier(FST M)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `&p:int`] GROUP_SUBMODULE_IMAGE_SMUL) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `N:C group#(int->C->C)`;
                 `act':K->C->C`; `&p:int`] GROUP_SUBMODULE_IMAGE_SMUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  ABBREV_TAC
   `pN = IMAGE (SND(N:C group#(int->C->C)) (&p)) (group_carrier(FST N))` THEN
  ABBREV_TAC
   `pM = IMAGE (SND(M:B group#(int->B->B)) (&p)) (group_carrier(FST M))` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `N:C group#(int->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `pM:B->bool`; `pN:C->bool`; `f:B->C`]
    GROUP_MODULE_QUOTIENT_MAP) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `N:C group#(int->C->C)`;
                 `M:B group#(int->B->B)`; `act':K->C->C`; `act:K->B->B`;
                 `pN:C->bool`; `pM:B->bool`; `g:C->B`]
    GROUP_MODULE_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_INTEGER_MOD_RING] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `p:num`
    MODULE_MAPS_INTEGER_MOD_RING))) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `\Y. right_coset (FST(M:B group#(int->B->B))) pM
                    ((g:C->B)(@y. y IN Y))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`; `act:K->B->B`;
    `pM:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `N:C group#(int->C->C)`; `act':K->C->C`;
    `pN:C->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Co-induced modules. For a subgroup h of G and a module M with an action   *)
(* of h, group_coinduced G h M act is the module of the functions f from G   *)
(* to M, EXTENSIONAL on the carrier of G, with f(y x) = y (f x) for y in h:  *)
(* a submodule of the product of copies of M, with the pointwise operations. *)
(* It is finite when M is finite and h has finite index. G acts by           *)
(* (g f)(x) = f(x g) (group_coinduced_action), which makes it a G-module.    *)
(* For the trivial subgroup, with the trivial action on M, it is the module  *)
(* of all the functions from G to M, which is finitely generated when G is   *)
(* finite and M is a free module of finite rank over the integers.           *)
(* Evaluation at an element of G is a homomorphism of groups to M, so that   *)
(* sums are evaluated pointwise, and evaluation at the identity is a module  *)
(* homomorphism that is compatible with the inclusion of h in G. An element  *)
(* is G-invariant exactly when it is a constant function whose value is      *)
(* h-invariant.                                                              *)
(* ------------------------------------------------------------------------- *)

let group_coinduced = new_definition
 `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B) =
        module_on (product_module (group_carrier G) (\x:K. M))
         {f | f IN cartesian_product (group_carrier G)
                                     (\x:K. group_carrier(FST M)) /\
              !y x. y IN h /\ x IN group_carrier G
                    ==> f(group_mul G y x) = act y (f x)}`;;

let GROUP_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> module r (group_coinduced G h M act) /\
            group_carrier(FST(group_coinduced G h M act)) =
            {f | f IN cartesian_product (group_carrier G)
                                        (\x:K. group_carrier(FST M)) /\
                 !y x. y IN h /\ x IN group_carrier G
                       ==> f(group_mul G y x) = act y (f x)} /\
            group_id(FST(group_coinduced G h M act)) =
            RESTRICTION (group_carrier G) (\x. group_id(FST M)) /\
            group_inv(FST(group_coinduced G h M act)) =
            (\f. RESTRICTION (group_carrier G)
                             (\x. group_inv (FST M) (f x))) /\
            group_mul(FST(group_coinduced G h M act)) =
            (\f g. RESTRICTION (group_carrier G)
                               (\x. group_mul (FST M) (f x) (g x))) /\
            SND(group_coinduced G h M act) =
            (\a f. RESTRICTION (group_carrier G) (\x. SND M a (f x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `h:K->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (G:K group) h) = h`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN h ==> (y:K) IN group_carrier G) /\
    (!y x. y IN h /\ x IN group_carrier G
           ==> group_mul G y x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SIMP_TAC[SUBSET; GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                 `\x:K. (V:B group,e:A->B->B)`] MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[product_module; FST; SND] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL o
    check (fun th ->
      concl th = `module (r:A ring) (V:B group,e:A->B->B)`)) THEN
  SUBGOAL_THEN
   `{f | f IN cartesian_product (group_carrier G) (\x:K. group_carrier V) /\
         !y x. y IN h /\ x IN group_carrier G
               ==> f(group_mul G y x) = (act:K->B->B) y (f x)}
    subgroup_of product_group (group_carrier G) (\x:K. V)`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; PRODUCT_GROUP] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_INV;
                                   GROUP_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_coinduced; module_on; product_module;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; PRODUCT_GROUP; FST; SND] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[submodule] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
    MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION]);;

let IN_GROUP_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> (f IN group_carrier(FST(group_coinduced G h M act)) <=>
             f IN EXTENSIONAL (group_carrier G) /\
             (!x. x IN group_carrier G ==> f x IN group_carrier(FST M)) /\
             (!y x. y IN h /\ x IN group_carrier G
                    ==> f(group_mul G y x) = act y (f x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP GROUP_COINDUCED th]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN; CONJ_ASSOC]);;

let FINITE_GROUP_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
     h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
     FINITE(group_cosets G h) /\ FINITE(group_carrier(FST M))
     ==> FINITE(group_carrier(FST(group_coinduced G h M act)))`,
  REWRITE_TAC[group_cosets] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`;
                   `h:K->bool`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(SMT[FINITE_IMAGE_INJ_EQ]
     `!f:(K->B)->((K->bool)->B) s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ FINITE(IMAGE f s)
        ==> FINITE s`) THEN
    EXISTS_TAC `\f:K->B. RESTRICTION
                {right_coset G h x | x | x IN group_carrier G}
                           (\X:K->bool. f(@x. x IN X))` THEN
    SUBGOAL_THEN `!x:K. x IN group_carrier G
                  ==> (@y. y IN right_coset G h x) IN right_coset G h x /\
                      (@y. y IN right_coset G h x) IN group_carrier G`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC(MESON[] `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [ASM_MESON_TAC[RIGHT_COSET_NONEMPTY; MEMBER_NOT_EMPTY];
        MATCH_MP_TAC(SET_RULE
         `(s:K->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
        REWRITE_TAC[right_coset; group_setmul; SUBSET; FORALL_IN_GSPEC;
                    IN_SING] THEN
        ASM_SMT_TAC[subgroup_of; SUBSET; GROUP_MUL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f1:K->B`; `f2:K->B`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
  ASM_CASES_TAC `(g:K) IN group_carrier G` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `right_coset G h (g:K)`) THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  SUBGOAL_THEN `?x:K. x IN group_carrier G /\ right_coset G h g =
                right_coset G h x`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `g:K` (ASSUME
     `!x:K. x IN group_carrier G
            ==> (@y. y IN right_coset G h x) IN right_coset G h x /\
                (@y. y IN right_coset G h x) IN group_carrier G`)) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `t = @y:K. y IN right_coset G h g` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:K) IN right_coset G h g /\ t IN group_carrier G`
     STRIP_ASSUME_TAC THENL [EXPAND_TAC "t" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `t:K`; `g:K`] IN_RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN DISCH_TAC THEN
  ABBREV_TAC `y = group_mul G (t:K) (group_inv G g)` THEN
    SUBGOAL_THEN `t = group_mul G (y:K) g` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                                        GROUP_MUL_RID];
      ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) y ((f1:K->B) g) = act y (f2 g)` MP_TAC THENL
     [UNDISCH_TAC `(f1:K->B) t = f2 t` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
    SUBGOAL_THEN
     `group_action (subgroup_generated G (h:K->bool))
        (group_carrier(FST(M:B group#(A->B->B)))) (act:K->B->B)`
     ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:K) IN group_carrier(subgroup_generated G h)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(INST [`y:K`,`g:K`; `(f1:K->B) g`,`x:B`; `(f2:K->B) g`,`y:B`]
      (ISPECL [`subgroup_generated G (h:K->bool)`;
               `group_carrier(FST(M:B group#(A->B->B)))`; `act:K->B->B`]
        GROUP_ACTION_INJECTIVE)) THEN
    ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{u:(K->bool)->B |
         (!X. X IN {right_coset G h x | x | x IN group_carrier G}
              ==> u X IN group_carrier(FST(M:B group#(A->B->B)))) /\
         (!X. ~(X IN {right_coset G h x | x | x IN group_carrier G})
              ==> u X = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION] THEN
      X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      X_GEN_TAC `X:K->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:K` STRIP_ASSUME_TAC) THEN
      COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!i:K. i IN group_carrier G ==> (f:K->B) i IN s`)
          (concl th))) THEN
      ASM_SIMP_TAC[]]]);;

let GROUP_HOMOMORPHISM_COINDUCED_EVAL = prove
 (`!G h (M:B group#(A->B->B)) (act:K->B->B) x.
        x IN group_carrier G
        ==> group_homomorphism (FST(group_coinduced G h M act),FST M)
                               (\f. f x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_coinduced; module_on; FST_PRODUCT_MODULE] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  MP_TAC(ISPECL [`\x:K. FST(M:B group#(A->B->B))`; `group_carrier(G:K group)`;
                 `x:K`] GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_COINDUCED_GROUP_SUM_EVAL = prove
 (`!G h (M:B group#(A->B->B)) (act:K->B->B) (k:I->bool) (ff:I->K->B) z.
        abelian_group(FST M) /\ FINITE k /\
        (!i. i IN k
             ==> ff i IN group_carrier(FST(group_coinduced G h M act))) /\
        z IN group_carrier G
        ==> group_sum (FST(group_coinduced G h M act)) k ff z =
            group_sum (FST M) k (\i. ff i z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))`;
    `FST(M:B group#(A->B->B))`; `\f:K->B. f z`; `k:I->bool`; `ff:I->K->B`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_COINDUCED_EVAL] THEN
  REWRITE_TAC[group_coinduced; module_on; FST_PRODUCT_MODULE] THEN
  MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP]);;

let group_coinduced_action = new_definition
 `group_coinduced_action (G:K group) g (f:K->B) =
        RESTRICTION (group_carrier G) (\x. f(group_mul G x g))`;;

let GROUP_MODULE_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> group_module r G (group_coinduced G h M act)
                             (group_coinduced_action G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[group_module; group_action; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_ELIM_THM; group_coinduced_action; IN_CARTESIAN_PRODUCT;
              RESTRICTION_IN_EXTENSIONAL;
    MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  SUBGOAL_THEN
   `(!y. y IN h ==> (y:K) IN group_carrier G)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
   `!s f (g:K->B). g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
                   ==> RESTRICTION s f = g`)) THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_MUL_ASSOC;
                                 GROUP_MUL_RID; GROUP_ID;
                                 RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL;
                                 RESTRICTION_IN_EXTENSIONAL]);;

let GROUP_COINDUCED_TRIVIAL_SUBGROUP_EQ_PRODUCT_MODULE = prove
 (`!(G:K group) (M:B group#(A->B->B)).
        group_coinduced G {group_id G} M (\g x. x) =
        product_module (group_carrier G) (\x. M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_coinduced; module_on; product_module; FST; SND] THEN
  SUBGOAL_THEN
   `{f | f IN cartesian_product (group_carrier G)
                (\x:K. group_carrier(FST(M:B group#(A->B->B)))) /\
         !y x. y IN {group_id G} /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x} =
    group_carrier(product_group (group_carrier G) (\x:K. FST M))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[GROUP_MUL_LID];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]);;

let GROUP_COINDUCED_TRIVIAL_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)).
        module r M
        ==> group_module r G
             (group_coinduced G {group_id G} M (\g:K x:B. x))
             (group_coinduced_action G) /\
            (!f. f IN group_carrier(FST(group_coinduced G {group_id G} M
                                                        (\g:K x:B. x))) <=>
                 f IN EXTENSIONAL (group_carrier G) /\
                 !x. x IN group_carrier G ==> f x IN group_carrier(FST M)) /\
            group_id(FST(group_coinduced G {group_id G} M (\g:K x:B. x))) =
            RESTRICTION (group_carrier G) (\x. group_id(FST M)) /\
            group_inv(FST(group_coinduced G {group_id G} M (\g:K x:B. x))) =
            (\f. RESTRICTION (group_carrier G)
                             (\x. group_inv (FST M) (f x))) /\
            group_mul(FST(group_coinduced G {group_id G} M (\g:K x:B. x))) =
            (\f g. RESTRICTION (group_carrier G)
                               (\x. group_mul (FST M) (f x) (g x))) /\
            SND(group_coinduced G {group_id G} M (\g:K x:B. x)) =
            (\a f. RESTRICTION (group_carrier G) (\x. SND M a (f x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    ASM_SIMP_TAC[TRIVIAL_SUBGROUP_OF; GROUP_MODULE_TRIVIAL];
    REWRITE_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP_EQ_PRODUCT_MODULE;
                PRODUCT_MODULE; IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN]]);;

let FINITELY_GENERATED_COINDUCED_FREE_MODULE = prove
 (`!(G:K group) (S:Y->bool).
        FINITE(group_carrier G) /\ FINITE S
        ==> finitely_generated_module integer_ring
             (group_coinduced G {group_id G} (free_module integer_ring S)
                (\g:K z:Y->int. z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                 `free_module integer_ring (S:Y->bool)`]
    GROUP_COINDUCED_TRIVIAL_SUBGROUP) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gm")
   (CONJUNCTS_THEN2 (LABEL_TAC "in")
   (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `module integer_ring
     (group_coinduced G {group_id G} (free_module integer_ring (S:Y->bool))
        (\g:K z:Y->int. z))`
  (LABEL_TAC "mPX") THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:K#Y->int.
      RESTRICTION (group_carrier G) (\x. RESTRICTION S (\y. c(x,y))) IN
      group_carrier(FST(group_coinduced G {group_id G}
                          (free_module integer_ring (S:Y->bool))
                          (\g:K z:Y->int. z)))`
  (LABEL_TAC "Ein") THENL
   [X_GEN_TAC `c:K#Y->int` THEN USE_THEN "in" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:K#Y->int`,`:B`]
    FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  EXISTS_TAC
   `free_module integer_ring (group_carrier(G:K group) CROSS (S:Y->bool))` THEN
  EXISTS_TAC
   `\c:K#Y->int. RESTRICTION (group_carrier G)
                   (\x. RESTRICTION (S:Y->bool) (\y. c(x,y)))` THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_CROSS] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c1:K#Y->int`; `c2:K#Y->int`] THEN STRIP_TAC THEN
    REWRITE_TAC[FREE_MODULE; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; FREE_MODULE] THEN
    X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_CROSS];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `f:K->Y->int` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:K#Y->int` (CONJUNCTS_THEN2 SUBST1_TAC
      (K ALL_TAC))) THEN
    USE_THEN "Ein" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier(G:K group) CROSS (S:Y->bool))
      (\i. (f:K->Y->int) (FST i) (SND i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_SIMP_TAC[FINITE_CROSS; INTEGER_RING; IN_UNIV]] THEN
  UNDISCH_TAC
   `(f:K->Y->int) IN
    group_carrier(FST(group_coinduced G {group_id G}
                        (free_module integer_ring (S:Y->bool))
                        (\g:K z:Y->int. z)))` THEN
  USE_THEN "in" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:K group)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `S:Y->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN];
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `y:Y` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_CROSS]);;

let MODULE_HOMOMORPHISM_COINDUCED_EVAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> module_homomorphism r (group_coinduced G h M act,M)
                                  (\f. f(group_id G)) /\
            !g f. g IN h /\ f IN group_carrier(FST(group_coinduced G h M act))
                  ==> group_coinduced_action G g f (group_id G) =
                      act g (f(group_id G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  group_coinduced_action] THEN
  SIMP_TAC[RESTRICTION; GROUP_ID] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `group_id G:K`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "act" with _ -> false))
          (concl th) = false)) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  ASM_SIMP_TAC[SUBSET; GROUP_MUL_LID; GROUP_MUL_RID]);;

let GROUP_INVARIANTS_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h u.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> (u IN group_invariants G (group_coinduced G h M act)
                                     (group_coinduced_action G) <=>
             u(group_id G) IN
             group_invariants (subgroup_generated G h) M act /\
             u = RESTRICTION (group_carrier G) (\x. u(group_id G)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
    can (find_term ((=) `h subgroup_of (G:K group)`)) (concl th))) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (G:K group) h) = h`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN h ==> (y:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_invariants; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  group_coinduced_action] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:K->B)(group_id G) IN group_carrier(FST(M:B group#(A->B->B))) /\
      (!y. y IN h ==> (act:K->B->B) y (u(group_id G)) = u y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`y:K`; `group_id G:K`] o
        check (fun th -> can (find_term ((=) `h:K->bool`)) (concl th) &&
                         is_forall(concl th))) THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN group_carrier G ==> u g = (u:K->B)(group_id G)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "RESTRICTION"
                                 with _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
      REWRITE_TAC[RESTRICTION; GROUP_ID] THEN ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    ASM_SMT_TAC[IN];
    ALL_TAC] THEN
  ABBREV_TAC `m = (u:K->B)(group_id G)` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `u:K->B`)) THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION;
    MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Co-induction as a functor, and Frobenius reciprocity. A homomorphism u of *)
(* h-modules gives the homomorphism f |-> u o f of the co-induced G-modules, *)
(* and a short exact sequence of h-modules gives a short exact sequence of   *)
(* the co-induced modules. For a G-module M and an h-module N,               *)
(* f |-> (x |-> f x 1) takes the homomorphisms of G-modules from M to the    *)
(* module co-induced from N to the homomorphisms of h-modules from M to N;   *)
(* every homomorphism f of h-modules is the image of x |-> (g |-> f(g x)),   *)
(* and two homomorphisms of G-modules with the same image agree: the map is  *)
(* a bijection.                                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_HOMOMORPHISM_COINDUCED = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' u.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        group_module r (subgroup_generated G h) N act' /\
        group_module_homomorphism r (subgroup_generated G h) (M,N) (act,act') u
        ==> group_module_homomorphism r G
             (group_coinduced G h M act,group_coinduced G h N act')
             (group_coinduced_action G,group_coinduced_action G)
             (\f. RESTRICTION (group_carrier G) (\x. u(f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `group_module_homomorphism r (subgroup_generated G h)
      (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
      (u:B->C)` THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  group_coinduced_action] THEN
  SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; GROUP_MUL; GROUP_ID;
               GROUP_INV] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let GROUP_COINDUCED_SHORT_EXACT = prove
 (`!r G h (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M1 act1 /\
        group_module r (subgroup_generated G h) M2 act2 /\
        group_module r (subgroup_generated G h) M3 act3 /\
        group_module_homomorphism r (subgroup_generated G h) (M1,M2)
          (act1,act2) u /\
        group_module_homomorphism r (subgroup_generated G h) (M2,M3)
          (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence r
             (group_coinduced G h M1 act1,group_coinduced G h M2 act2,
              group_coinduced G h M3 act3)
             ((\f. RESTRICTION (group_carrier G) (\x. u(f x))),
              (\f. RESTRICTION (group_carrier G) (\x. v(f x))))`,
  let mentions s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`]
    GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`]
    GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `short_exact_module_sequence r
    (M1:B group#(A->B->B),M2:C group#(A->C->C),M3:D group#(A->D->D))
    (u:B->C,v:C->D)` THEN
  REWRITE_TAC[short_exact_module_sequence] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; module_exactness;
              REWRITE_RULE[group_image] MODULE_EPIMORPHISM] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
          y IN group_carrier(FST M1) /\ (u:B->C) x = u y
          ==> x = y`
   (fun uinj ->
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `(y:K->B) IN group_carrier(FST(group_coinduced G h
                 (M1:B group#(A->B->B)) (act1:K->B->B)))` THEN
    UNDISCH_TAC `(x:K->B) IN group_carrier(FST(group_coinduced G h
                   (M1:B group#(A->B->B)) (act1:K->B->B)))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
    ASM_CASES_TAC `(z:K) IN group_carrier G` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC uinj THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `z:K` o check (fun th ->
      is_eq(concl th) && head "RESTRICTION" (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    UNDISCH_TAC `group_image
                 (FST(M1:B group#(A->B->B)),FST(M2:C group#(A->C->C)))
                 (u:B->C) =
               group_kernel (FST M2,FST(M3:D group#(A->D->D))) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `group_module_homomorphism r (subgroup_generated G h)
        (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
        (u:B->C)` THEN
    REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `ff:K->C` THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    EQ_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
                  check (fun th ->
        head "subgroup_of" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `f:K->B`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G y x IN group_carrier (G:K group)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[GROUP_MUL; SUBSET]; ASM_SIMP_TAC[]];
        X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(u:B->C)((f:K->B) x)` o check (fun th ->
          is_forall(concl th) &&
          (let _,bd = dest_forall(concl th) in is_iff bd))) THEN
        MATCH_MP_TAC(TAUT `a ==> (a <=> b /\ c) ==> c`) THEN
        EXISTS_TAC `(f:K->B) x` THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier G
            ==> (@m. m IN group_carrier(FST(M1:B group#(A->B->B))) /\
                     (u:B->C) m = (ff:K->C) x) IN group_carrier(FST M1) /\
                u(@m. m IN group_carrier(FST M1) /\ u m = ff x) = ff x`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:K` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(ff:K->C) x` o check (fun th ->
          is_forall(concl th) &&
          (let _,bd = dest_forall(concl th) in is_iff bd))) THEN
        ASM_SIMP_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier G)
          (\x. @m. m IN group_carrier(FST(M1:B group#(A->B->B))) /\
                   (u:B->C) m = (ff:K->C) x)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
        ASM_CASES_TAC `(z:K) IN group_carrier G` THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        UNDISCH_TAC `EXTENSIONAL (group_carrier G) (ff:K->C)` THEN
        REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G y x IN group_carrier (G:K group)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
          head "subgroup_of" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC uinj THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(act1:K->B->B) y
          (@m. m IN group_carrier(FST(M1:B group#(A->B->B))) /\
               (u:B->C) m = (ff:K->C) x) IN group_carrier(FST M1)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                       `M1:B group#(A->B->B)`; `act1:K->B->B`]
          GROUP_MODULE_ACTION) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ASM_SIMP_TAC[]] THEN
      CONV_TAC SELECT_CONV THEN
      EXISTS_TAC
       `(act1:K->B->B) y (@m. m IN group_carrier(FST(M1:B group#(A->B->B))) /\
                              (u:B->C) m = (ff:K->C) x)` THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> head "module_homomorphism" (concl th) &&
          can (find_term ((=) `v:C->D`)) (concl th) &&
          mentions "group_coinduced" (concl th))) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `f3:K->D` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
    head "subgroup_of" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
    SUBGOAL_THEN
     `!x:K. x IN group_carrier G
            ==> (@t. t IN right_coset G h x) IN group_carrier G /\
                group_mul G x (group_inv G (@t. t IN right_coset G h x)) IN h`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(@t:K. t IN right_coset G h x) IN right_coset G h x`
      ASSUME_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:K` THEN
        ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
        ALL_TAC] THEN
      SUBGOAL_THEN `(@t:K. t IN right_coset G h x) IN group_carrier G`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(@t:K. t IN right_coset G h x) IN right_coset G h x` THEN
        REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `y0:K` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(@t:K. t IN right_coset G h x) IN right_coset G h x` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET] THEN
      DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_INV o
        CONJ (ASSUME `(h:K->bool) subgroup_of G`)) THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y x:K. y IN h /\ x IN group_carrier G
              ==> right_coset G h (group_mul G y x) = right_coset G h x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; GSYM GROUP_MUL_ASSOC;
                   GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:K. t IN group_carrier G
            ==> (@m. m IN group_carrier(FST(M2:C group#(A->C->C))) /\
                     (v:C->D) m = (f3:K->D) t) IN group_carrier(FST M2) /\
                v(@m. m IN group_carrier(FST M2) /\ v m = f3 t) = f3 t`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      UNDISCH_TAC
       `IMAGE (v:C->D) (group_carrier(FST(M2:C group#(A->C->C)))) =
        group_carrier(FST(M3:D group#(A->D->D)))` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `(f3:K->D) t`) THEN ASM_SIMP_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `group_module_homomorphism r (subgroup_generated G h)
      (M2:C group#(A->C->C),M3:D group#(A->D->D)) (act2:K->C->C,act3:K->D->D)
      (v:C->D)` THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M2:C group#(A->C->C)`; `act2:K->C->C`]
                     GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
                 SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier G)
       (\x:K. (act2:K->C->C)
               (group_mul G x (group_inv G (@t. t IN right_coset G h x)))
               (@m. m IN group_carrier(FST(M2:C group#(A->C->C))) /\
                    (v:C->D) m = (f3:K->D) (@t. t IN right_coset G h x)))` THEN
    REWRITE_TAC[RESTRICTION] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:K` THEN
      ASM_CASES_TAC `(z:K) IN group_carrier G` THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
        is_forall(concl th) &&
        (let _,bd = dest_forall(concl th) in
         is_imp bd && is_conj(rand bd) &&
         mentions "group_inv" (rand bd) &&
         mentions "right_coset" (rand bd)))) THEN
      ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
      TRANS_TAC EQ_TRANS
       `(act3:K->D->D) (group_mul G z (group_inv G t)) ((f3:K->D) t)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `z:K = group_mul G (group_mul G z (group_inv G t)) t`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_RID];
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            let c = concl th in is_forall c &&
            length(fst(strip_forall c)) = 2 &&
            can (find_term ((=) `f3:K->D`)) c)) THEN
          ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[]];
      SIMP_TAC[];
      X_GEN_TAC `z:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
        is_forall(concl th) &&
        (let _,bd = dest_forall(concl th) in
         is_imp bd && is_conj(rand bd) &&
         mentions "group_inv" (rand bd) &&
         mentions "right_coset" (rand bd)))) THEN
      ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:K`; `z:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G y z IN group_carrier (G:K group)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(y:K) IN h`) (ASSUME `(z:K) IN group_carrier G`))]) o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          (let bd = snd(strip_forall(concl th)) in
           is_imp bd && is_eq(rand bd) &&
           head "right_coset" (lhs(rand bd))))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
        is_forall(concl th) &&
        (let _,bd = dest_forall(concl th) in
         is_imp bd && is_conj(rand bd) &&
         mentions "group_inv" (rand bd) &&
         mentions "right_coset" (rand bd)))) THEN
      ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV]]]));;

let GROUP_MODULE_HOMOMORPHISM_COINDUCED_RESTRICT = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' f.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) N act' /\
        group_module_homomorphism r G (M,group_coinduced G h N act')
          (act,group_coinduced_action G) f
        ==> group_module_homomorphism r (subgroup_generated G h) (M,N)
              (act,act') (\x. f x (group_id G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `group_module_homomorphism r G
     (M:B group#(A->B->B),group_coinduced G h (N:C group#(A->C->C)) act')
     (act:K->B->B,group_coinduced_action G) f` THEN
  REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. (f:B->K->C) x (group_id G)) = (\u:K->C. u(group_id G)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_coinduced (G:K group) h (N:C group#(A->C->C)) act'` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->K->C) x IN
    group_carrier(FST(group_coinduced G h (N:C group#(A->C->C)) act'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
     `module_homomorphism r
       (M:B group#(A->B->B),group_coinduced G h (N:C group#(A->C->C)) act')
       (f:B->K->C)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GROUP_MODULE_HOMOMORPHISM_COINDUCED_LIFT = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' f.
        h subgroup_of G /\ group_module r G M act /\
        group_module r (subgroup_generated G h) N act' /\
        group_module_homomorphism r (subgroup_generated G h) (M,N)
          (act,act') f
        ==> group_module_homomorphism r G (M,group_coinduced G h N act')
              (act,group_coinduced_action G)
              (\x. RESTRICTION (group_carrier G) (\g. f(act g x))) /\
            !x. x IN group_carrier(FST M)
                ==> RESTRICTION (group_carrier G) (\g. f(act g x))
                      (group_id G) = f x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `h:K->bool`; `V:B group`; `e:A->B->B`;
    `act:K->B->B`; `W:C group`; `e':A->C->C`; `act':K->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th = `group_module r G (V:B group,e:A->B->B)
                                   (act:K->B->B)`)) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_module_homomorphism r (subgroup_generated G h)
     ((V:B group,e:A->B->B),(W:C group,e':A->C->C)) (act:K->B->B,act') f` THEN
  ASM_SIMP_TAC[group_module_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
               FORALL_IN_IMAGE; FST] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION; GROUP_ID] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; group_coinduced_action;
              RESTRICTION_IN_EXTENSIONAL;
    MESON[IN] `!s (f:K->C). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
   `!s f (g:K->C). g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
                   ==> RESTRICTION s f = g`)) THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let GROUP_MODULE_HOMOMORPHISM_COINDUCED_UNIQUE = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' f f'.
        h subgroup_of G /\ group_module r G M act /\
        group_module r (subgroup_generated G h) N act' /\
        group_module_homomorphism r G (M,group_coinduced G h N act')
          (act,group_coinduced_action G) f /\
        group_module_homomorphism r G (M,group_coinduced G h N act')
          (act,group_coinduced_action G) f' /\
        (!x. x IN group_carrier(FST M)
             ==> f x (group_id G) = f' x (group_id G))
        ==> !x. x IN group_carrier(FST M) ==> f x = f' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  SUBGOAL_THEN
   `(f:B->K->C) x IN
    group_carrier(FST(group_coinduced G h (N:C group#(A->C->C)) act')) /\
    (f':B->K->C) x IN
    group_carrier(FST(group_coinduced G h (N:C group#(A->C->C)) act'))`
  MP_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [MESON[IN] `!s (f:K->C). EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
    IN_EXTENSIONAL]) THEN
  ASM_CASES_TAC `(g:K) IN group_carrier G` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(act:K->B->B) g x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ACTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->K->C) ((act:K->B->B) g x) (group_id G) = f' (act g x) (group_id G)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->K->C)((act:K->B->B) g x) = group_coinduced_action G g (f x) /\
    (f':B->K->C)(act g x) = group_coinduced_action G g (f' x)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_coinduced_action; RESTRICTION; GROUP_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The embedding and the trace. For a G-module M, the map m |-> (x |-> x m)  *)
(* (group_coinduced_embedding) is a homomorphism of G-modules from M to the  *)
(* module co-induced from a subgroup h; into the module of all the functions *)
(* from G to M it is a monomorphism of modules. When h has finite index, the *)
(* trace, which takes f to the sum over the left cosets X of h of            *)
(* g (f(g^-1)) for the chosen element g of X, is a homomorphism of G-modules *)
(* from the co-induced module to M. It commutes with the maps that           *)
(* homomorphisms of G-modules induce on the co-induced modules, and the      *)
(* trace of the embedding of m is [G:h] m.                                   *)
(* ------------------------------------------------------------------------- *)

let group_coinduced_embedding = new_definition
 `group_coinduced_embedding (G:K group) (act:K->B->B) (m:B) =
        RESTRICTION (group_carrier G) (\x. act x m)`;;

let GROUP_COINDUCED_EMBEDDING = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> group_module_homomorphism r G
             (M,group_coinduced G {group_id G} M (\g:K x:B. x))
             (act,group_coinduced_action G)
             (group_coinduced_embedding G act) /\
            module_monomorphism r
             (M,group_coinduced G {group_id G} M (\g:K x:B. x))
             (group_coinduced_embedding G act) /\
            (!m. m IN group_carrier(FST M)
                 ==> group_coinduced_embedding G act m (group_id G) = m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G {group_id G})
                   (M:B group#(A->B->B)) (\g:K x:B. x)`
  ASSUME_TAC THENL [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(M:B group#(A->B->B)))
        ==> group_coinduced_embedding G (act:K->B->B) m IN
            group_carrier(FST(group_coinduced G {group_id G} M
                                              (\g:K x:B. x)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_SING] THEN
    REWRITE_TAC[MESON[IN] `!s f:A->B. EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
                group_coinduced_embedding; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(M:B group#(A->B->B)))
        ==> group_coinduced_embedding G (act:K->B->B) m (group_id G) = m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_coinduced_embedding; RESTRICTION; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (M:B group#(A->B->B),group_coinduced G {group_id G} M (\g:K x:B. x))
     (group_coinduced_embedding G (act:K->B->B))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE] THEN
    REWRITE_TAC[group_coinduced_embedding; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE; group_module_homomorphism] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_embedding; group_coinduced_action;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    ASM_SMT_TAC[]]);;

let GROUP_MODULE_HOMOMORPHISM_GROUP_COINDUCED_EMBEDDING = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act /\ h subgroup_of G
        ==> group_module_homomorphism r G
             (M,group_coinduced G h M act) (act,group_coinduced_action G)
             (group_coinduced_embedding G act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_coinduced_embedding (G:K group) (act:K->B->B) =
                \m. RESTRICTION (group_carrier G) (\x. act x m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; group_coinduced_embedding]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `h:K->bool` o
    MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
    (fun th -> lhand(rator(concl th)) = `G:K group`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_CARTESIAN_PRODUCT; group_coinduced_action] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; GROUP_MUL; GROUP_ID] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let NATURALITY_GROUP_COINDUCED_TRACE = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' u f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        h subgroup_of G /\ FINITE(group_cosets G h) /\
        f IN group_carrier(FST(group_coinduced G h M act))
        ==> group_sum (FST N) {left_coset G g h |g| g IN group_carrier G}
              (\X. act' (@g. g IN X)
                     (RESTRICTION (group_carrier G) (\x. u(f x))
                       (group_inv G (@g. g IN X)))) =
            u(group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                (\X. act (@g. g IN X) (f(group_inv G (@g. g IN X)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_module_homomorphism")) THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier G}
        ==> (@g:K. g IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`]
           LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (f:K->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(f:K->B) IN group_carrier(FST(group_coinduced G h
                                    (M:B group#(A->B->B)) act))` THEN
     REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(N:C group#(A->C->C)))
    {left_coset G g h |g| g IN group_carrier G}
     ((u:B->C) o (\X. (act:K->B->B) (@g. g IN X)
                  (f(group_inv G (@g:K. g IN X)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(@g:K. g IN X) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_HOMOMORPHIC_IMAGE THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_IMP_ABELIAN_GROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `act:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MODULE_IMP_ABELIAN_GROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `act':K->C->C`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(@g:K. g IN X) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV]]]);;

let GROUP_COINDUCED_TRACE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h)
        ==> group_module_homomorphism r G
             (group_coinduced G h M act,M) (group_coinduced_action G,act)
             (\f. group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                   (\X. act (@g. g IN X) (f(group_inv G (@g. g IN X))))) /\
            !m. m IN group_carrier(FST M)
                ==> group_sum (FST M)
                  {left_coset G g h |g| g IN group_carrier G}
                     (\X. act (@g. g IN X)
                            (group_coinduced_embedding G act m
                               (group_inv G (@g. g IN X)))) =
                    group_pow (FST M) m (CARD(group_cosets G h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G} /\
    CARD(group_cosets G h) =
    CARD {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS;
                 CARD_LEFT_COSETS_GROUP_COSETS];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `h:K->bool` o
    MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o GEN_REWRITE_RULE I [EXTENSION])
    STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
       `!f a z. f IN group_carrier(FST(group_coinduced G h
                                       (M:B group#(A->B->B)) act)) /\
                a IN group_carrier G /\ z IN left_coset G a h
                ==> (act:K->B->B) z (f(group_inv G z)) = act a
                  (f(group_inv G a))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:K`
                   (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV] THEN
        SUBGOAL_THEN `group_inv G (y:K) IN h` ASSUME_TAC THENL
         [ASM_SMT_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV] THEN
        TRANS_TAC EQ_TRANS
         `(act:K->B->B) (group_mul G (group_mul G a y) (group_inv G y))
            (f(group_inv G a))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_INV;
                       GROUP_MUL_RID]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                                 with Failure _ -> false)) (concl th) &&
        not(can (find_term (fun t -> try fst(dest_const t) = "left_coset"
                                 with Failure _ -> false)) (concl th)))) THEN
      REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; GROUP_SUM] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!f x. f IN group_carrier(FST(group_coinduced G h
                                     (M:B group#(A->B->B)) act)) /\
              x IN group_carrier G
              ==> (f:K->B) x IN group_carrier(FST M)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                       `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[IN_ELIM_THM]
          (GEN_REWRITE_RULE I [EXTENSION] (CONJUNCT1(CONJUNCT2 th)))]) THEN
        SIMP_TAC[cartesian_product; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!X. X IN {left_coset G g h |g| g IN group_carrier G}
            ==> (@g:K. g IN X) IN group_carrier G /\
                ?a. a IN group_carrier G /\ X = left_coset G a h /\
                    (@g:K. g IN X) IN left_coset G a h`
      ASSUME_TAC THENL
       [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`]
                      LEFT_COSET_REPRESENTATIVE) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier G} /\
                    (!s. s SUBSET {left_coset G g h |g| g IN group_carrier G}
                         ==> FINITE (s:(K->bool)->bool))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`f:K->B`; `f':K->B`] THEN STRIP_TAC THEN
          W(MP_TAC o PART_MATCH (rand o rand) GROUP_SUM_MUL o rand o snd) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
              FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
              X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
              FIRST_X_ASSUM(MP_TAC o SPEC `X:K->bool` o check (fun th ->
                is_forall(concl th) && can (find_term is_select) (concl th) &&
                can (find_term (fun t ->
                  try fst(dest_const t) = "left_coset"
                  with Failure _ -> false)) (concl th) &&
                not(can (find_term (fun t ->
                  try fst(dest_const t) = "group_inv"
                  with Failure _ -> false)) (concl th)))) THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
              REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
              FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I
                          [abelian_group]) THEN
              CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
              ASM_SIMP_TAC[GROUP_INV]];
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN
          DISCH_TAC THEN
            SUBGOAL_THEN `(@g:K. g IN X) IN group_carrier G` ASSUME_TAC THENL
             [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ASM_SIMP_TAC[RESTRICTION; GROUP_INV];
        MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL
           [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
            `SND(M:B group#(A->B->B)) a`;
            `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
            `\X. (act:K->B->B) (@g. g IN X)
             ((f:K->B)(group_inv G (@g. g IN X)))`]
           GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
             [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
              EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[PAIR];
              FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
              REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
              ASM_SIMP_TAC[GROUP_INV]];
            DISCH_THEN SUBST1_TAC] THEN
          MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN
          DISCH_TAC THEN
          SUBGOAL_THEN `(@g:K. g IN X) IN group_carrier G` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[RESTRICTION; GROUP_INV; o_THM];
        MAP_EVERY X_GEN_TAC [`g:K`; `f:K->B`] THEN STRIP_TAC THEN
          REWRITE_TAC[group_coinduced_action] THEN
          SUBGOAL_THEN `group_inv G (g:K) IN group_carrier G` ASSUME_TAC THENL
           [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
          SUBGOAL_THEN
           `group_homomorphism (FST(M:B group#(A->B->B)),FST M)
            ((act:K->B->B) g)`
          ASSUME_TAC THENL
           [UNDISCH_TAC `group_module r (G:K group) (M:B group#(A->B->B))
                                      (act:K->B->B)` THEN
            REWRITE_TAC[group_module; module_homomorphism] THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          TRANS_TAC EQ_TRANS
           `group_sum (FST(M:B group#(A->B->B)))
              {left_coset G g h |g| g IN group_carrier (G:K group)}
              ((act:K->B->B) g o
               (\X. act (group_mul G (group_inv G g) (@x. x IN X))
                        ((f:K->B)(group_inv G (group_mul G (group_inv G g)
                                                  (@x. x IN X))))))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN
            DISCH_TAC THEN
            SUBGOAL_THEN `(@x:K. x IN X) IN group_carrier G` ASSUME_TAC THENL
             [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_MUL; o_THM;
                         GROUP_INV_MUL;
                         GROUP_INV_INV] THEN
            TRANS_TAC EQ_TRANS
             `(act:K->B->B) (group_mul G g
                             (group_mul G (group_inv G g) (@x. x IN X)))
                ((f:K->B)(group_mul G (group_inv G (@x. x IN X)) g))` THEN
            CONJ_TAC THENL
             [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                           GROUP_MUL_LID];
              FIRST_ASSUM MATCH_MP_TAC THEN
              ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
            ALL_TAC] THEN
          TRANS_TAC EQ_TRANS
           `(act:K->B->B) g
             (group_sum (FST(M:B group#(A->B->B)))
               {left_coset G g h |g| g IN group_carrier (G:K group)}
               (\X. act (group_mul G (group_inv G g) (@x. x IN X))
                        ((f:K->B)(group_inv G (group_mul G (group_inv G g)
                                                  (@x. x IN X))))))` THEN
          CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC GROUP_SUM_HOMOMORPHIC_IMAGE THEN
            ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
             [FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
              X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
              SUBGOAL_THEN `group_mul G (group_inv G g) (@x:K. x IN X) IN
                            group_carrier G`
                ASSUME_TAC THENL
                [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
                ASM_SMT_TAC[GROUP_INV]];
            AP_TERM_TAC] THEN
          MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `group_inv G (g:K)`]
            LEFT_COSETS_LEFT_MUL) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
          MP_TAC(ISPECL
           [`FST(M:B group#(A->B->B))`;
            `left_coset (G:K group) (group_inv G g)`;
            `\X. (act:K->B->B) (@g. g IN X)
             ((f:K->B)(group_inv G (@g. g IN X)))`;
            `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
           GROUP_SUM_IMAGE) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          REMOVE_THEN "inj" (K ALL_TAC) THEN
          MATCH_MP_TAC GROUP_SUM_EQ THEN
          REWRITE_TAC[FORALL_IN_GSPEC; o_THM] THEN
          X_GEN_TAC `a:K` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV;
                       SUBGROUP_OF_IMP_SUBSET] THEN
          SUBGOAL_THEN `group_mul G (group_inv G g) (a:K) IN group_carrier G`
          ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
          MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`]
                        LEFT_COSET_REPRESENTATIVE) THEN
          MP_TAC(ISPECL [`G:K group`; `h:K->bool`;
                         `group_mul G (group_inv G g) (a:K)`]
                        LEFT_COSET_REPRESENTATIVE) THEN
          ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          TRANS_TAC EQ_TRANS
           `(act:K->B->B) (group_mul G (group_inv G g) a)
              ((f:K->B)(group_inv G (group_mul G (group_inv G g) a)))` THEN
          CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
           [UNDISCH_TAC
             `(@x:K. x IN left_coset G a h) IN left_coset G a h` THEN
              REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
              DISCH_THEN(X_CHOOSE_THEN `a':K`
                         (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
              MAP_EVERY EXISTS_TAC
                [`group_mul G (group_inv G g) (a:K)`; `y:K`] THEN
              SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
               [ASM SET_TAC[]; ALL_TAC] THEN
              ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
            MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]]];
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B)))
        {left_coset G g h |g| g IN group_carrier G} (\X:K->bool. m)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`]
                    LEFT_COSET_REPRESENTATIVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[group_coinduced_embedding; RESTRICTION; GROUP_INV;
                   GROUP_MUL_RINV; GSYM GROUP_MUL_ASSOC] THEN
      TRANS_TAC EQ_TRANS
         `(act:K->B->B) (group_mul G (@g'. g' IN left_coset G a h)
                          (group_inv G (@g'. g' IN left_coset G a h))) m` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[GROUP_INV];
          ASM_SIMP_TAC[GROUP_MUL_RINV]];
      MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The module of the dimension shift. For a G-module M let Coind M be the    *)
(* module co-induced from the trivial subgroup, the module of all the        *)
(* functions from G to M. The dimension shift M_1 = Coind M / M              *)
(* (group_dimension_shift, with the action group_dimension_shift_action and  *)
(* the projection group_dimension_shift_projection from Coind M) is the      *)
(* quotient by the image of the embedding, and 0 -> M -> Coind M -> M_1 -> 0 *)
(* is a short exact sequence of homomorphisms of G-modules: the sequence     *)
(* whose connecting homomorphisms shift the degree of the cohomology of G    *)
(* (Algebra/group_cohomology.ml). As a sequence of modules it splits, so     *)
(* that for every module C the modules of homomorphisms into C form a short  *)
(* exact sequence Hom(M_1,C) -> Hom(Coind M,C) -> Hom(M,C). The dimension    *)
(* shift of a module with carrier type B has the carrier type (K->B)->bool;  *)
(* when K->B embeds in B it has an isomorphic copy with carrier type B       *)
(* again, so that an induction on the degree can stay in one type.           *)
(* ------------------------------------------------------------------------- *)

let group_dimension_shift = new_definition
 `group_dimension_shift (G:K group) (M:B group#(A->B->B)) (act:K->B->B) =
        quotient_module (group_coinduced G {group_id G} M (\g:K x:B. x))
         (group_image (FST M,FST(group_coinduced G {group_id G} M
                                                 (\g:K x:B. x)))
                      (group_coinduced_embedding G act))`;;

let group_dimension_shift_action = new_definition
 `group_dimension_shift_action (G:K group) (M:B group#(A->B->B))
                               (act:K->B->B) =
        group_module_quotient_action
         (group_coinduced G {group_id G} M (\g:K x:B. x))
         (group_image (FST M,FST(group_coinduced G {group_id G} M
                                                 (\g:K x:B. x)))
                      (group_coinduced_embedding G act))
         (group_coinduced_action G)`;;

let group_dimension_shift_projection = new_definition
 `group_dimension_shift_projection (G:K group) (M:B group#(A->B->B))
                                   (act:K->B->B) =
        right_coset (FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
         (group_image (FST M,FST(group_coinduced G {group_id G} M
                                                 (\g:K x:B. x)))
                      (group_coinduced_embedding G act))`;;

let GROUP_DIMENSION_SHIFT_SHORT_EXACT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> group_module r G
             (group_coinduced G {group_id G} M (\g:K x:B. x))
             (group_coinduced_action G) /\
            group_module r G (group_dimension_shift G M act)
                             (group_dimension_shift_action G M act) /\
            group_module_homomorphism r G
             (M,group_coinduced G {group_id G} M (\g:K x:B. x))
             (act,group_coinduced_action G)
             (group_coinduced_embedding G act) /\
            group_module_homomorphism r G
             (group_coinduced G {group_id G} M (\g:K x:B. x),
              group_dimension_shift G M act)
             (group_coinduced_action G,group_dimension_shift_action G M act)
             (group_dimension_shift_projection G M act) /\
            short_exact_module_sequence r
             (M,group_coinduced G {group_id G} M (\g:K x:B. x),
              group_dimension_shift G M act)
             (group_coinduced_embedding G act,
              group_dimension_shift_projection G M act)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED_EMBEDDING) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `group_module r G
     (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
     (group_coinduced_action G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN
    MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `act:K->B->B`; `group_coinduced_action G:K->(K->B)->(K->B)`;
    `group_coinduced_embedding G (act:K->B->B)`]
   GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[GSYM group_dimension_shift;
                  GSYM group_dimension_shift_action;
                  GSYM group_dimension_shift_projection] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_DIMENSION_SHIFT_ISOMORPHIC_COPY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (i:(K->B)->B).
        group_module r G M act /\ (!f g. i f = i g ==> f = g)
        ==> ?(N:B group#(A->B->B)) act' j.
                group_module r G N act' /\
                group_module_homomorphism r G
                 (group_dimension_shift G M act,N)
                 (group_dimension_shift_action G M act,act') j /\
                module_isomorphism r (group_dimension_shift G M act,N) j`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN MP_TAC(el 4 (CONJUNCTS th))) THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_EPIMORPHISM;
              group_image] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `group_dimension_shift G (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_dimension_shift_action G (M:B group#(A->B->B)) (act:K->B->B)`;
    `\z. (i:(K->B)->B)
          (@f. f IN group_carrier(FST(group_coinduced G {group_id G}
                                       (M:B group#(A->B->B)) (\g:K x:B. x))) /\
               group_dimension_shift_projection G M (act:K->B->B) f = z)`]
   GROUP_MODULE_ISOMORPHIC_COPY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`z1:(K->B)->bool`; `z2:(K->B)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> FIRST_ASSUM(fun inj -> MP_TAC(MATCH_MP inj th))))) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `z2:(K->B)->bool` th) THEN
    MP_TAC(SPEC `z1:(K->B)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HOM_MODULE_DIMENSION_SHIFT_SHORT_EXACT = prove
 (`!r G (V:Y group#(A->Y->Y)) (actV:K->Y->Y) (Cm:B group#(A->B->B)).
        group_module r G V actV /\ module r Cm
        ==> short_exact_module_sequence r
             (hom_module r (group_dimension_shift G V actV,Cm),
              hom_module r (group_coinduced G {group_id G} V (\g:K x:Y. x),
                            Cm),
              hom_module r (V,Cm))
             ((\f. RESTRICTION
                    (group_carrier(FST(group_coinduced G {group_id G} V
                                                       (\g:K x:Y. x))))
                    (f o group_dimension_shift_projection G V actV)),
              (\f. RESTRICTION (group_carrier(FST V))
                    (f o group_coinduced_embedding G actV)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED_EMBEDDING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  MATCH_MP_TAC HOM_MODULE_SHORT_EXACT_SPLIT THEN
  EXISTS_TAC `\f:K->Y. f(group_id G)` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GROUP_MODULE_IMP_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:Y group#(A->Y->Y)`;
                 `\g:K x:Y. x`; `{group_id G:K}`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_SIMP_TAC[TRIVIAL_SUBGROUP_OF; GROUP_MODULE_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Sums of the values of a co-induced function. The sum of f over a right    *)
(* coset h x is the norm for h of f x. The function equal to g m for g in h  *)
(* and to 0 outside h is co-induced, and its sum over G is the norm for h of *)
(* m. For a finite group G, the norm for G of f, evaluated at the identity,  *)
(* is the sum of f over G, and that sum is the norm for h of an element of   *)
(* M.                                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_RIGHT_COSET_SUM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f x.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
        f IN group_carrier(FST(group_coinduced G h M act)) /\
        x IN group_carrier G
        ==> group_sum (FST M) (right_coset G h x) f =
            group_module_norm (subgroup_generated G h) M act (f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `f:K->B`]
    IN_GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
   (fun th -> concl th = `(h:K->bool) subgroup_of G`)) THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; group_module_norm] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `\y:K. group_mul G y x`;
                 `f:K->B`; `h:K->bool`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP);
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      ASM_SMT_TAC[GROUP_MUL_RCANCEL; SUBSET]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_COINDUCED_EXTENSION_BY_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h m.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
        m IN group_carrier(FST M)
        ==> RESTRICTION (group_carrier G)
             (\g. if g IN h then act g m else group_id(FST M)) IN
            group_carrier(FST(group_coinduced G h M act)) /\
            group_sum (FST M) (group_carrier G)
             (RESTRICTION (group_carrier G)
               (\g. if g IN h then act g m else group_id(FST M))) =
            group_module_norm (subgroup_generated G h) M act m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
   (fun th -> can (find_term (fun t -> try fst(dest_const t) = "group_module"
                                     with _ -> false)) (concl th))) THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G h) = (h:K->bool)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
   (fun th -> concl th = `(h:K->bool) subgroup_of G`)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    ASM_CASES_TAC `(x:K) IN h` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `group_mul G y x IN (h:K->bool)` (fun th ->
        REWRITE_TAC[th]) THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul (G:K group)`)) (concl th) &&
        can (find_term ((=) `act:K->B->B`)) (concl th) &&
        not (can (find_term ((=) `group_mul (FST(M:B group#(A->B->B)))`))
                 (concl th)))) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(group_mul G y x IN (h:K->bool))` (fun th ->
        REWRITE_TAC[th]) THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((x:K) IN h)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `x = group_mul G (group_inv G y) (group_mul G y (x:K))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_LID];
          ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_norm] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `group_carrier(G:K group)`;
                 `h:K->bool`;
                 `RESTRICTION (group_carrier G)
                   (\g:K. if g IN h then (act:K->B->B) g m
                          else group_id(FST(M:B group#(A->B->B))))`]
    GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[RESTRICTION]]);;

let GROUP_COINDUCED_NORM_AT_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        f IN group_carrier(FST(group_coinduced G h M act))
        ==> group_module_norm G (group_coinduced G h M act)
              (group_coinduced_action G) f (group_id G) =
            group_sum (FST M) (group_carrier G) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o check
   (fun th -> concl th =
     `group_module (r:A ring) (subgroup_generated G (h:K->bool))
                   (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
     `group_module (r:A ring) (G:K group)
       (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
       (group_coinduced_action G)`)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `group_id G:K`]
    GROUP_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_TAC THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL [`FST(group_coinduced G h (M:B group#(A->B->B))
                                      (act:K->B->B))`;
                 `FST(M:B group#(A->B->B))`; `\u:K->B. u(group_id G)`;
                 `group_carrier(G:K group)`;
                 `\g. group_coinduced_action G g (f:K->B)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  REWRITE_TAC[group_coinduced_action; RESTRICTION] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let GROUP_COINDUCED_SUM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        f IN group_carrier(FST(group_coinduced G h M act))
        ==> ?m. m IN group_carrier(FST M) /\
                group_sum (FST M) (group_carrier G) f =
                group_module_norm (subgroup_generated G h) M act m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `f:K->B`]
    IN_GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o check
   (fun th -> can (find_term (fun t -> try fst(dest_const t) = "group_module"
                                     with _ -> false)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
   (fun th -> concl th = `(h:K->bool) subgroup_of G`)) THEN
  ABBREV_TAC
   `rep = \X. @x:K. x IN group_carrier G /\ right_coset G h x = X` THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> rep(right_coset G h x) IN group_carrier G /\
              right_coset G h (rep(right_coset G h x)) = right_coset G h x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_sum (FST(M:B group#(A->B->B)))
     (IMAGE (right_coset (G:K group) (h:K->bool)) (group_carrier G))
     (\X. (f:K->B)((rep:(K->bool)->K) X))` THEN
  REWRITE_TAC[GROUP_SUM] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `right_coset G (h:K->bool)`;
                 `f:K->B`; `group_carrier(G:K group)`]
    GROUP_SUM_IMAGE_GEN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`] GROUP_MODULE_NORM) THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `group_module_norm (subgroup_generated G h)
                    (M:B group#(A->B->B)) (act:K->B->B)`;
                 `IMAGE (right_coset (G:K group) (h:K->bool))
                   (group_carrier G)`;
                 `\X. (f:K->B)((rep:(K->bool)->K) X)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FORALL_IN_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{g | g IN group_carrier G /\ right_coset G h g = right_coset G h x} =
    right_coset (G:K group) (h:K->bool) x`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `g:K` THEN
    ASM_CASES_TAC `(g:K) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ; IN_RIGHT_COSET; group_div];
      DISCH_TAC THEN UNDISCH_TAC `~((g:K) IN group_carrier G)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`] RIGHT_COSET) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (fun th ->
    can (find_term (fun t -> try fst(dest_var t) = "rep" with _ -> false))
        (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [SYM th]) THEN
  MATCH_MP_TAC GROUP_COINDUCED_RIGHT_COSET_SUM THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms of co-induced modules. For an epimorphism prj from G1 onto G *)
(* and a subgroup D of G, f |-> f o prj is an isomorphism of modules from    *)
(* the module co-induced from D onto the module co-induced from the preimage *)
(* of D in G1, and it is equivariant for G1 acting through prj. For a        *)
(* G-module V and a module Y for a subgroup h,                               *)
(* f |-> (x |-> (v |-> f(x^-1 v)(x))) is an isomorphism of G-modules from    *)
(* the module of homomorphisms from V to the module co-induced from Y onto   *)
(* the module co-induced from Hom(V,Y), on which h acts by                   *)
(* hom_module_action.                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_INFLATION_ISOMORPHISM = prove
 (`!(r:A ring) (G1:H group) (G:K group) (prj:H->K) D (M:B group#(A->B->B))
    (act:K->B->B).
     group_epimorphism(G1,G) prj /\ D subgroup_of G /\
     group_module r (subgroup_generated G D) M act
     ==> {x | x IN group_carrier G1 /\ prj x IN D} subgroup_of G1 /\
         group_module r
           (subgroup_generated G1 {x | x IN group_carrier G1 /\ prj x IN D})
           M (\x. act(prj x)) /\
         module_isomorphism r
           (group_coinduced G D M act,
            group_coinduced G1 {x | x IN group_carrier G1 /\ prj x IN D}
              M (\x. act(prj x)))
           (\f. RESTRICTION (group_carrier G1) (\x. f(prj x))) /\
         group_module_homomorphism r G1
           (group_coinduced G D M act,
            group_coinduced G1 {x | x IN group_carrier G1 /\ prj x IN D}
              M (\x. act(prj x)))
           ((\x. group_coinduced_action G (prj x)),group_coinduced_action G1)
           (\f. RESTRICTION (group_carrier G1) (\x. f(prj x)))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G1:H group`; `G:K group`; `pr:H->K`;
                       `D:K->bool`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G1:H group`; `G:K group`; `pr:H->K`; `D:K->bool`]
    SUBGROUP_OF_EPIMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  ABBREV_TAC `h1 = {x | x IN group_carrier G1 /\ (pr:H->K) x IN D}` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (pr:H->K) x IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G1:H group,G:K group) pr` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN h1 ==> x IN group_carrier(G1:H group) /\
                               (pr:H->K) x IN D`
  ASSUME_TAC THENL [EXPAND_TAC "h1" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G1 h1) (M:B group#(A->B->B))
      (\x. (act:K->B->B) ((pr:H->K) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN
    EXISTS_TAC `subgroup_generated G (D:K->bool)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL;
                 GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `D:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G1:H group`; `M:B group#(A->B->B)`;
                 `\x. (act:K->B->B) ((pr:H->K) x)`; `h1:H->bool`]
    GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
                    ==> (act:K->B->B) (group_id G) x = x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check (fun th ->
        concl th = `group_module r (subgroup_generated G (D:K->bool))
                      (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
    SIMP_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (D:K->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `(D:K->bool) subgroup_of G` THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Fn x1 x2. Fn IN group_carrier(FST(group_coinduced G1 h1
                 (M:B group#(A->B->B)) (\x. (act:K->B->B) ((pr:H->K) x)))) /\
              x1 IN group_carrier G1 /\ x2 IN group_carrier G1 /\
              pr x1 = pr x2
              ==> Fn x1 = Fn x2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G1 (group_mul G1 x2 (group_inv G1 x1)) x1 =
                  (x2:H)` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G1 x2 (group_inv G1 x1) IN (h1:H->bool) /\
                  (pr:H->K) (group_mul G1 x2 (group_inv G1 x1)) = group_id G`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; MATCH_MP GROUP_HOMOMORPHISM_MUL
          (ASSUME `group_homomorphism(G1:H group,G:K group) pr`);
          MATCH_MP GROUP_HOMOMORPHISM_INV
          (ASSUME `group_homomorphism(G1:H group,G:K group) pr`)] THEN
        ASM_SIMP_TAC[GROUP_MUL_RINV];
        DISCH_TAC THEN EXPAND_TAC "h1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> W(fun (asl,w) ->
      let k = `group_mul G1 x2 (group_inv G1 x1):H` in
      MP_TAC(SPECL [k; `x1:H`] th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(group_coinduced G D (M:B group#(A->B->B))
               (act:K->B->B)))
        ==> RESTRICTION (group_carrier G1) (\x. f((pr:H->K) x)) IN
            group_carrier(FST(group_coinduced G1 h1 M (\x. act(pr x))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN
    STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    MAP_EVERY X_GEN_TAC [`y:H`; `x:H`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; MATCH_MP GROUP_HOMOMORPHISM_MUL
      (ASSUME `group_homomorphism(G1:H group,G:K group) pr`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (@x1. x1 IN group_carrier G1 /\ (pr:H->K) x1 = x) IN
            group_carrier G1 /\
            pr (@x1. x1 IN group_carrier G1 /\ pr x1 = x) = x`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `IMAGE (pr:H->K) (group_carrier G1) = group_carrier G` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
      (FST(group_coinduced G D (M:B group#(A->B->B)) (act:K->B->B)),
       FST(group_coinduced G1 h1 M (\x. act((pr:H->K) x))))
      (\f. RESTRICTION (group_carrier G1) (\x. f(pr x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `Fn:H->B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `EXTENSIONAL (group_carrier G1) (Fn:H->B) /\
        (!i. i IN group_carrier G1
             ==> Fn i IN group_carrier(FST(M:B group#(A->B->B)))) /\
        (!y x. y IN h1 /\ x IN group_carrier G1
               ==> Fn(group_mul G1 y x) = (act:K->B->B) ((pr:H->K) y) (Fn x))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(Fn:H->B) IN group_carrier(FST(group_coinduced G1 h1
           (M:B group#(A->B->B)) (\x. (act:K->B->B) ((pr:H->K) x))))` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier G)
          (\x. (Fn:H->B) (@x1. x1 IN group_carrier G1 /\ (pr:H->K) x1 = x))`
              THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:H` THEN
        COND_CASES_TAC THENL
         [ASM_SIMP_TAC[] THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            length(fst(strip_forall(concl th))) = 3)) THEN
          ASM_SIMP_TAC[];
          UNDISCH_TAC `EXTENSIONAL (group_carrier G1) (Fn:H->B)` THEN
          REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; IN] THEN ASM_SMT_TAC[IN]];
        ALL_TAC] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; REWRITE_TAC[RESTRICTION]] THEN
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?y1. y1 IN h1 /\ (pr:H->K) y1 = y` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `IMAGE (pr:H->K) h1 = D` THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(y1:H) IN group_carrier G1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      USE_THEN "sel" (STRIP_ASSUME_TAC o C MP
        (ASSUME `(x:K) IN group_carrier G`) o SPEC `x:K`) THEN
      SUBGOAL_THEN `group_mul G (y:K) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "sel" (STRIP_ASSUME_TAC o C MP
        (ASSUME `group_mul G (y:K) x IN group_carrier G`) o
        SPEC `group_mul G (y:K) x`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(Fn:H->B) (@x2. x2 IN group_carrier G1 /\
                       (pr:H->K) x2 = group_mul G y x) =
        Fn (group_mul G1 y1 (@x1. x1 IN group_carrier G1 /\ pr x1 = x))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
        ASM_SIMP_TAC[GROUP_MUL; MATCH_MP GROUP_HOMOMORPHISM_MUL
          (ASSUME `group_homomorphism(G1:H group,G:K group) pr`)];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`y1:H`; `@x1. x1 IN group_carrier G1 /\ (pr:H->K) x1 = x`] o
        check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
          can (find_term ((=) `Fn:H->B`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:K->B`; `g:K->B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
      X_GEN_TAC `x:H` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `f:K->B` THEN ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product]
          THEN
      STRIP_TAC THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:K group)`
          THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sel" (STRIP_ASSUME_TAC o C MP
        (ASSUME `(x:K) IN group_carrier G`) o SPEC `x:K`) THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM
        `@x1. x1 IN group_carrier G1 /\ (pr:H->K) x1 = x` o check (fun th ->
          is_eq(concl th) && is_abs(rhs(concl th)) = false &&
          can (find_term (fun t -> try fst(dest_const t) = "RESTRICTION"
                                   with Failure _ -> false)) (lhs(concl th))))
                                       THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r
      (group_coinduced G D (M:B group#(A->B->B)) (act:K->B->B),
       group_coinduced G1 h1 M (\x. act((pr:H->K) x)))
      (\f. RESTRICTION (group_carrier G1) (\x. f(pr x)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM] THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:H` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:H`; `f:K->B`] THEN STRIP_TAC THEN
  REWRITE_TAC[group_coinduced_action; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:H` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MUL; MATCH_MP GROUP_HOMOMORPHISM_MUL
    (ASSUME `group_homomorphism(G1:H group,G:K group) pr`)]);;

let HOM_MODULE_COINDUCED_ISOMORPHISM = prove
 (`!r G h (V:C group#(A->C->C)) (actV:K->C->C)
   (Y:B group#(A->B->B)) (actY:K->B->B).
        h subgroup_of G /\ group_module r G V actV /\
        group_module r (subgroup_generated G h) Y actY
        ==> group_module_homomorphism r G
             (hom_module r (V,group_coinduced G h Y actY),
              group_coinduced G h (hom_module r (V,Y))
                (hom_module_action (subgroup_generated G h) V actV actY))
             (hom_module_action G V actV (group_coinduced_action G),
              group_coinduced_action G)
             (\f. RESTRICTION (group_carrier G)
                   (\x. RESTRICTION (group_carrier(FST V))
                          (\v. f (actV (group_inv G x) v) x))) /\
            module_isomorphism r
             (hom_module r (V,group_coinduced G h Y actY),
              group_coinduced G h (hom_module r (V,Y))
                (hom_module_action (subgroup_generated G h) V actV actY))
             (\f. RESTRICTION (group_carrier G)
                   (\x. RESTRICTION (group_carrier(FST V))
                          (\v. f (actV (group_inv G x) v) x)))`,
  let ext = prove
   (`!s (f:A->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`,
    REWRITE_TAC[IN])
  and frominv = prove
   (`!r (M:C group#(A->C->C)) (N:D group#(A->D->D)) f g.
          module r M /\ module_homomorphism r (M,N) f /\
          (!y. y IN group_carrier(FST N)
               ==> g y IN group_carrier(FST M) /\ f(g y) = y) /\
          (!x. x IN group_carrier(FST M) ==> g(f x) = x)
          ==> module_isomorphism r (M,N) f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_FROM_INVERSE) THEN
    SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (Y:B group#(A->B->B)) /\
    (!z. z IN h ==> (z:K) IN group_carrier G) /\
    (!g. g IN group_carrier G
         ==> module_homomorphism r (V:C group#(A->C->C),V)
                                   ((actV:K->C->C) g))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module; subgroup_of; SUBSET]; ALL_TAC] THEN
  MAP_EVERY (MP_TAC o ISPECL
   [`r:A ring`; `G:K group`; `V:C group#(A->C->C)`; `actV:K->C->C`])
   [GROUP_MODULE_ACTION_INV; GROUP_MODULE_ACTION] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G h)
      (hom_module r ((V:C group#(A->C->C)),(Y:B group#(A->B->B))))
      (hom_module_action (subgroup_generated G h) V (actV:K->C->C)
                         (actY:K->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `Y:B group#(A->B->B)`;
                 `actY:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `hom_module r ((V:C group#(A->C->C)),(Y:B group#(A->B->B)))`;
    `hom_module_action (subgroup_generated G h) (V:C group#(A->C->C))
                       (actV:K->C->C) (actY:K->B->B)`; `h:K->bool`]
   GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4; 5]) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 4; 5]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> module_homomorphism r
             (group_coinduced G h (Y:B group#(A->B->B)) (actY:K->B->B),Y)
             (\u. u x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM_COINDUCED_EVAL;
                 RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:C->K->B` THEN
      ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM; IN_GROUP_COINDUCED;
                   RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
        SUBGOAL_THEN
         `(\v. (f:C->K->B) ((actV:K->C->C) (group_inv G x) v) x) =
          (\u:K->B. u x) o f o actV (group_inv G x)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `group_coinduced G h (Y:B group#(A->B->B)) (actY:K->B->B)` THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `V:C group#(A->C->C)` THEN ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`z:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(z:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; hom_module_action;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `v:C` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_INV_MUL] THEN
      SUBGOAL_THEN
       `(f:C->K->B) (actV (group_inv G x) (actV (group_inv G z) v)) IN
        group_carrier(FST(group_coinduced G h (Y:B group#(A->B->B))
                                          (actY:K->B->B)))`
      MP_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[IN_GROUP_COINDUCED]];
      MAP_EVERY X_GEN_TAC [`f1:C->K->B`; `f2:C->K->B`];
      MAP_EVERY X_GEN_TAC [`a:A`; `f:C->K->B`]] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[HOM_MODULE] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    X_GEN_TAC `v:C` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_INV];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `f:C->K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; group_coinduced_action;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `v:C` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_MUL; GROUP_INV_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC frominv THEN
  EXISTS_TAC
   `\y:K->C->B. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
                 (\v. RESTRICTION (group_carrier G)
                       (\x. y x ((actV:K->C->C) x v)))` THEN
  ASM_SIMP_TAC[MODULE_HOM_MODULE] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:K->C->B` THEN
    ASM_SIMP_TAC[IN_GROUP_COINDUCED; HOM_MODULE; IN_ELIM_THM;
                 RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_GROUP_COINDUCED;
                   RESTRICTION_IN_EXTENSIONAL] THEN
      MAP_EVERY X_GEN_TAC [`z:K`; `x:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; hom_module_action;
                   CONJUNCT2 SUBGROUP_GENERATED; RESTRICTION; GROUP_INV];
      MAP_EVERY X_GEN_TAC [`v1:C`; `v2:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`a:A`; `v:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MODULE_SMUL_GEN] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE; ext] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_UNIQUE; ext] THEN
      X_GEN_TAC `v:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV]];
    X_GEN_TAC `f:C->K->B` THEN ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE; ext] THEN
    X_GEN_TAC `v:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:C->K->B) v IN
      group_carrier(FST(group_coinduced G h (Y:B group#(A->B->B))
                                        (actY:K->B->B)))`
    MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_GROUP_COINDUCED] THEN STRIP_TAC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of a module by its support. Let G act on a set X and on *)
(* a module M, and let e x, for x in X, be module homomorphisms from M to M  *)
(* with g (e x m) = e (g x) (g m). Then the image of e x0 is a module for    *)
(* the stabilizer of x0, and m |-> (g |-> e x0 (g m)) is a homomorphism of   *)
(* G-modules from M to the module co-induced from it. If moreover the e x    *)
(* separate the elements of M and every family of elements u x of the images *)
(* of the e x is x |-> e x m for some m, then for a set R of representatives *)
(* of the orbits m |-> (x0 |-> (g |-> e x0 (g m))) is an isomorphism of      *)
(* G-modules from M to the product over R of these co-induced modules.       *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_DECOMPOSITION_FACTOR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) X (b:K->Z->Z) e x0.
        group_module r G M act /\ group_action G X b /\
        (!x. x IN X ==> module_homomorphism r (M,M) (e x)) /\
        (!g x m. g IN group_carrier G /\ x IN X /\ m IN group_carrier(FST M)
                 ==> act g (e x m) = e (b g x) (act g m)) /\
        x0 IN X
        ==> group_stabilizer G b x0 subgroup_of G /\
            group_module r (subgroup_generated G (group_stabilizer G b x0))
             (module_on M (IMAGE (e x0) (group_carrier(FST M)))) act`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `X:Z->bool` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G
                    (group_stabilizer G (b:K->Z->Z) x0)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `IMAGE ((e:Z->B->B) x0)
                    (group_carrier(FST(M:B group#(A->B->B))))`]
    GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  REWRITE_TAC[module_on] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `(e:Z->B->B) x0`]
      SUBMODULE_GROUP_IMAGE) THEN
    REWRITE_TAC[PAIR; group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[group_stabilizer; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:K` THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `m:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
      concl th = `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_MODULE_DECOMPOSITION_COMPONENT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) X (b:K->Z->Z) e x0.
        group_module r G M act /\ group_action G X b /\
        (!x. x IN X ==> module_homomorphism r (M,M) (e x)) /\
        (!g x m. g IN group_carrier G /\ x IN X /\ m IN group_carrier(FST M)
                 ==> act g (e x m) = e (b g x) (act g m)) /\
        x0 IN X
        ==> group_module_homomorphism r G
             (M,group_coinduced G (group_stabilizer G b x0)
                 (module_on M (IMAGE (e x0) (group_carrier(FST M)))) act)
             (act,group_coinduced_action G)
             (\m. RESTRICTION (group_carrier G) (\y. e x0 (act y m)))`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `X:Z->bool`; `b:K->Z->Z`; `e:Z->B->B`;
                 `x0:Z`] GROUP_MODULE_DECOMPOSITION_FACTOR) THEN
  ASM_REWRITE_TAC[module_on] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `(subgroup_generated (FST M) (IMAGE ((e:Z->B->B) x0)
       (group_carrier(FST(M:B group#(A->B->B))))),SND M)`;
    `act:K->B->B`; `group_stabilizer G (b:K->Z->Z) x0`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
   (fun th -> concl th =
     `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(M:B group#(A->B->B)))
     (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M)))) =
    IMAGE (e x0) (group_carrier(FST M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `(e:Z->B->B) x0`] SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism;
              GROUP_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:K`; `y:K`] THEN
    REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`m:B`; `m':B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
                  GROUP_HOMOMORPHISM_MUL];
    MAP_EVERY X_GEN_TAC [`a:A`; `m:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SMT_TAC[module_homomorphism];
    MAP_EVERY X_GEN_TAC [`g:K`; `m:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]]);;

let GROUP_MODULE_DECOMPOSITION_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) X (b:K->Z->Z) e R.
        group_module r G M act /\ group_action G X b /\
        (!x. x IN X ==> module_homomorphism r (M,M) (e x)) /\
        (!g x m. g IN group_carrier G /\ x IN X /\ m IN group_carrier(FST M)
                 ==> act g (e x m) = e (b g x) (act g m)) /\
        (!m m'. m IN group_carrier(FST M) /\ m' IN group_carrier(FST M) /\
                (!x. x IN X ==> e x m = e x m') ==> m = m') /\
        (!u. (!x. x IN X ==> u x IN IMAGE (e x) (group_carrier(FST M)))
             ==> ?m. m IN group_carrier(FST M) /\
                     !x. x IN X ==> e x m = u x) /\
        R SUBSET X /\
        (!x. x IN X ==> ?!x0. x0 IN R /\ group_orbit G X b x x0)
        ==> group_module_homomorphism r G
             (M,product_module R
               (\x0. group_coinduced G (group_stabilizer G b x0)
                      (module_on M (IMAGE (e x0) (group_carrier(FST M))))
                      act))
             (act,\g z. RESTRICTION R (\x0. group_coinduced_action G g (z x0)))
             (\m. RESTRICTION R (\x0. RESTRICTION (group_carrier G)
                                        (\y. e x0 (act y m)))) /\
            module_isomorphism r
             (M,product_module R
               (\x0. group_coinduced G (group_stabilizer G b x0)
                      (module_on M (IMAGE (e x0) (group_carrier(FST M))))
                      act))
             (\m. RESTRICTION R (\x0. RESTRICTION (group_carrier G)
                                        (\y. e x0 (act y m))))`,
  REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gm") (CONJUNCTS_THEN2 (LABEL_TAC "ga")
   (CONJUNCTS_THEN2 (LABEL_TAC "eh") (CONJUNCTS_THEN2 (LABEL_TAC "comp")
   (CONJUNCTS_THEN2 (LABEL_TAC "sep") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "RX") (LABEL_TAC "rep")))))))) THEN
  USE_THEN "gm" (STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!x0. x0 IN R
         ==> group_module_homomorphism (r:A ring) (G:K group)
              ((M:B group#(A->B->B)),
               group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
                  (subgroup_generated (FST M)
                     (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
                  (act:K->B->B))
              (act,group_coinduced_action G)
              (\m. RESTRICTION (group_carrier G) (\y. e x0 (act y m)))`
  (LABEL_TAC "phi") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[module_on]
      GROUP_MODULE_DECOMPOSITION_COMPONENT) THEN
    EXISTS_TAC `X:Z->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep y. !x. x IN X
                ==> rep x IN R /\ y x IN group_carrier G /\
                    (b:K->Z->Z) (y x) x = rep x /\
                    !x0. x0 IN R /\ group_orbit G X b x x0 ==> x0 = rep x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN X_GEN_TAC `x:Z` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o C MATCH_MP (ASSUME `(x:Z) IN X`)) THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:Z` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `group_orbit G X (b:K->Z->Z) x x0` THEN
    REWRITE_TAC[group_orbit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:K` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`x0:Z`; `g:K`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_orbit]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x m. x IN X /\ m IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (e:Z->B->B) x m IN group_carrier(FST M)`
  (LABEL_TAC "ein") THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring) (G:K group)
     ((M:B group#(A->B->B)),product_module R
       (\x0. group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
              (subgroup_generated (FST M)
                 (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
              (act:K->B->B)))
     (act,\g z. RESTRICTION R (\x0. group_coinduced_action G g (z x0)))
     (\m. RESTRICTION R (\x0. RESTRICTION (group_carrier G)
                                (\y. e x0 (act y m))))`
  (LABEL_TAC "hom") THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`;
        `\x0. group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
               (subgroup_generated (FST M)
                  (IMAGE ((e:Z->B->B) x0)
                     (group_carrier(FST(M:B group#(A->B->B))))),SND M)
               (act:K->B->B)`;
        `\x0 m. RESTRICTION (group_carrier G)
                 (\y. (e:Z->B->B) x0 ((act:K->B->B) y m))`;
        `R:Z->bool`] MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
      USE_THEN "phi" (MP_TAC o C MATCH_MP (ASSUME `(x0:Z) IN R`)) THEN
      SIMP_TAC[group_module_homomorphism];
      MAP_EVERY X_GEN_TAC [`g:K`; `m:B`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "phi" (MP_TAC o C MATCH_MP (ASSUME `(x0:Z) IN R`)) THEN
      REWRITE_TAC[group_module_homomorphism] THEN
      DISCH_THEN(MP_TAC o SPECL [`g:K`; `m:B`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "gm" (fun th -> REWRITE_TAC
   [MATCH_MP MODULE_ISOMORPHISM (CONJUNCT1(MATCH_MP GROUP_MODULE_ACTION th));
    GROUP_ISOMORPHISM]) THEN
  USE_THEN "hom" (fun th -> REWRITE_TAC
   [REWRITE_RULE[group_module_homomorphism] th;
    REWRITE_RULE[group_module_homomorphism; module_homomorphism] th]) THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:B`; `m':B`] THEN STRIP_TAC THEN
    USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(x:Z) IN X`) o check
     (fun th -> is_forall(concl th) &&
                can (find_term (fun t -> try fst(dest_var t) = "rep"
                                         with _ -> false)) (concl th))) THEN
    SUBGOAL_THEN
     `(act:K->B->B) ((y:Z->K) x) ((e:Z->B->B) x m) = act (y x) (e x m')`
    MP_TAC THENL
     [USE_THEN "comp" (MP_TAC o SPECL [`(y:Z->K) x`; `x:Z`; `m:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPECL [`(y:Z->K) x`; `x:Z`; `m':B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `(rep:Z->Z) x` o check
       (fun th -> is_eq(concl th) &&
                  can (find_term ((=) `m':B`)) (concl th) &&
                  can (find_term (fun t -> try fst(dest_const t) =
                                  "RESTRICTION" with _ -> false))
                                    (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      DISCH_THEN(MP_TAC o C AP_THM `(y:Z->K) x`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      AP_TERM `(act:K->B->B) (group_inv G ((y:Z->K) x))`) THEN
    SUBGOAL_THEN
     `group_action G (group_carrier(FST(M:B group#(A->B->B))))
                     (act:K->B->B)`
    ASSUME_TAC THENL
     [USE_THEN "gm" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2
        (REWRITE_RULE[group_module] th))]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                   `act:K->B->B`; `(y:Z->K) x`; `(e:Z->B->B) x m`]
      GROUP_ACTION_LINV) THEN
    MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                   `act:K->B->B`; `(y:Z->K) x`; `(e:Z->B->B) x m'`]
      GROUP_ACTION_LINV) THEN
    USE_THEN "ein" (fun th -> SIMP_TAC[th;
      ASSUME `group_action G (group_carrier(FST(M:B group#(A->B->B))))
                             (act:K->B->B)`;
      ASSUME `(y:Z->K) x IN group_carrier G`; ASSUME `(x:Z) IN X`;
      ASSUME `(m:B) IN group_carrier(FST(M:B group#(A->B->B)))`;
      ASSUME `(m':B) IN group_carrier(FST(M:B group#(A->B->B)))`]);
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "hom" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1 o REWRITE_RULE[group_module_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action G (group_carrier(FST(M:B group#(A->B->B))))
                   (act:K->B->B)`
  (LABEL_TAC "gaM") THENL
   [USE_THEN "gm" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2
      (REWRITE_RULE[group_module] th))]);
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:Z->K->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL R (z:Z->K->B) /\
    !x0. x0 IN R
         ==> EXTENSIONAL (group_carrier G) (z x0) /\
             (!y. y IN group_carrier G
                  ==> z x0 y IN IMAGE ((e:Z->B->B) x0)
                                  (group_carrier(FST(M:B group#(A->B->B))))) /\
             (!s y. s IN group_stabilizer G (b:K->Z->Z) x0 /\
                    y IN group_carrier G
                    ==> z x0 (group_mul G s y) = (act:K->B->B) s (z x0 y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:Z->K->B) IN group_carrier (FST (product_module R
       (\x0. group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
              (subgroup_generated (FST M)
                 (IMAGE ((e:Z->B->B) x0)
                    (group_carrier(FST(M:B group#(A->B->B))))),SND M)
              (act:K->B->B))))` THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0:Z`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `X:Z->bool`; `b:K->Z->Z`; `e:Z->B->B`;
                   `x0:Z`] GROUP_MODULE_DECOMPOSITION_FACTOR) THEN
    REWRITE_TAC[module_on] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `(subgroup_generated (FST M) (IMAGE ((e:Z->B->B) x0)
         (group_carrier(FST(M:B group#(A->B->B))))),SND M)`;
      `act:K->B->B`; `group_stabilizer G (b:K->Z->Z) x0`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; FST] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (FST(M:B group#(A->B->B)))
       (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M)))) =
      IMAGE (e x0) (group_carrier(FST M))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                     `(e:Z->B->B) x0`] SUBGROUP_GROUP_IMAGE) THEN
      REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN USE_THEN "eh" MATCH_MP_TAC THEN
      ASM SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "zc" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "EXTENSIONAL"
                             with _ -> false)) (concl th))) THEN
  FIRST_ASSUM(LABEL_TAC "rp" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_var t) = "rep" with _ -> false))
        (concl th))) THEN
  USE_THEN "ex" (MP_TAC o SPEC
   `\x:Z. (act:K->B->B) (group_inv G ((y:Z->K) x))
          ((z:Z->K->B) ((rep:Z->Z) x) (y x))`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:Z` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "rp" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(x:Z) IN X`)) THEN
    USE_THEN "zc" (MP_TAC o SPEC `(y:Z->K) x` o CONJUNCT1 o CONJUNCT2 o
      C MATCH_MP (ASSUME `(rep:Z->Z) x IN R`)) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "comp" (MP_TAC o SPECL
     [`group_inv G ((y:Z->K) x)`; `(rep:Z->Z) x`; `n:B`]) THEN
    ANTS_TAC THENL
     [SIMP_TAC[GROUP_INV; ASSUME `(y:Z->K) x IN group_carrier G`;
               ASSUME `(n:B) IN group_carrier(FST(M:B group#(A->B->B)))`] THEN
      USE_THEN "RX" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(rep:Z->Z) x`)) THEN
    MP_TAC(ISPECL [`G:K group`; `X:Z->bool`; `b:K->Z->Z`; `(y:Z->K) x`;
                   `x:Z`] GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `(act:K->B->B) (group_inv G ((y:Z->K) x)) n` THEN
    REWRITE_TAC[] THEN
    USE_THEN "gaM" (MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN(X_CHOOSE_THEN `m:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "mu")))] THEN
  EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "zc" (fun th -> REWRITE_TAC[CONJUNCT1
      (MATCH_MP th (ASSUME `(x0:Z) IN R`))]);
    ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x0:Z) IN X` ASSUME_TAC THENL
   [USE_THEN "RX" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = (b:K->Z->Z) (group_inv G g) x0` THEN
  SUBGOAL_THEN `(x1:Z) IN X /\ (b:K->Z->Z) g x1 = x0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x1" THEN CONJ_TAC THENL
     [USE_THEN "ga" (MATCH_MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN ASM_SIMP_TAC[GROUP_INV];
      MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `X:Z->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "rp" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(x1:Z) IN X`)) THEN
  SUBGOAL_THEN `(rep:Z->Z) x1 = x0` (LABEL_TAC "r1") THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[group_orbit] THEN EXISTS_TAC `g:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "comp" (MP_TAC o SPECL [`g:K`; `x1:Z`; `m:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mu" (MP_TAC o C MATCH_MP (ASSUME `(x1:Z) IN X`)) THEN
  REWRITE_TAC[] THEN USE_THEN "r1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_mul G ((y:Z->K) x1) (group_inv G g) IN
    group_stabilizer G (b:K->Z->Z) x0`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `X:Z->bool`; `b:K->Z->Z`; `(y:Z->K) x1`;
                   `group_inv G (g:K)`; `x0:Z`] GROUP_ACTION_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:Z->K->B) x0 g IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [USE_THEN "zc" (MP_TAC o SPEC `g:K` o CONJUNCT1 o CONJUNCT2 o
      C MATCH_MP (ASSUME `(x0:Z) IN R`)) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ein" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:Z->K->B) x0 ((y:Z->K) x1) =
    (act:K->B->B) (group_mul G (y x1) (group_inv G g)) (z x0 g)`
  SUBST1_TAC THENL
   [USE_THEN "zc" (MP_TAC o SPECL
     [`group_mul G ((y:Z->K) x1) (group_inv G g)`; `g:K`] o
     CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME `(x0:Z) IN R`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_INV;
             ASSUME `(y:Z->K) x1 IN group_carrier G`;
             ASSUME `(g:K) IN group_carrier G`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                 `act:K->B->B`; `(y:Z->K) x1`; `group_inv G (g:K)`;
                 `(z:Z->K->B) x0 g`] GROUP_ACTION_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                 `act:K->B->B`; `(y:Z->K) x1`;
                 `(act:K->B->B) (group_inv G g) ((z:Z->K->B) x0 g)`]
    GROUP_ACTION_LINV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_ACTION_RINV THEN
  EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Permutation modules. For a set X with an action a of G and a G-module M,  *)
(* the module product_module X (\x. M) of the functions from X to M, written *)
(* M[X] below, is a G-module by (g f)(x) = g (f(g^-1 x)). An equivariant     *)
(* bijection of G-sets gives an isomorphism of the permutation modules; for  *)
(* an invariant subset Y of X, extension by 0 and restriction form a short   *)
(* exact sequence M[Y] -> M[X] -> M[X - Y] of homomorphisms of G-modules;    *)
(* the permutation module on the left cosets of a subgroup D, which G        *)
(* permutes by left translation, is isomorphic to the module co-induced from *)
(* D, by f |-> (x |-> x (f(x^-1 D))); and on a fixed point it is M. For a    *)
(* finite group G and a family u from X to M, the sum over g of              *)
(* g (u(g^-1 x)) is equivariant in x.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PERMUTATION_MODULE = prove
 (`!r G (X:B->bool) (a:K->B->B) (M:C group#(A->C->C)) (act:K->C->C).
        group_action G X a /\ group_module r G M act
        ==> group_module r G (product_module X (\x. M))
              (\g f. RESTRICTION X (\x. act g (f(a (group_inv G g) x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[group_module; group_action; module_homomorphism;
              GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[MODULE_PRODUCT_MODULE] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN
   `!g i. g IN group_carrier G /\ i IN X
          ==> (a:K->B->B) (group_inv G g) i IN X`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
      THEN
  TRY(REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:B` THEN
      DISCH_TAC) THEN
  ASM_SIMP_TAC[RESTRICTION_UNIQUE; RESTRICTION; GROUP_INV; GROUP_INV_ID;
               GROUP_INV_MUL; GROUP_MUL; GROUP_ID] THEN
  MATCH_MP_TAC GROUP_MODULE_ACTION_MUL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M:C group#(A->C->C)`] THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE = prove
 (`!r G (X:B->bool) (a:K->B->B) (Y:D->bool) (b:K->D->D)
    (M:C group#(A->C->C)) (act:K->C->C) j.
        group_action G X a /\ group_module r G M act /\ BIJ j X Y /\
        (!g x. g IN group_carrier G /\ x IN X ==> j(a g x) = b g (j x))
        ==> group_module_homomorphism r G
             (product_module Y (\y. M),product_module X (\x. M))
             ((\g f. RESTRICTION Y (\y. act g (f(b (group_inv G g) y)))),
              (\g f. RESTRICTION X (\x. act g (f(a (group_inv G g) x)))))
             (\f. RESTRICTION X (f o j)) /\
            module_isomorphism r
             (product_module Y (\y. M),product_module X (\x. M))
             (\f. RESTRICTION X (f o j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->D`; `X:B->bool`; `Y:D->bool`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j':D->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN X
          ==> (a:K->B->B) (group_inv G g) x IN X`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (product_module Y (\y:D. (M:C group#(A->C->C))),
      product_module X (\x:B. M))
     (\f. RESTRICTION X ((f:D->C) o (j:B->D))) /\
    module_homomorphism r
     (product_module X (\x:B. (M:C group#(A->C->C))),
      product_module Y (\y:D. M))
     (\f. RESTRICTION Y ((f:B->C) o (j':D->B)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; o_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRY(REWRITE_TAC[RESTRICTION_EXTENSION] THEN GEN_TAC THEN DISCH_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `f:D->C`] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND;
                IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; GROUP_INV];
    MP_TAC(ISPECL
     [`r:A ring`; `product_module Y (\y:D. (M:C group#(A->C->C)))`;
      `product_module X (\x:B. (M:C group#(A->C->C)))`;
      `\f. RESTRICTION X ((f:D->C) o (j:B->D))`;
      `\f. RESTRICTION Y ((f:B->C) o (j':D->B))`]
     MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
    REWRITE_TAC[module_isomorphisms] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND;
                IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE; o_THM] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

let SHORT_EXACT_PERMUTATION_MODULE = prove
 (`!r G (X:B->bool) (a:K->B->B) (M:C group#(A->C->C)) (act:K->C->C) Y.
        group_action G X a /\ group_module r G M act /\ Y SUBSET X /\
        (!g y. g IN group_carrier G /\ y IN Y ==> a g y IN Y)
        ==> group_module_homomorphism r G
             (product_module Y (\x. M),product_module X (\x. M))
             ((\g f. RESTRICTION Y (\x. act g (f(a (group_inv G g) x)))),
              (\g f. RESTRICTION X (\x. act g (f(a (group_inv G g) x)))))
             (\f. RESTRICTION X
                   (\x. if x IN Y then f x else group_id(FST M))) /\
            group_module_homomorphism r G
             (product_module X (\x. M),product_module (X DIFF Y) (\x. M))
             ((\g f. RESTRICTION X (\x. act g (f(a (group_inv G g) x)))),
              (\g f. RESTRICTION (X DIFF Y)
                       (\x. act g (f(a (group_inv G g) x)))))
             (\f. RESTRICTION (X DIFF Y) f) /\
            short_exact_module_sequence r
             (product_module Y (\x. M),product_module X (\x. M),
              product_module (X DIFF Y) (\x. M))
             ((\f. RESTRICTION X
                    (\x. if x IN Y then f x else group_id(FST M))),
              (\f. RESTRICTION (X DIFF Y) f))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`M:C group`; `e:A->C->C`; `act:K->C->C`; `Y:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action] o
    check (fun th -> concl th = `group_action G (X:B->bool) (a:K->B->B)`)) THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier G /\ x IN X
           ==> (a:K->B->B) (group_inv G g) x IN X) /\
    (!g x. g IN group_carrier G /\ x IN X
           ==> ((a:K->B->B) (group_inv G g) x IN Y <=> x IN Y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    EQ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_INV]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `X:B->bool`; `a:K->B->B`; `g:K`; `x:B`]
      GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; short_exact_module_sequence;
              product_module; FST; SND] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (p' /\ q') /\ (p /\ q ==> s)
    ==> (p /\ p') /\ (q /\ q') /\ s`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; PRODUCT_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_DIFF] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRY(REWRITE_TAC[RESTRICTION_EXTENSION; IN_DIFF] THEN GEN_TAC THEN
        STRIP_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_DIFF] THEN
    TRY COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    ASM_SMT_TAC[MODULE_SMUL_ID; GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `f:B->C`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_DIFF] THEN X_GEN_TAC `z:B` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_DIFF] THEN
    TRY COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    try CONJ th (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM th)
    with Failure _ -> th) THEN
  ASM_REWRITE_TAC[module_monomorphism; module_exactness; module_epimorphism]
      THEN
  ASM_REWRITE_TAC[group_monomorphism; group_epimorphism; group_exactness;
                  group_image; group_kernel; PRODUCT_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f1:B->C`; `f2:B->C`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    EXISTS_TAC `Y:B->bool` THEN
    EXISTS_TAC `\i:B. group_carrier(M:C group)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:B` o check (is_eq o concl)) THEN
    SUBGOAL_THEN `(i:B) IN X` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `Y SUBSET (X:B->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICTION]];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `f:B->C` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:B->C` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
         THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; IN_DIFF;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `i:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID];
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; IN_DIFF] THEN
      STRIP_TAC THEN EXISTS_TAC `RESTRICTION Y (f:B->C)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RESTRICTION];
        X_GEN_TAC `i:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(i:B) IN X` ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
            check (fun th -> concl th = `Y SUBSET (X:B->bool)`)) THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RESTRICTION]]]];
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `h:B->C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:B->C` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
         THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                  IN_DIFF] THEN
      SIMP_TAC[];
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_DIFF] THEN STRIP_TAC THEN
      EXISTS_TAC
       `RESTRICTION X (\i. if i IN Y then group_id M else (h:B->C) i)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE; IN_DIFF] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RESTRICTION];
        X_GEN_TAC `i:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID]]]]);;

(* Here g takes a left coset c of D to IMAGE (group_mul G g) c.              *)
let GROUP_MODULE_ISOMORPHISM_PERMUTATION_COINDUCED = prove
 (`!r G D (M:C group#(A->C->C)) (act:K->C->C).
        D subgroup_of G /\ group_module r G M act
        ==> group_module_homomorphism r G
             (product_module {left_coset G x D | x | x IN group_carrier G}
                             (\c. M),
              group_coinduced G D M act)
             ((\g f. RESTRICTION {left_coset G x D | x | x IN group_carrier G}
                       (\c. act g
                             (f((IMAGE o group_mul G) (group_inv G g) c)))),
              group_coinduced_action G)
             (\f. RESTRICTION (group_carrier G)
                    (\x. act x (f(left_coset G (group_inv G x) D)))) /\
            module_isomorphism r
             (product_module {left_coset G x D | x | x IN group_carrier G}
                             (\c. M),
              group_coinduced G D M act)
             (\f. RESTRICTION (group_carrier G)
                    (\x. act x (f(left_coset G (group_inv G x) D))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_module r (subgroup_generated (G:K group) D)
                  (M:C group#(A->C->C)) (act:K->C->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:C group#(A->C->C)`;
                 `act:K->C->C`; `D:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th = `group_module r G (M:C group#(A->C->C))
        (act:K->C->C)`)) THEN
  SUBGOAL_THEN `(D:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  ABBREV_TAC
   `GD = {left_coset G x (D:K->bool) | x | x IN group_carrier G}` THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> left_coset G x (D:K->bool) IN GD) /\
    (!c. c IN GD ==> ?x. x IN group_carrier G /\
                         c = left_coset G (group_inv G x) D) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (left_coset G x D = left_coset G y D <=>
                group_mul G (group_inv G x) y IN D)) /\
    (!g x. g IN group_carrier G /\ x IN group_carrier G
           ==> (IMAGE o group_mul G) g (left_coset G x D) =
               left_coset G (group_mul G g x) D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "GD" THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      REPEAT STRIP_TAC THEN EXISTS_TAC `group_inv G (x:K)` THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      ASM_SIMP_TAC[LEFT_COSET_EQ];
      SIMP_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:(K->bool)->K. !c. c IN GD
          ==> rep c IN group_carrier G /\
              c = left_coset G (group_inv G (rep c)) D`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN cartesian_product GD (\c. group_carrier(FST(M:C group#(A->C->C))))
        ==> RESTRICTION (group_carrier G)
              (\x. (act:K->C->C) x (u(left_coset G (group_inv G x) D))) IN
            group_carrier(FST(group_coinduced G D M act))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `u:(K->bool)->C` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th =
        `!g x. g IN group_carrier G /\
               x IN group_carrier(FST(M:C group#(A->C->C)))
               ==> (act:K->C->C) g x IN group_carrier (FST M)`)) THEN
      ASM_SIMP_TAC[GROUP_INV];
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV_MUL] THEN
      SUBGOAL_THEN
       `left_coset G (group_mul G (group_inv G x) (group_inv G y)) D =
        left_coset G (group_inv G x) (D:K->bool)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_MUL; GROUP_INV_INV] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_module] o
    check (fun th -> concl th = `group_module r G (M:C group#(A->C->C))
        (act:K->C->C)`)) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(group_coinduced G D (M:C group#(A->C->C))
                                 (act:K->C->C)))
        ==> RESTRICTION GD (\c. act (group_inv G ((rep:(K->bool)->K) c))
                                   (f(rep c))) IN
            cartesian_product GD (\c. group_carrier(FST M))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `f:K->C` THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!g x. g IN group_carrier G
          /\ x IN group_carrier(FST(M:C group#(A->C->C)))
                        ==> (act:K->C->C) g x IN group_carrier (FST M)`)) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN cartesian_product GD (\c. group_carrier(FST(M:C group#(A->C->C))))
        ==> RESTRICTION GD
             (\c. (act:K->C->C) (group_inv G ((rep:(K->bool)->K) c))
                   (RESTRICTION (group_carrier G)
                     (\x. act x (u(left_coset G (group_inv G x) D)))
                     (rep c))) =
            u`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:(K->bool)->C` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:K->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `rep:(K->bool)->K`)) (concl th) &&
      not (can (find_term ((=) `act:K->C->C`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    ASM_SIMP_TAC[RESTRICTION; MATCH_MP (REWRITE_RULE[IMP_CONJ]
        GROUP_ACTION_LINV)
      (ASSUME `group_action G (group_carrier(FST(M:C group#(A->C->C))))
          (act:K->C->C)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(group_coinduced G D (M:C group#(A->C->C))
                                 (act:K->C->C)))
        ==> RESTRICTION (group_carrier G)
             (\x. act x (RESTRICTION GD
                          (\c. act (group_inv G ((rep:(K->bool)->K) c))
                                   (f(rep c)))
                          (left_coset G (group_inv G x) D))) = f`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `f:K->C` THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `left_coset G (group_inv G x) (D:K->bool) IN GD` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_ASSUM(MP_TAC o SPEC `left_coset G (group_inv G x) (D:K->bool)` o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `rep:(K->bool)->K`)) (concl th) &&
        not (can (find_term ((=) `act:K->C->C`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `y = (rep:(K->bool)->K)(left_coset G (group_inv G x) D)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G x (group_inv G y) IN (D:K->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `left_coset G (group_inv G x) D =
                      left_coset G (group_inv G y) (D:K->bool)`) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:K->C) x = f(group_mul G (group_mul G x (group_inv G y)) y)`
    SUBST1_TAC THENL
     [AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G
                    ==> left_coset G (group_inv G x) (D:K->bool) IN GD`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (product_module GD (\c. M:C group#(A->C->C)),group_coinduced G D M act)
     (\u. RESTRICTION (group_carrier G)
            (\x. (act:K->C->C) x (u(left_coset G (group_inv G x) D)))) /\
    module_homomorphism r
     (group_coinduced G D M act,product_module GD (\c. M:C group#(A->C->C)))
     (\f. RESTRICTION GD
            (\c. (act:K->C->C) (group_inv G ((rep:(K->bool)->K) c))
                  (f(rep c))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    (CONJ_TAC THENL
      [CONJ_TAC THENL
        [REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
         FIRST_ASSUM MATCH_ACCEPT_TAC;
         ALL_TAC];
       ALL_TAC]) THEN
    ASM_REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND; IN_ELIM_THM;
                    IN_CARTESIAN_PRODUCT] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
      THENL
   [(MAP_EVERY X_GEN_TAC [`g:K`; `u:(K->bool)->C`] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_INV_MUL]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MODULE_ACTION_MUL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M:C group#(A->C->C)`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
    `!i. i IN GD
         ==> (u:(K->bool)->C) i IN
             group_carrier(FST(M:C group#(A->C->C)))`)) THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
    `!x. x IN group_carrier G ==> left_coset G x (D:K->bool) IN GD`)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    MP_TAC(ISPECL
   [`r:A ring`; `product_module GD (\c:K->bool. (M:C group#(A->C->C)))`;
    `group_coinduced G D (M:C group#(A->C->C)) (act:K->C->C)`;
    `\u. RESTRICTION (group_carrier G)
           (\x. (act:K->C->C) x (u(left_coset G (group_inv G x) D)))`;
    `\f. RESTRICTION GD
           (\c. (act:K->C->C) (group_inv G ((rep:(K->bool)->K) c))
                 (f(rep c)))`]
   MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  REWRITE_TAC[module_isomorphisms] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    X_GEN_TAC `u:(K->bool)->C` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let GROUP_MODULE_ISOMORPHISM_PERMUTATION_SING = prove
 (`!r G (M:C group#(A->C->C)) (act:K->C->C) (a:K->B->B) z.
        group_module r G M act /\ (!g. g IN group_carrier G ==> a g z = z)
        ==> group_module_homomorphism r G
             (M,product_module {z} (\x. M))
             (act,(\g f. RESTRICTION {z} (\x. act g (f(a (group_inv G g) x)))))
             (\m. RESTRICTION {z} (\x. m)) /\
            module_isomorphism r (M,product_module {z} (\x. M))
             (\m. RESTRICTION {z} (\x. m))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`M:C group`; `e:A->C->C`; `act:K->C->C`; `a:K->B->B`; `z:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      ((M:C group,(e:A->C->C)),product_module {z:B} (\x. (M,e)))
      (\m:C. RESTRICTION {z} (\x. m)) /\
    module_homomorphism r (product_module {z:B} (\x. (M,e)),(M,e))
      (\f:B->C. f z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; product_module;
                PRODUCT_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_SING; FORALL_UNWIND_THM2] THEN
    SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_SING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `m:C`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_SING] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_SING; GROUP_INV];
    MP_TAC(ISPECL
     [`r:A ring`; `(M:C group,(e:A->C->C))`;
      `product_module {z:B} (\x. (M:C group,(e:A->C->C)))`;
      `\m:C. RESTRICTION {z:B} (\x. m)`; `\f:B->C. f z`]
     MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
    REWRITE_TAC[module_isomorphisms] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; IN_CARTESIAN_PRODUCT;
                IN_SING; FORALL_UNWIND_THM2] THEN
    SIMP_TAC[RESTRICTION; IN_SING] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE; IN_SING; FORALL_UNWIND_THM2]]);;

let GROUP_MODULE_EQUIVARIANT_AVERAGE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) X (b:K->Z->Z) u.
        group_module r G M act /\ FINITE(group_carrier G) /\
        group_action G X b /\
        (!x. x IN X ==> u x IN group_carrier(FST M))
        ==> !f x. f IN group_carrier G /\ x IN X
                  ==> act f (group_sum (FST M) (group_carrier G)
                               (\g. act g (u(b (group_inv G g) x)))) =
                      group_sum (FST M) (group_carrier G)
                               (\g. act g (u(b (group_inv G g) (b f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`f:K`; `x:Z`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\ y IN X
          ==> (act:K->B->B) g (u((b:K->Z->Z) (group_inv G g) y)) IN
              group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASSUME_TAC th) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_action; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `(act:K->B->B) f`; `group_carrier(G:K group)`;
                 `\g. (act:K->B->B) g (u((b:K->Z->Z) (group_inv G g) x))`]
         GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SMT_TAC[group_module];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `FST(M:B group#(A->B->B))`; `f:K`;
                 `\g. (act:K->B->B) g (u((b:K->Z->Z) (group_inv G g)
                                         (b f x)))`]
         GROUP_SUM_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `(b:K->Z->Z) (group_mul G (group_inv G g) (group_inv G f)) (b f x) =
    b (group_inv G g) x`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[GROUP_ACTION_MUL; GROUP_ACTION_LINV; GROUP_INV;
                  group_action];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[group_action; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Permutation lattices. The permutation lattice Z^X of a G-set X is the     *)
(* permutation module of the integers, the module                            *)
(* product_module X (\x. zmodule integer_group) with (g z)(x) = z(g^-1 x).   *)
(* The projection e x onto the coordinate x, which takes z to the function   *)
(* equal to z at x and to 0 elsewhere, satisfies g (e x z) = e (g x) (g z);  *)
(* the projections separate the elements, and compatible families glue, so   *)
(* that the decomposition by the support applies. An equivariant family e    *)
(* from a finite X to a module M over the integers gives the homomorphism of *)
(* G-modules from Z^X to M that takes z to the sum over x of z(x) e(x).      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PERMUTATION_INTEGERS = prove
 (`!G X (b:K->Z->Z).
        group_action G X b
        ==> group_module integer_ring G
             (product_module X (\x. zmodule integer_group))
             (\g z. RESTRICTION X (\x. z(b (group_inv G g) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `X:Z->bool`; `b:K->Z->Z`;
    `zmodule integer_group`; `\(g:K) (x:int). x`]
   GROUP_MODULE_PERMUTATION_MODULE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_ZMODULE; ABELIAN_INTEGER_GROUP]);;

(* The hypotheses on the family e of GROUP_MODULE_DECOMPOSITION_COINDUCED,   *)
(* for the projections e x of the permutation lattice.                       *)
let GROUP_MODULE_PERMUTATION_PROJECTIONS = prove
 (`!G X (b:K->Z->Z).
        group_action G X b
        ==> (!x. module_homomorphism integer_ring
                  (product_module X (\x. zmodule integer_group),
                   product_module X (\x. zmodule integer_group))
                  (\z. RESTRICTION X (\y. if y = x then z y else &0))) /\
            (!g x (z:Z->int).
                     g IN group_carrier G /\ x IN X
                     ==> RESTRICTION X
                          (\y. RESTRICTION X (\y'. if y' = x then z y' else &0)
                                (b (group_inv G g) y)) =
                         RESTRICTION X
                          (\y. if y = b g x
                               then RESTRICTION X
                                     (\y'. z(b (group_inv G g) y')) y
                               else &0)) /\
            (!z z'. z IN group_carrier
                          (FST(product_module X
                                (\x. zmodule integer_group))) /\
                    z' IN group_carrier
                           (FST(product_module X
                                 (\x. zmodule integer_group))) /\
                    (!x. x IN X
                         ==> RESTRICTION X (\y. if y = x then z y else &0) =
                             RESTRICTION X (\y. if y = x then z' y else &0))
                    ==> z = z') /\
            (!u. (!x. x IN X
                      ==> u x IN
                          IMAGE (\z. RESTRICTION X
                                       (\y. if y = x then z y else &0))
                                (group_carrier
                                  (FST(product_module X
                                        (\x. zmodule integer_group)))))
                 ==> ?m. m IN
                         group_carrier
                          (FST(product_module X
                                (\x. zmodule integer_group))) /\
                         !x. x IN X
                             ==> RESTRICTION X
                                  (\y. if y = x then m y else &0) = u x)`,
  REWRITE_TAC[GSYM ZMODULE_PRODUCT_GROUP; zmodule; FST] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[PRODUCT_GROUP; INTEGER_GROUP; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:Z` THEN REWRITE_TAC[module_homomorphism; FST; SND] THEN
    SUBGOAL_THEN
     `group_homomorphism (product_group X (\x:Z. integer_group),
                          product_group X (\x. integer_group))
                         (\z. RESTRICTION X (\y. if y = x then z y else &0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[PRODUCT_GROUP; INTEGER_GROUP;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `y:Z` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN REWRITE_TAC[INT_ADD_LID];
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        SIMP_TAC[BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)])];
    MAP_EVERY X_GEN_TAC [`g:K`; `x:Z`; `z:Z->int`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Z` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:K->Z->Z) (group_inv G g) y IN X` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(b:K->Z->Z) (group_inv G g) y = x <=> y = b g x`
    SUBST1_TAC THENL
     [EQ_TAC THENL
       [DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC GROUP_ACTION_RINV;
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV] THEN
      EXISTS_TAC `X:Z->bool` THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:Z->int`; `y:Z->int`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:Z` THEN
    ASM_CASES_TAC `(x:Z) IN X` THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `x:Z` o
        C MATCH_MP (ASSUME `(x:Z) IN X`) o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `u:Z->Z->int` THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(LABEL_TAC "u") THEN
    EXISTS_TAC `RESTRICTION X (\x. (u:Z->Z->int) x x)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [GSYM IN] THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `x:Z` THEN DISCH_TAC THEN
    USE_THEN "u" (MP_TAC o C MATCH_MP (ASSUME `(x:Z) IN X`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:Z->int` (CONJUNCTS_THEN2 ASSUME_TAC
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:Z` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RESTRICTION]]);;

let GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM = prove
 (`!G X (b:K->Z->Z) (M:B group#(int->B->B)) (act:K->B->B) e.
        group_module integer_ring G M act /\ group_action G X b /\
        FINITE X /\
        (!x. x IN X ==> e x IN group_carrier(FST M)) /\
        (!g x. g IN group_carrier G /\ x IN X ==> act g (e x) = e(b g x))
        ==> group_module_homomorphism integer_ring G
             (product_module X (\x. zmodule integer_group),M)
             ((\g z. RESTRICTION X (\x. z(b (group_inv G g) x))),act)
             (\z. group_sum (FST M) X (\x. group_zpow (FST M) (e x) (z x)))`,
  REWRITE_TAC[GSYM ZMODULE_PRODUCT_GROUP; zmodule] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier(FST(M:B group#(int->B->B)))
          ==> SND M n x = group_zpow (FST M) x n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FST(M:B group#(int->B->B))`;
                   `SND(M:B group#(int->B->B))`]
      MODULE_INTEGER_RING_UNIQUE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; group_module_homomorphism;
               module_homomorphism; GROUP_HOMOMORPHISM; FST; SND;
               GROUP_SUM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[PRODUCT_GROUP; GROUP_ZPOW_PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
              INTEGER_GROUP; GROUP_ZPOW_INTEGER_GROUP; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:Z->int`; `w:Z->int`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ZPOW_ADD];
    MAP_EVERY X_GEN_TAC [`n:int`; `z:Z->int`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_ZPOW o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL];
    MAP_EVERY X_GEN_TAC [`g:K`; `z:Z->int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`FST(M:B group#(int->B->B))`; `FST(M:B group#(int->B->B))`;
                   `(act:K->B->B) g`; `X:Z->bool`;
                   `\x. group_zpow (FST(M:B group#(int->B->B)))
                                   ((e:Z->B) x) ((z:Z->int) x)`]
           GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    SUBGOAL_THEN
     `group_homomorphism (FST(M:B group#(int->B->B)),FST M)
                         ((act:K->B->B) g)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `integer_ring` THEN ASM_SMT_TAC[group_module];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    MP_TAC(ISPECL [`FST(M:B group#(int->B->B))`; `(b:K->Z->Z) g`;
                   `\y. group_zpow (FST(M:B group#(int->B->B))) ((e:Z->B) y)
                          (RESTRICTION X (\x. (z:Z->int)
                             ((b:K->Z->Z) (group_inv (G:K group) g) x)) y)`;
                   `X:Z->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GROUP_ACTION_INJECTIVE];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE ((b:K->Z->Z) g) X = X` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_ACTION_BIJECTIVE; group_action];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `x:Z` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:K->Z->Z) g x IN X` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`G:K group`; `X:Z->bool`; `b:K->Z->Z`; `g:K`; `x:Z`]
      GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th])]);;
