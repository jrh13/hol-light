(* ========================================================================= *)
(* Cochain complexes of modules and their cohomology.                        *)
(*                                                                           *)
(* A cochain complex over a ring r is a pair (C,d) of modules C n over r, in *)
(* the sense of Algebra/modules.ml and all with carriers in one type, and    *)
(* module homomorphisms d n : C n -> C (n + 1), n = 0, 1, ..., with          *)
(* d (n + 1) o d n = 0 (cochain_complex r (C,d)). Its cohomology in degree n *)
(* is the module cochain_cohomology (C,d) n of the cocycles modulo the       *)
(* coboundaries; an element is the class cochain_cohomology_class (C,d) n c  *)
(* of a cocycle c. A homomorphism of complexes (cochain_homomorphism)        *)
(* induces the maps cochain_cohomology_map on cohomology, and a short exact  *)
(* sequence of complexes (short_exact_cochain_sequence) has the natural      *)
(* connecting homomorphisms cochain_connecting_map and the long exact        *)
(* sequence of cohomology (COCHAIN_COHOMOLOGY_LONG_EXACT_SEQUENCE).          *)
(*                                                                           *)
(* The last part is on complexes of period two: a periodic pair on an        *)
(* abelian group G is a pair of endomorphisms f, g with f g = g f = 0        *)
(* (group_periodic_pair G (f,g)), its homology group_periodic_homology G f g *)
(* is ker f / im g, and a short exact sequence of groups with periodic pairs *)
(* has an exact hexagon of homologies (GROUP_PERIODIC_HOMOLOGY_HEXAGON).     *)
(*                                                                           *)
(* A complex stands in a statement as an explicit pair (C,d) or as a         *)
(* variable K, with FST K n for its modules and SND K n for its              *)
(* differentials; for each constant c the theorem C_PAIR is its definition   *)
(* at an explicit pair.                                                      *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Algebra/modules.ml";;

(* ------------------------------------------------------------------------- *)
(* Cochain complexes. A cochain complex over r has modules C n and module    *)
(* homomorphisms d n : C n -> C (n + 1) with d (n + 1) o d n = 0, for every  *)
(* natural number n. The definition is made for a variable K, with FST K for *)
(* the family C and SND K for d; COCHAIN_COMPLEX_PAIR is the definition at   *)
(* an explicit pair (C,d).                                                   *)
(* ------------------------------------------------------------------------- *)

let cochain_complex = new_definition
 `cochain_complex (r:A ring) (K:(num->X group#(A->X->X))#(num->X->X)) <=>
        (!n. module r (FST K n)) /\
        (!n. module_homomorphism r (FST K n,FST K (SUC n)) (SND K n)) /\
        (!n x. x IN group_carrier(FST(FST K n))
               ==> SND K (SUC n) (SND K n x) =
                   group_id(FST(FST K (SUC(SUC n)))))`;;

let COCHAIN_COMPLEX_PAIR = prove
 (`!r (C:num->X group#(A->X->X)) d.
        cochain_complex r (C,d) <=>
        (!n. module r (C n)) /\
        (!n. module_homomorphism r (C n,C(SUC n)) (d n)) /\
        (!n x. x IN group_carrier(FST(C n))
               ==> d (SUC n) (d n x) = group_id(FST(C(SUC(SUC n)))))`,
  REWRITE_TAC[cochain_complex]);;

let COCHAIN_COMPLEX_IMP_MODULE = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d) ==> module r (C n)`,
  SIMP_TAC[cochain_complex]);;

let COCHAIN_COMPLEX_IMP_MODULE_HOMOMORPHISM = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> module_homomorphism r (C n,C(SUC n)) (d n)`,
  SIMP_TAC[cochain_complex]);;

let COCHAIN_COMPLEX_IMP_GROUP_HOMOMORPHISM = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> group_homomorphism (FST(C n),FST(C(SUC n))) (d n)`,
  MESON_TAC[COCHAIN_COMPLEX_IMP_MODULE_HOMOMORPHISM;
            MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let COCHAIN_COMPLEX_DIFFERENTIAL = prove
 (`!r (C:num->X group#(A->X->X)) d n x.
        cochain_complex r (C,d) /\ x IN group_carrier(FST(C n))
        ==> d n x IN group_carrier(FST(C(SUC n)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COMPLEX_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let COCHAIN_COMPLEX_DIFFERENTIAL_DIFFERENTIAL = prove
 (`!r (C:num->X group#(A->X->X)) d n x.
        cochain_complex r (C,d) /\ x IN group_carrier(FST(C n))
        ==> d (SUC n) (d n x) = group_id(FST(C(SUC(SUC n))))`,
  SIMP_TAC[cochain_complex]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles, coboundaries and cohomology. The cocycles of degree n are the   *)
(* kernel of d n. The coboundaries are defined by the two cases of the       *)
(* degree, {0} in degree 0 and the image of d n in degree n + 1;             *)
(* COCHAIN_COBOUNDARIES_ALT is the one equation for all degrees. Both are    *)
(* submodules of C n, and the coboundaries lie in the cocycles. The          *)
(* cohomology is the quotient of the module on the cocycles (module_on of    *)
(* Algebra/modules.ml) by the coboundaries; it is a module, and it is finite *)
(* when C n is.                                                              *)
(* ------------------------------------------------------------------------- *)

let cochain_cocycles = new_definition
 `cochain_cocycles (K:(num->X group#(A->X->X))#(num->X->X)) n =
        group_kernel (FST(FST K n),FST(FST K (SUC n))) (SND K n)`;;

let COCHAIN_COCYCLES_PAIR = prove
 (`!(C:num->X group#(A->X->X)) d n.
        cochain_cocycles (C,d) n =
        group_kernel (FST(C n),FST(C(SUC n))) (d n)`,
  REWRITE_TAC[cochain_cocycles]);;

let cochain_coboundaries = define
 `cochain_coboundaries (K:(num->X group#(A->X->X))#(num->X->X)) 0 =
        {group_id(FST(FST K 0))} /\
  cochain_coboundaries K (SUC n) =
        group_image (FST(FST K n),FST(FST K (SUC n))) (SND K n)`;;

let COCHAIN_COBOUNDARIES_PAIR = prove
 (`(!(C:num->X group#(A->X->X)) d.
        cochain_coboundaries (C,d) 0 = {group_id(FST(C 0))}) /\
   (!(C:num->X group#(A->X->X)) d n.
        cochain_coboundaries (C,d) (SUC n) =
        group_image (FST(C n),FST(C(SUC n))) (d n))`,
  REWRITE_TAC[cochain_coboundaries]);;

let COCHAIN_COBOUNDARIES_ALT = prove
 (`!(K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_coboundaries K n =
        if n = 0 then {group_id(FST(FST K 0))}
        else group_image (FST(FST K (n - 1)),FST(FST K n)) (SND K (n - 1))`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[cochain_coboundaries; NOT_SUC; SUC_SUB1]);;

let cochain_cohomology = new_definition
 `cochain_cohomology (K:(num->X group#(A->X->X))#(num->X->X)) n =
        quotient_module (module_on (FST K n) (cochain_cocycles K n))
                        (cochain_coboundaries K n)`;;

let COCHAIN_COHOMOLOGY_PAIR = prove
 (`!(C:num->X group#(A->X->X)) d n.
        cochain_cohomology (C,d) n =
        quotient_module (module_on (C n) (cochain_cocycles (C,d) n))
                        (cochain_coboundaries (C,d) n)`,
  REWRITE_TAC[cochain_cohomology]);;

let IN_COCHAIN_COCYCLES = prove
 (`!(C:num->X group#(A->X->X)) d n x.
        x IN cochain_cocycles (C,d) n <=>
        x IN group_carrier(FST(C n)) /\
        d n x = group_id(FST(C(SUC n)))`,
  REWRITE_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM]);;

let SUBMODULE_COCHAIN_COCYCLES = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> submodule r (C n) (cochain_cocycles (C,d) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cocycles] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST((C:num->X group#(A->X->X)) n)`;
    `SND((C:num->X group#(A->X->X)) n)`;
    `FST((C:num->X group#(A->X->X)) (SUC n))`;
    `SND((C:num->X group#(A->X->X)) (SUC n))`;
    `(d:num->X->X) n`]
   SUBMODULE_GROUP_KERNEL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[COCHAIN_COMPLEX_PAIR]);;

let SUBMODULE_COCHAIN_COBOUNDARIES = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> submodule r (C n) (cochain_coboundaries (C,d) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR] THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST((C:num->X group#(A->X->X)) 0)`;
      `SND((C:num->X group#(A->X->X)) 0)`]
     SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[COCHAIN_COMPLEX_PAIR];
    MP_TAC(ISPECL
     [`r:A ring`; `FST((C:num->X group#(A->X->X)) n')`;
      `SND((C:num->X group#(A->X->X)) n')`;
      `FST((C:num->X group#(A->X->X)) (SUC n'))`;
      `SND((C:num->X group#(A->X->X)) (SUC n'))`;
      `(d:num->X->X) n'`]
     SUBMODULE_GROUP_IMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[COCHAIN_COMPLEX_PAIR]]);;

let COCHAIN_COBOUNDARIES_SUBSET_COCYCLES = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K
        ==> cochain_coboundaries K n SUBSET cochain_cocycles K n`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; cochain_cocycles; SUBSET; IN_SING;
              group_kernel; group_image; IN_ELIM_THM; FORALL_IN_IMAGE] THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    ASM_MESON_TAC[COCHAIN_COMPLEX_IMP_GROUP_HOMOMORPHISM];
    X_GEN_TAC `f:X` THEN DISCH_TAC THEN
    ASM_MESON_TAC[COCHAIN_COMPLEX_DIFFERENTIAL;
                  COCHAIN_COMPLEX_DIFFERENTIAL_DIFFERENTIAL]]);;

let SUBGROUP_COCHAIN_COCYCLES = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> cochain_cocycles (C,d) n subgroup_of FST(C n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST((C:num->X group#(A->X->X)) n)`;
    `SND((C:num->X group#(A->X->X)) n)`;
    `cochain_cocycles (C:num->X group#(A->X->X),d:num->X->X) n`]
   SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[PAIR; SUBMODULE_COCHAIN_COCYCLES]);;

(* What the quotient in the definition of cochain_cohomology asks for.       *)
let SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> module r (module_on (C n) (cochain_cocycles (C,d) n)) /\
            submodule r (module_on (C n) (cochain_cocycles (C,d) n))
                      (cochain_coboundaries (C,d) n) /\
            cochain_coboundaries (C,d) n normal_subgroup_of
            subgroup_generated (FST(C n)) (cochain_cocycles (C,d) n)`,
  REPEAT GEN_TAC THEN PURE_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
                 `n:num`] SUBMODULE_COCHAIN_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
                 `n:num`] SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C:num->X group#(A->X->X),d:num->X->X)`;
                 `n:num`] COCHAIN_COBOUNDARIES_SUBSET_COCYCLES) THEN
  SUBGOAL_THEN `module (r:A ring) ((C:num->X group#(A->X->X)) n)`
  MP_TAC THENL [ASM_MESON_TAC[COCHAIN_COMPLEX_PAIR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`cochain_coboundaries (C:num->X group#(A->X->X),d:num->X->X) n`,
           `B:X->bool`) THEN
  SPEC_TAC(`cochain_cocycles (C:num->X group#(A->X->X),d:num->X->X) n`,
           `Z:X->bool`) THEN
  SPEC_TAC(`(C:num->X group#(A->X->X)) n`,`M:X group#(A->X->X)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`G:X group`; `e:A->X->X`; `Z:X->bool`; `B:X->bool`] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:X group) (Z:X->bool)`;
    `e:A->X->X`; `B:X->bool`]
   SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:X group) (Z:X->bool)`;
    `e:A->X->X`] MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED;
               ABELIAN_GROUP_NORMAL_SUBGROUP]);;

let MODULE_COCHAIN_COHOMOLOGY = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K ==> module r (cochain_cohomology K n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cohomology] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  ASM_MESON_TAC[SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES]);;

let FINITE_COCHAIN_COHOMOLOGY = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K /\ FINITE(group_carrier(FST(FST K n)))
        ==> FINITE(group_carrier(FST(cochain_cohomology K n)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[cochain_cohomology; module_on; quotient_module; FST] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED] THEN
  ASM_MESON_TAC[SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES]);;

(* ------------------------------------------------------------------------- *)
(* The class of a cocycle. cochain_cohomology_class (C,d) n c is the coset   *)
(* of the coboundaries by c in the group of C n. The coset in the module on  *)
(* the cocycles, which is what an element of the quotient module is, is the  *)
(* same set (COCHAIN_COHOMOLOGY_CLASS_ALT). So the elements of the           *)
(* cohomology are the classes of the cocycles (CARRIER_COCHAIN_COHOMOLOGY).  *)
(* COCHAIN_COHOMOLOGY_CLASS_CLAUSES has the sum and the scalar multiples of  *)
(* classes, the condition for two cocycles to have the same class, and the   *)
(* zero of the cohomology, which is the set of the coboundaries. The element *)
(* @c. c IN x that the choice operator takes from a class x is a cocycle     *)
(* with the class x (COCHAIN_COHOMOLOGY_REPRESENTATIVE); the maps on         *)
(* cohomology are defined through it. The cohomology is trivial exactly when *)
(* every cocycle is a coboundary.                                            *)
(* ------------------------------------------------------------------------- *)

let cochain_cohomology_class = new_definition
 `cochain_cohomology_class (K:(num->X group#(A->X->X))#(num->X->X)) n c =
        right_coset (FST(FST K n)) (cochain_coboundaries K n) c`;;

let COCHAIN_COHOMOLOGY_CLASS_PAIR = prove
 (`!(C:num->X group#(A->X->X)) d n c.
        cochain_cohomology_class (C,d) n c =
        right_coset (FST(C n)) (cochain_coboundaries (C,d) n) c`,
  REWRITE_TAC[cochain_cohomology_class]);;

let COCHAIN_COHOMOLOGY_CLASS_ALT = prove
 (`!(C:num->X group#(A->X->X)) d n c.
        cochain_cohomology_class (C,d) n c =
        right_coset (subgroup_generated (FST(C n)) (cochain_cocycles (C,d) n))
                    (cochain_coboundaries (C,d) n) c`,
  REWRITE_TAC[cochain_cohomology_class; RIGHT_COSET_SUBGROUP_GENERATED]);;

let CARRIER_COCHAIN_COHOMOLOGY = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K
        ==> group_carrier(FST(cochain_cohomology K n)) =
            {cochain_cohomology_class K n c |c| c IN cochain_cocycles K n}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_CLASS_ALT; cochain_cohomology; module_on;
              quotient_module; FST] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let COCHAIN_COHOMOLOGY_CLASS_CLAUSES = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> (!c c'. c IN cochain_cocycles (C,d) n /\
                    c' IN cochain_cocycles (C,d) n
                    ==> group_mul (FST(cochain_cohomology (C,d) n))
                         (cochain_cohomology_class (C,d) n c)
                         (cochain_cohomology_class (C,d) n c') =
                        cochain_cohomology_class (C,d) n
                         (group_mul (FST(C n)) c c')) /\
            (!a c. a IN ring_carrier r /\ c IN cochain_cocycles (C,d) n
                   ==> SND(cochain_cohomology (C,d) n) a
                         (cochain_cohomology_class (C,d) n c) =
                       cochain_cohomology_class (C,d) n (SND(C n) a c)) /\
            (!c c'. c IN cochain_cocycles (C,d) n /\
                    c' IN cochain_cocycles (C,d) n
                    ==> (cochain_cohomology_class (C,d) n c =
                         cochain_cohomology_class (C,d) n c' <=>
                         group_div (FST(C n)) c c' IN
                         cochain_coboundaries (C,d) n)) /\
            group_id(FST(cochain_cohomology (C,d) n)) =
            cochain_coboundaries (C,d) n /\
            (!c. c IN cochain_cocycles (C,d) n
                 ==> (cochain_cohomology_class (C,d) n c =
                      cochain_coboundaries (C,d) n <=>
                      c IN cochain_coboundaries (C,d) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_CLASS_ALT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_on] o SPEC `n:num` o
              MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST((C:num->X group#(A->X->X)) n))
                        (cochain_cocycles (C,d:num->X->X) n)`;
    `SND((C:num->X group#(A->X->X)) n)`;
    `cochain_coboundaries (C:num->X group#(A->X->X),d:num->X->X) n`]
   QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[cochain_cohomology; module_on; quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; QUOTIENT_GROUP_ID; RIGHT_COSET_EQ;
               RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               group_div; CONJUNCT2 SUBGROUP_GENERATED]);;

let COCHAIN_COHOMOLOGY_REPRESENTATIVE = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n x.
        cochain_complex r K /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> (@c. c IN x) IN cochain_cocycles K n /\
            (@c. c IN x) IN x /\
            cochain_cohomology_class K n (@c. c IN x) = x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`;
    `x:X->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (FST((C:num->X group#(A->X->X)) n))
                        (cochain_cocycles (C,d:num->X->X) n)`;
    `cochain_coboundaries (C:num->X group#(A->X->X),d:num->X->X) n`;
    `x:X->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:X->bool) IN
      group_carrier(FST(cochain_cohomology
       (C:num->X group#(A->X->X),d:num->X->X) n))` THEN
    REWRITE_TAC[cochain_cohomology; module_on; quotient_module; FST];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COCHAIN_COHOMOLOGY_CLASS_ALT]]);;

let TRIVIAL_COCHAIN_COHOMOLOGY = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K
        ==> (trivial_group(FST(cochain_cohomology K n)) <=>
             cochain_cocycles K n SUBSET cochain_coboundaries K n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP COCHAIN_COBOUNDARIES_SUBSET_COCYCLES) THEN
  REWRITE_TAC[cochain_cohomology; module_on; quotient_module; FST] THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class as a map. Taking the class is a module epimorphism from the     *)
(* module on the cocycles of degree n onto the cohomology of degree n. In    *)
(* degree 0, where 0 is the only coboundary, the class of c is {c} and the   *)
(* map is an isomorphism: the cohomology of degree 0 is the module on the    *)
(* cocycles of degree 0, up to c |-> {c}.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) n.
        cochain_complex r K
        ==> module_epimorphism r
             (module_on (FST K n) (cochain_cocycles K n),
              cochain_cohomology K n)
             (cochain_cohomology_class K n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`; `n:num`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_on] o SPEC `n:num` o
              MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  SUBGOAL_THEN
   `cochain_cohomology_class (C:num->X group#(A->X->X),d:num->X->X) n =
    right_coset (subgroup_generated (FST(C n)) (cochain_cocycles (C,d) n))
                (cochain_coboundaries (C,d) n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COCHAIN_COHOMOLOGY_CLASS_ALT]; ALL_TAC] THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_PAIR; module_on; FST; SND] THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN ASM_REWRITE_TAC[]);;

let COCHAIN_COHOMOLOGY_0_CLASS = prove
 (`!(K:(num->X group#(A->X->X))#(num->X->X)) c.
        c IN group_carrier(FST(FST K 0))
        ==> cochain_cohomology_class K 0 c = {c}`,
  SIMP_TAC[cochain_cohomology_class; cochain_coboundaries;
           RIGHT_COSET_TRIVIAL]);;

let CARRIER_COCHAIN_COHOMOLOGY_0 = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)).
        cochain_complex r K
        ==> group_carrier(FST(cochain_cohomology K 0)) =
            {{c} | c IN cochain_cocycles K 0}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:X->bool` THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> (p /\ q <=> p /\ q')`) THEN
  REWRITE_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM] THEN
  SIMP_TAC[COCHAIN_COHOMOLOGY_0_CLASS]);;

let MODULE_ISOMORPHISM_COCHAIN_COHOMOLOGY_CLASS_0 = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)).
        cochain_complex r K
        ==> module_isomorphism r
             (module_on (FST K 0) (cochain_cocycles K 0),
              cochain_cohomology K 0)
             (cochain_cohomology_class K 0)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o
    MATCH_MP MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o SPEC `0` o
    MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `0` o MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[module_on; FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
   (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) MP_TAC)) THEN
  ASM_SIMP_TAC[COCHAIN_COHOMOLOGY_0_CLASS; FST] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms of cochain complexes and the maps they induce on            *)
(* cohomology. A homomorphism f from (C,d) to (C',d') is a family of module  *)
(* homomorphisms f n : C n -> C' n that commute with the differentials. It   *)
(* maps cocycles to cocycles and coboundaries to coboundaries, and so        *)
(* induces a module homomorphism on the cohomology of each degree, which     *)
(* sends the class of c to the class of f n c (COCHAIN_COHOMOLOGY_MAP). The  *)
(* induced map is cochain_cohomology_map (C',d') n f, which sends x to the   *)
(* class of f n (@c. c IN x) and does not name the source complex. It        *)
(* depends on f only through the values of f n on the cocycles               *)
(* (COCHAIN_COHOMOLOGY_MAP_EQ): the identity law asks only that f n is the   *)
(* identity on the cocycles, and homomorphisms that are inverse to each      *)
(* other on the cocycles of degree n induce inverse isomorphisms in degree n *)
(* (MODULE_ISOMORPHISMS_COCHAIN_COHOMOLOGY_MAP).                             *)
(* ------------------------------------------------------------------------- *)

let cochain_homomorphism = new_definition
 `cochain_homomorphism (r:A ring)
        (K:(num->X group#(A->X->X))#(num->X->X),
         K':(num->Y group#(A->Y->Y))#(num->Y->Y)) (f:num->X->Y) <=>
        (!n. module_homomorphism r (FST K n,FST K' n) (f n)) /\
        (!n x. x IN group_carrier(FST(FST K n))
               ==> f (SUC n) (SND K n x) = SND K' n (f n x))`;;

let COCHAIN_HOMOMORPHISM_PAIR = prove
 (`!r (C:num->X group#(A->X->X)) d (C':num->Y group#(A->Y->Y)) d' f.
        cochain_homomorphism r ((C,d),(C',d')) f <=>
        (!n. module_homomorphism r (C n,C' n) (f n)) /\
        (!n x. x IN group_carrier(FST(C n))
               ==> f (SUC n) (d n x) = d' n (f n x))`,
  REWRITE_TAC[cochain_homomorphism]);;

let COCHAIN_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM = prove
 (`!r (C:num->X group#(A->X->X)) d (C':num->Y group#(A->Y->Y)) d' f n.
        cochain_homomorphism r ((C,d),(C',d')) f
        ==> module_homomorphism r (C n,C' n) (f n)`,
  SIMP_TAC[cochain_homomorphism]);;

let COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM = prove
 (`!r (C:num->X group#(A->X->X)) d (C':num->Y group#(A->Y->Y)) d' f n.
        cochain_homomorphism r ((C,d),(C',d')) f
        ==> group_homomorphism (FST(C n),FST(C' n)) (f n)`,
  SMT_TAC[COCHAIN_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM;
            MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let COCHAIN_HOMOMORPHISM_IN_CARRIER = prove
 (`!r (C:num->X group#(A->X->X)) d (C':num->Y group#(A->Y->Y)) d' f n x.
        cochain_homomorphism r ((C,d),(C',d')) f /\
        x IN group_carrier(FST(C n))
        ==> f n x IN group_carrier(FST(C' n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let COCHAIN_HOMOMORPHISM_DIFFERENTIAL = prove
 (`!r (C:num->X group#(A->X->X)) d (C':num->Y group#(A->Y->Y)) d' f n x.
        cochain_homomorphism r ((C,d),(C',d')) f /\
        x IN group_carrier(FST(C n))
        ==> f (SUC n) (d n x) = d' n (f n x)`,
  SIMP_TAC[cochain_homomorphism]);;

let COCHAIN_HOMOMORPHISM_ID = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)).
        cochain_homomorphism r (K,K) (\n x. x)`,
  REWRITE_TAC[cochain_homomorphism; MODULE_HOMOMORPHISM_ID]);;

let COCHAIN_HOMOMORPHISM_COMPOSE = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K'':(num->Z group#(A->Z->Z))#(num->Z->Z)) f g.
        cochain_homomorphism r (K,K') f /\
        cochain_homomorphism r (K',K'') g
        ==> cochain_homomorphism r (K,K'') (\n. g n o f n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`;
    `C'':num->Z group#(A->Z->Z)`; `d'':num->Z->Z`;
    `f:num->X->Y`; `g:num->Y->Z`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[cochain_homomorphism; o_THM] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(C':num->Y group#(A->Y->Y)) n` THEN
    ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_PAIR];
    REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_DIFFERENTIAL;
                COCHAIN_HOMOMORPHISM_IN_CARRIER]]);;

let COCHAIN_HOMOMORPHISM_COCYCLES = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f n c.
        cochain_homomorphism r (K,K') f /\ c IN cochain_cocycles K n
        ==> f n c IN cochain_cocycles K' n`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`; `f:num->X->Y`; `n:num`;
    `c:X`] THEN
  REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`; `f:num->X->Y`; `n:num`;
    `c:X`] COCHAIN_HOMOMORPHISM_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
  ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let COCHAIN_HOMOMORPHISM_COBOUNDARIES = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f n c.
        cochain_homomorphism r (K,K') f /\ c IN cochain_coboundaries K n
        ==> f n c IN cochain_coboundaries K' n`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`; `f:num->X->Y`; `n:num`;
    `c:X`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; IN_SING; group_image; IN_IMAGE] THENL
   [DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    ASM_MESON_TAC[COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `b:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(f:num->X->Y) m b` THEN
    ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_DIFFERENTIAL;
                COCHAIN_HOMOMORPHISM_IN_CARRIER]]);;

let cochain_cohomology_map = new_definition
 `cochain_cohomology_map (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) n
                         (f:num->X->Y) (x:X->bool) =
        cochain_cohomology_class K' n (f n (@c. c IN x))`;;

let COCHAIN_COHOMOLOGY_MAP_PAIR = prove
 (`!(C':num->Y group#(A->Y->Y)) d' n (f:num->X->Y) x.
        cochain_cohomology_map (C',d') n f x =
        cochain_cohomology_class (C',d') n (f n (@c. c IN x))`,
  REWRITE_TAC[cochain_cohomology_map]);;

let COCHAIN_COHOMOLOGY_MAP = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f n.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_homomorphism r (K,K') f
        ==> module_homomorphism r
             (cochain_cohomology K n,cochain_cohomology K' n)
             (cochain_cohomology_map K' n f) /\
            !c. c IN cochain_cocycles K n
                ==> cochain_cohomology_map K' n f
                     (cochain_cohomology_class K n c) =
                    cochain_cohomology_class K' n (f n c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`; `f:num->X->Y`;
    `n:num`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_CLASS_ALT] THEN
  SUBGOAL_THEN
   `cochain_cohomology_map (C':num->Y group#(A->Y->Y),d':num->Y->Y) n
                           (f:num->X->Y) =
    \x. right_coset (subgroup_generated (FST(C' n))
                                        (cochain_cocycles (C',d') n))
                    (cochain_coboundaries (C',d') n)
                    (f n (@c. c IN x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; cochain_cohomology_map;
                COCHAIN_COHOMOLOGY_CLASS_ALT];
    ALL_TAC] THEN
  REWRITE_TAC[cochain_cohomology; module_on] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST((C:num->X group#(A->X->X)) n))
                        (cochain_cocycles (C,d:num->X->X) n)`;
    `SND((C:num->X group#(A->X->X)) n)`;
    `cochain_coboundaries (C:num->X group#(A->X->X),d:num->X->X) n`;
    `subgroup_generated (FST((C':num->Y group#(A->Y->Y)) n))
                        (cochain_cocycles (C',d':num->Y->Y) n)`;
    `SND((C':num->Y group#(A->Y->Y)) n)`;
    `cochain_coboundaries (C':num->Y group#(A->Y->Y),d':num->Y->Y) n`;
    `(f:num->X->Y) n`]
   MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
                 `n:num`] SUBGROUP_COCHAIN_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[module_on]
                  SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated
           (FST((C:num->X group#(A->X->X)) n))
           (cochain_cocycles (C,d:num->X->X) n),
          SND((C:num->X group#(A->X->X)) n))`;
        `(C':num->Y group#(A->Y->Y)) n`;
        `cochain_cocycles (C':num->Y group#(A->Y->Y),d':num->Y->Y) n`;
        `(f:num->X->Y) n`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`r:A ring`; `(C:num->X group#(A->X->X)) n`;
          `(C':num->Y group#(A->Y->Y)) n`;
          `cochain_cocycles (C:num->X group#(A->X->X),d:num->X->X) n`;
          `(f:num->X->Y) n`]
            (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE)) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_PAIR];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[COCHAIN_HOMOMORPHISM_COCYCLES]];
      ASM_MESON_TAC[COCHAIN_HOMOMORPHISM_COBOUNDARIES]];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let COCHAIN_COHOMOLOGY_MAP_EQ = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f g n x.
        cochain_complex r K /\
        (!c. c IN cochain_cocycles K n ==> f n c = g n c) /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> cochain_cohomology_map K' n f x =
            cochain_cohomology_map K' n g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cohomology_map] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[COCHAIN_COHOMOLOGY_REPRESENTATIVE]);;

let COCHAIN_COHOMOLOGY_MAP_ID = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X)) f n x.
        cochain_complex r K /\
        (!c. c IN cochain_cocycles K n ==> f n c = c) /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> cochain_cohomology_map K n f x = x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `cochain_cohomology_map (K:(num->X group#(A->X->X))#(num->X->X)) n
                           (\n x. x) (x:X->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COCHAIN_COHOMOLOGY_MAP_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`] THEN
    ASM_SIMP_TAC[];
    POP_ASSUM MP_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:X` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`;
                 `K:(num->X group#(A->X->X))#(num->X->X)`;
                 `\(n:num) (x:X). x`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[COCHAIN_HOMOMORPHISM_ID] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]));;

let COCHAIN_COHOMOLOGY_MAP_COMPOSE = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K'':(num->Z group#(A->Z->Z))#(num->Z->Z)) f g n x.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_complex r K'' /\
        cochain_homomorphism r (K,K') f /\
        cochain_homomorphism r (K',K'') g /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> cochain_cohomology_map K'' n (\n. g n o f n) x =
            cochain_cohomology_map K'' n g
             (cochain_cohomology_map K' n f x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C:num->X group#(A->X->X)`; `d:num->X->X`;
    `C':num->Y group#(A->Y->Y)`; `d':num->Y->Y`;
    `C'':num->Z group#(A->Z->Z)`; `d'':num->Z->Z`;
    `f:num->X->Y`; `g:num->Y->Z`; `n:num`; `x:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C:num->X group#(A->X->X),d:num->X->X)`;
                 `n:num`] CARRIER_COCHAIN_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:X` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C:num->X group#(A->X->X),d:num->X->X)`;
                 `(C'':num->Z group#(A->Z->Z),d'':num->Z->Z)`;
                 `\n. (g:num->Y->Z) n o (f:num->X->Y) n`; `n:num`]
    COCHAIN_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C':num->Y group#(A->Y->Y),d':num->Y->Y)`;
                 `(C'':num->Z group#(A->Z->Z),d'':num->Z->Z)`;
                 `g:num->Y->Z`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C:num->X group#(A->X->X),d:num->X->X)`;
                 `(C':num->Y group#(A->Y->Y),d':num->Y->Y)`;
                 `f:num->X->Y`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C:num->X group#(A->X->X),d:num->X->X)`;
                 `(C':num->Y group#(A->Y->Y),d':num->Y->Y)`;
                 `(C'':num->Z group#(A->Z->Z),d'':num->Z->Z)`;
                 `f:num->X->Y`; `g:num->Y->Z`]
    COCHAIN_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `(f:num->X->Y) n c IN
    cochain_cocycles (C':num->Y group#(A->Y->Y),d':num->Y->Y) n`
  ASSUME_TAC THENL [ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_COCYCLES]; ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM]);;

let MODULE_ISOMORPHISMS_COCHAIN_COHOMOLOGY_MAP = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f g n.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_homomorphism r (K,K') f /\
        cochain_homomorphism r (K',K) g /\
        (!c. c IN cochain_cocycles K n ==> g n (f n c) = c) /\
        (!c. c IN cochain_cocycles K' n ==> f n (g n c) = c)
        ==> module_isomorphisms r
             (cochain_cohomology K n,cochain_cohomology K' n)
             (cochain_cohomology_map K' n f,cochain_cohomology_map K n g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_isomorphisms] THEN
  ASM_SIMP_TAC[COCHAIN_COHOMOLOGY_MAP] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`;
      `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`;
      `K:(num->X group#(A->X->X))#(num->X->X)`;
      `f:num->X->Y`; `g:num->Y->X`; `n:num`; `x:X->bool`]
     COCHAIN_COHOMOLOGY_MAP_COMPOSE);
    MP_TAC(ISPECL
     [`r:A ring`; `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`;
      `K:(num->X group#(A->X->X))#(num->X->X)`;
      `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`;
      `g:num->Y->X`; `f:num->X->Y`; `n:num`; `y:Y->bool`]
     COCHAIN_COHOMOLOGY_MAP_COMPOSE)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC COCHAIN_COHOMOLOGY_MAP_ID THEN
  EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Linearity of the induced map in the homomorphism of complexes. The zero   *)
(* map induces the zero map, the pointwise sum of two homomorphisms induces  *)
(* the sum of the induced maps, and a scalar multiple of a homomorphism      *)
(* induces the scalar multiple of the induced map.                           *)
(* ------------------------------------------------------------------------- *)

let COCHAIN_COHOMOLOGY_MAP_ZERO = prove
 (`!r (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) n (x:X->bool).
        cochain_complex r K'
        ==> cochain_cohomology_map K' n (\n c. group_id(FST(FST K' n))) x =
            group_id(FST(cochain_cohomology K' n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cohomology_map] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS) THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[module_on; FST; SUBGROUP_GENERATED]);;

let COCHAIN_COHOMOLOGY_MAP_GROUP_MUL = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f g n x.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_homomorphism r (K,K') f /\
        cochain_homomorphism r (K,K') g /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> cochain_cohomology_map K' n
              (\n c. group_mul (FST(FST K' n)) (f n c) (g n c)) x =
            group_mul (FST(cochain_cohomology K' n))
              (cochain_cohomology_map K' n f x)
              (cochain_cohomology_map K' n g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cohomology_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`;
                 `n:num`; `x:X->bool`] COCHAIN_COHOMOLOGY_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c:X = @c. c IN (x:X->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`;
                 `n:num`] MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[module_epimorphism; module_homomorphism;
                  GROUP_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[module_on; FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `cochain_cocycles (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) n
    subgroup_of FST(FST K' n)`
  (fun th -> SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; th]) THENL
   [UNDISCH_TAC
     `cochain_complex r (K':(num->Y group#(A->Y->Y))#(num->Y->Y))` THEN
    SPEC_TAC(`K':(num->Y group#(A->Y->Y))#(num->Y->Y)`,
             `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SUBGROUP_COCHAIN_COCYCLES];
    CONJ_TAC THEN MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`] THEN
    ASM_REWRITE_TAC[]]);;

let COCHAIN_COHOMOLOGY_MAP_SCALAR = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f a n x.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_homomorphism r (K,K') f /\ a IN ring_carrier r /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> cochain_cohomology_map K' n (\n c. SND(FST K' n) a (f n c)) x =
            SND(cochain_cohomology K' n) a
              (cochain_cohomology_map K' n f x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_cohomology_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`;
                 `n:num`; `x:X->bool`] COCHAIN_COHOMOLOGY_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c:X = @c. c IN (x:X->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`;
                 `n:num`] MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[module_on; FST; SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cochain_cocycles (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) n
    subgroup_of FST(FST K' n)`
  (fun th -> SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; th]) THENL
   [UNDISCH_TAC
     `cochain_complex r (K':(num->Y group#(A->Y->Y))#(num->Y->Y))` THEN
    SPEC_TAC(`K':(num->Y group#(A->Y->Y))#(num->Y->Y)`,
             `K':(num->Y group#(A->Y->Y))#(num->Y->Y)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SUBGROUP_COCHAIN_COCYCLES];
    MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `K:(num->X group#(A->X->X))#(num->X->X)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Short exact sequences of cochain complexes. Three complexes C1, C2, C3    *)
(* and homomorphisms of complexes u and v that form a short exact sequence   *)
(* of modules 0 -> C1 n -> C2 n -> C3 n -> 0 in every degree.                *)
(* ------------------------------------------------------------------------- *)

let short_exact_cochain_sequence = new_definition
 `short_exact_cochain_sequence (r:A ring)
        (K1:(num->X group#(A->X->X))#(num->X->X),
         K2:(num->Y group#(A->Y->Y))#(num->Y->Y),
         K3:(num->Z group#(A->Z->Z))#(num->Z->Z))
        (u:num->X->Y,v:num->Y->Z) <=>
        cochain_complex r K1 /\ cochain_complex r K2 /\
        cochain_complex r K3 /\
        cochain_homomorphism r (K1,K2) u /\
        cochain_homomorphism r (K2,K3) v /\
        !n. short_exact_module_sequence r (FST K1 n,FST K2 n,FST K3 n)
                                          (u n,v n)`;;

let SHORT_EXACT_COCHAIN_SEQUENCE_PAIR = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v.
        short_exact_cochain_sequence r ((C1,d1),(C2,d2),(C3,d3)) (u,v) <=>
        cochain_complex r (C1,d1) /\ cochain_complex r (C2,d2) /\
        cochain_complex r (C3,d3) /\
        cochain_homomorphism r ((C1,d1),(C2,d2)) u /\
        cochain_homomorphism r ((C2,d2),(C3,d3)) v /\
        !n. short_exact_module_sequence r (C1 n,C2 n,C3 n) (u n,v n)`,
  REWRITE_TAC[short_exact_cochain_sequence]);;

(* ------------------------------------------------------------------------- *)
(* Lifting through a short exact sequence of complexes C1 -u-> C2 -v-> C3.   *)
(* Coboundaries of C3 lift to coboundaries of C2. A cocycle z of C3 in       *)
(* degree n lifts to an element b of C2 with v b = z, and then d b = u a for *)
(* some a in C1 of degree n + 1; this a is a cocycle, and it is a coboundary *)
(* when z is one. The first three lemmas ask only for the part of the        *)
(* exactness that they use.                                                  *)
(* ------------------------------------------------------------------------- *)

let COCHAIN_COBOUNDARIES_LIFT = prove
 (`!r (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) v n c.
        cochain_homomorphism r (K2,K3) v /\
        (!m. module_epimorphism r (FST K2 m,FST K3 m) (v m)) /\
        c IN cochain_coboundaries K3 n
        ==> ?b. b IN cochain_coboundaries K2 n /\ v n b = c`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`; `v:num->Y->Z`; `n:num`;
    `c:Z`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; IN_SING; group_image; IN_IMAGE] THENL
   [DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `group_id(FST((C2:num->Y group#(A->Y->Y)) 0))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `c':Z` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?b. b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) m)) /\
          (v:num->Y->Z) m b = c'`
    (X_CHOOSE_THEN `b:Y` STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
      REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(d2:num->Y->Y) m b` THEN CONJ_TAC THENL
     [EXISTS_TAC `b:Y` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_DIFFERENTIAL]]]);;

let COCHAIN_CONNECTING_LIFT = prove
 (`!r (C1:num->X group#(A->X->X)) (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v n z.
        cochain_complex r (C2,d2) /\
        cochain_homomorphism r ((C2,d2),(C3,d3)) v /\
        module_epimorphism r (C2 n,C3 n) (v n) /\
        module_exactness r (C1(SUC n),C2(SUC n),C3(SUC n))
                           (u(SUC n),v(SUC n)) /\
        z IN cochain_cocycles (C3,d3) n
        ==> ?a b. a IN group_carrier(FST(C1(SUC n))) /\
                  b IN group_carrier(FST(C2 n)) /\
                  v n b = z /\ u (SUC n) a = d2 n b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_COCHAIN_COCYCLES; MODULE_EPIMORPHISM_SURJECTIVE;
              module_exactness] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
        (v:num->Y->Z) n b = z`
  (X_CHOOSE_THEN `b:Y` STRIP_ASSUME_TAC) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d2:num->Y->Y) n b IN
    group_image (FST((C1:num->X group#(A->X->X)) (SUC n)),
                 FST((C2:num->Y group#(A->Y->Y)) (SUC n)))
                ((u:num->X->Y) (SUC n))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_MESON_TAC[COCHAIN_COMPLEX_DIFFERENTIAL;
                  COCHAIN_HOMOMORPHISM_DIFFERENTIAL];
    REWRITE_TAC[group_image; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let COCHAIN_CONNECTING_LIFT_COCYCLE = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     u n a b.
        cochain_complex r (C1,d1) /\ cochain_complex r (C2,d2) /\
        cochain_homomorphism r ((C1,d1),(C2,d2)) u /\
        module_monomorphism r (C1(SUC(SUC n)),C2(SUC(SUC n)))
                              (u(SUC(SUC n))) /\
        a IN group_carrier(FST(C1(SUC n))) /\
        b IN group_carrier(FST(C2 n)) /\
        u (SUC n) a = d2 n b
        ==> a IN cochain_cocycles (C1,d1) (SUC n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[module_monomorphism; group_monomorphism]) THEN
  REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COCHAIN_COMPLEX_DIFFERENTIAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_id(FST((C2:num->Y group#(A->Y->Y)) (SUC(SUC n))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_DIFFERENTIAL;
                  COCHAIN_COMPLEX_DIFFERENTIAL_DIFFERENTIAL];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]]);;

let COCHAIN_CONNECTING_LIFT_COBOUNDARY = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v n z a b.
        short_exact_cochain_sequence r ((C1,d1),(C2,d2),(C3,d3)) (u,v) /\
        z IN cochain_coboundaries (C3,d3) n /\
        a IN group_carrier(FST(C1(SUC n))) /\
        b IN group_carrier(FST(C2 n)) /\
        v n b = z /\ u (SUC n) a = d2 n b
        ==> a IN cochain_coboundaries (C1,d1) (SUC n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN `m:num` o MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o
    SPEC `m:num`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
    `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
    `v:num->Y->Z`; `n:num`; `z:Z`]
   COCHAIN_COBOUNDARIES_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[short_exact_module_sequence];
    DISCH_THEN(X_CHOOSE_THEN `w:Y` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `w IN cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n`
  MP_TAC THENL
   [ASM_SMT_TAC[COCHAIN_COBOUNDARIES_SUBSET_COCYCLES; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (FST((C1:num->X group#(A->X->X)) n),
                        FST((C2:num->Y group#(A->Y->Y)) n))
                       ((u:num->X->Y) n) /\
    group_homomorphism (FST((C2:num->Y group#(A->Y->Y)) n),
                        FST((C3:num->Z group#(A->Z->Z)) n))
                       ((v:num->Y->Z) n) /\
    group_homomorphism (FST((C2:num->Y group#(A->Y->Y)) n),
                        FST(C2(SUC n)))
                       ((d2:num->Y->Y) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM;
                  COCHAIN_COMPLEX_IMP_GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(z:Z) IN group_carrier(FST((C3:num->Z group#(A->Z->Z)) n))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN group_carrier(FST((C1:num->X group#(A->X->X)) n)) /\
        (u:num->X->Y) n c =
        group_mul (FST((C2:num->Y group#(A->Y->Y)) n)) b
                  (group_inv (FST(C2 n)) w)`
  (X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; group_image; IN_IMAGE] THEN
  EXISTS_TAC `c:X` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `SUC n` o check (fun th ->
    is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 3)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COCHAIN_COMPLEX_DIFFERENTIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `u:num->X->Y`; `n:num`;
    `c:X`] COCHAIN_HOMOMORPHISM_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_ID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The connecting homomorphism of a short exact sequence of complexes        *)
(* C1 -u-> C2 -v-> C3. A cocycle z of C3 in degree n lifts to b in C2 with   *)
(* v b = z, and d b = u a for an a in C1 of degree n + 1;                    *)
(* cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n sends the class of z to  *)
(* the class of a, with z and a taken by the choice operator. It is a module *)
(* homomorphism H^n(C3) -> H^(n+1)(C1), and the class of z goes to the class *)
(* of a for every such pair a, b (COCHAIN_CONNECTING_MAP).                   *)
(* ------------------------------------------------------------------------- *)

let cochain_connecting_map = new_definition
 `cochain_connecting_map
        (K1:(num->X group#(A->X->X))#(num->X->X),
         K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
        (u:num->X->Y,v:num->Y->Z) n (x:Z->bool) =
        cochain_cohomology_class K1 (SUC n)
         (@a. a IN group_carrier(FST(FST K1 (SUC n))) /\
              ?b. b IN group_carrier(FST(FST K2 n)) /\
                  v n b = (@z. z IN x) /\
                  u (SUC n) a = SND K2 n b)`;;

let COCHAIN_CONNECTING_MAP_PAIR = prove
 (`!(C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
    (u:num->X->Y) (v:num->Y->Z) n x.
        cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n x =
        cochain_cohomology_class (C1,d1) (SUC n)
         (@a. a IN group_carrier(FST(C1(SUC n))) /\
              ?b. b IN group_carrier(FST(C2 n)) /\
                  v n b = (@z. z IN x) /\
                  u (SUC n) a = d2 n b)`,
  REWRITE_TAC[cochain_connecting_map]);;

let COCHAIN_CONNECTING_MAP = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v n.
        short_exact_cochain_sequence r ((C1,d1),(C2,d2),(C3,d3)) (u,v)
        ==> module_homomorphism r
             (cochain_cohomology (C3,d3) n,cochain_cohomology (C1,d1) (SUC n))
             (cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n) /\
            !z a b. z IN cochain_cocycles (C3,d3) n /\
                    a IN group_carrier(FST(C1(SUC n))) /\
                    b IN group_carrier(FST(C2 n)) /\
                    v n b = z /\ u (SUC n) a = d2 n b
                    ==> cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n
                         (cochain_cohomology_class (C3,d3) n z) =
                        cochain_cohomology_class (C1,d1) (SUC n) a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_cochain_sequence; cochain_complex; cochain_homomorphism;
    short_exact_module_sequence; module_homomorphism; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE; FORALL_AND_THM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
                 `n:num`] COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
                 `SUC n`] COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
                 `n:num`] SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
                 `n:num`] SUBGROUP_COCHAIN_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
                 `n:num`] SUBMODULE_COCHAIN_COCYCLES) THEN
  ASM_REWRITE_TAC[module_on] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP IN_SUBMODULE_SMUL) THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `!z a b. z IN cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n /\
            a IN group_carrier(FST((C1:num->X group#(A->X->X)) (SUC n))) /\
            b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
            (v:num->Y->Z) n b = z /\
            (u:num->X->Y) (SUC n) a = (d2:num->Y->Y) n b
            ==> a IN cochain_cocycles (C1,d1:num->X->X) (SUC n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COCHAIN_CONNECTING_LIFT_COCYCLE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
      `u:num->X->Y`; `b:Y`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z a b. z IN cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n /\
            a IN group_carrier(FST((C1:num->X group#(A->X->X)) (SUC n))) /\
            b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
            (v:num->Y->Z) n b = z /\
            (u:num->X->Y) (SUC n) a = (d2:num->Y->Y) n b
            ==> cochain_connecting_map ((C1,d1:num->X->X),(C2,d2)) (u,v) n
                  (cochain_cohomology_class (C3,d3) n z) =
                cochain_cohomology_class (C1,d1) (SUC n) a`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:Z`; `a:X`; `b:Y`] THEN
    STRIP_TAC THEN REWRITE_TAC[cochain_connecting_map] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (FST((C3:num->Z group#(A->Z->Z)) n))
                          (cochain_cocycles (C3,d3:num->Z->Z) n)`;
      `cochain_coboundaries (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n`;
      `z:Z`] RIGHT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED;
                 GSYM COCHAIN_COHOMOLOGY_CLASS_ALT] THEN
    ABBREV_TAC
     `z0 = @y. y IN cochain_cohomology_class
                     (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n (z:Z)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `C1:num->X group#(A->X->X)`;
      `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
      `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
      `u:num->X->Y`; `v:num->Y->Z`; `n:num`; `z0:Z`]
     COCHAIN_CONNECTING_LIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC
     `a0 = @a. a IN group_carrier(FST((C1:num->X group#(A->X->X)) (SUC n))) /\
               ?b. b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
                   (v:num->Y->Z) n b = z0 /\
                   (u:num->X->Y) (SUC n) a = (d2:num->Y->Y) n b` THEN
    SUBGOAL_THEN
     `a0 IN group_carrier(FST((C1:num->X group#(A->X->X)) (SUC n))) /\
      ?b. b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
          (v:num->Y->Z) n b = z0 /\
          (u:num->X->Y) (SUC n) a0 = (d2:num->Y->Y) n b`
    MP_TAC THENL
     [EXPAND_TAC "a0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b0:Y` STRIP_ASSUME_TAC))] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC COCHAIN_CONNECTING_LIFT_COBOUNDARY THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
      `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`; `u:num->X->Y`;
      `v:num->Y->Z`;
      `group_mul (FST((C3:num->Z group#(A->Z->Z)) n))
        z0 (group_inv (FST(C3 n)) z)`;
      `group_mul (FST((C2:num->Y group#(A->Y->Y)) n))
        b0 (group_inv (FST(C2 n)) b)`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY
   (ASSUME `cochain_complex r (C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`)] THEN
  REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY
   (ASSUME `cochain_complex r (C1:num->X group#(A->X->X),d1:num->X->X)`)] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!z. z IN cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n
        ==> ?a b. a IN group_carrier(FST((C1:num->X group#(A->X->X))
                                          (SUC n))) /\
                  b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
                  (v:num->Y->Z) n b = z /\
                  (u:num->X->Y) (SUC n) a = (d2:num->Y->Y) n b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COCHAIN_CONNECTING_LIFT THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:Z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `b:Y`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:X` THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `z:Z` THEN DISCH_TAC THEN
    X_GEN_TAC `z':Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z':Z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:Z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `b:Y`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a':X`; `b':Y`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`z':Z`; `a':X`; `b':Y`] th) THEN
      MP_TAC(SPECL [`z:Z`; `a:X`; `b:Y`] th) THEN
      MP_TAC(SPECL
       [`group_mul (FST((C3:num->Z group#(A->Z->Z)) n)) z z'`;
        `group_mul (FST((C1:num->X group#(A->X->X)) (SUC n))) a a'`;
        `group_mul (FST((C2:num->Y group#(A->Y->Y)) n)) b b'`] th)) THEN
    SUBGOAL_THEN
     `group_mul (FST((C3:num->Z group#(A->Z->Z)) n)) z z'
      IN cochain_cocycles (C3,d3:num->Z->Z) n`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    X_GEN_TAC `z:Z` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:Z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `b:Y`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(C1:num->X group#(A->X->X)) (SUC n)`]
      MODULE_SMUL_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `(C2:num->Y group#(A->Y->Y)) n`]
      MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`z:Z`; `a:X`; `b:Y`] th) THEN
      MP_TAC(SPECL
       [`SND((C3:num->Z group#(A->Z->Z)) n) c z`;
        `SND((C1:num->X group#(A->X->X)) (SUC n)) c a`;
        `SND((C2:num->Y group#(A->Y->Y)) n) c b`] th)) THEN
    ASM_SIMP_TAC[]]);;

(* The value of the connecting homomorphism on a class, with all hypotheses  *)
(* in one implication.                                                       *)
let COCHAIN_CONNECTING_MAP_CLASS = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v n z a b.
        short_exact_cochain_sequence r ((C1,d1),(C2,d2),(C3,d3)) (u,v) /\
        z IN cochain_cocycles (C3,d3) n /\
        a IN group_carrier(FST(C1(SUC n))) /\
        b IN group_carrier(FST(C2 n)) /\
        v n b = z /\ u (SUC n) a = d2 n b
        ==> cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n
             (cochain_cohomology_class (C3,d3) n z) =
            cochain_cohomology_class (C1,d1) (SUC n) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP COCHAIN_CONNECTING_MAP) THEN
  DISCH_THEN(MP_TAC o SPECL [`z:Z`; `a:X`; `b:Y`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Naturality of the connecting homomorphism. Homomorphisms f1, f2, f3       *)
(* between the complexes of two short exact sequences that commute with the  *)
(* maps of the sequences give a commuting square of the two connecting       *)
(* homomorphisms and the maps induced by f3 and f1.                          *)
(* ------------------------------------------------------------------------- *)

let NATURALITY_COCHAIN_CONNECTING_MAP = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) u v
     (K1':(num->U group#(A->U->U))#(num->U->U))
     (K2':(num->V group#(A->V->V))#(num->V->V))
     (K3':(num->W group#(A->W->W))#(num->W->W)) u' v' f1 f2 f3 n x.
        short_exact_cochain_sequence r (K1,K2,K3) (u,v) /\
        short_exact_cochain_sequence r (K1',K2',K3') (u',v') /\
        cochain_homomorphism r (K1,K1') f1 /\
        cochain_homomorphism r (K2,K2') f2 /\
        cochain_homomorphism r (K3,K3') f3 /\
        (!n a. a IN group_carrier(FST(FST K1 n))
               ==> f2 n (u n a) = u' n (f1 n a)) /\
        (!n b. b IN group_carrier(FST(FST K2 n))
               ==> f3 n (v n b) = v' n (f2 n b)) /\
        x IN group_carrier(FST(cochain_cohomology K3 n))
        ==> cochain_connecting_map (K1',K2') (u',v') n
             (cochain_cohomology_map K3' n f3 x) =
            cochain_cohomology_map K1' (SUC n) f1
             (cochain_connecting_map (K1,K2) (u,v) n x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`;
    `C1':num->U group#(A->U->U)`; `d1':num->U->U`;
    `C2':num->V group#(A->V->V)`; `d2':num->V->V`;
    `C3':num->W group#(A->W->W)`; `d3':num->W->W`;
    `u':num->U->V`; `v':num->V->W`;
    `f1:num->X->U`; `f2:num->Y->V`; `f3:num->Z->W`; `n:num`;
    `x:Z->bool`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `cochain_complex r (C1:num->X group#(A->X->X),d1:num->X->X) /\
    cochain_complex r (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) /\
    cochain_complex r (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) /\
    cochain_homomorphism r ((C1,d1),(C2,d2)) (u:num->X->Y) /\
    cochain_homomorphism r ((C2,d2),(C3,d3)) (v:num->Y->Z) /\
    (!n. short_exact_module_sequence r (C1 n,C2 n,C3 n) (u n,v n)) /\
    cochain_complex r (C1':num->U group#(A->U->U),d1':num->U->U) /\
    cochain_complex r (C3':num->W group#(A->W->W),d3':num->W->W)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
                 `n:num`] CARRIER_COCHAIN_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:Z` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `C1:num->X group#(A->X->X)`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`; `n:num`; `z:Z`]
   COCHAIN_CONNECTING_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[short_exact_module_sequence];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:X` (X_CHOOSE_THEN `b:Y` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`; `n:num`; `z:Z`; `a:X`; `b:Y`]
   COCHAIN_CONNECTING_MAP_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
    `(C3':num->W group#(A->W->W),d3':num->W->W)`; `f3:num->Z->W`;
    `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:Z` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1:num->X->X) (SUC n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COCHAIN_CONNECTING_LIFT_COCYCLE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
      `u:num->X->Y`; `b:Y`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[short_exact_module_sequence];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`;
    `(C1':num->U group#(A->U->U),d1':num->U->U)`; `f1:num->X->U`;
    `SUC n`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:X` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC COCHAIN_CONNECTING_MAP_CLASS THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `(f2:num->Y->V) n b`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN `(v:num->Y->Z) n b = z` (SUBST_ALL_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_COCYCLES)) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `b:Y`] o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_DIFFERENTIAL) o
     check (free_in `f2:num->Y->V` o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `(u:num->X->Y) (SUC n) a = (d2:num->Y->Y) n b`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The long exact sequence of a short exact sequence of complexes. The       *)
(* sequence                                                                  *)
(*                                                                           *)
(*   ... -> H^n(C1) -> H^n(C2) -> H^n(C3) -> H^(n+1)(C1) -> ...              *)
(*                                                                           *)
(* of the induced maps and the connecting homomorphisms is exact, and        *)
(* H^0(C1) -> H^0(C2) is injective (COCHAIN_COHOMOLOGY_LONG_EXACT_SEQUENCE). *)
(* The pieces are the exactness at H^n(C2), at H^n(C3) and at H^(n+1)(C1),   *)
(* and the injectivity in degree 0, which holds for every homomorphism of    *)
(* complexes that is injective in degree 0.                                  *)
(* ------------------------------------------------------------------------- *)

let COCHAIN_COHOMOLOGY_EXACTNESS_1 = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) u v n.
        short_exact_cochain_sequence r (K1,K2,K3) (u,v)
        ==> module_exactness r
             (cochain_cohomology K1 n,cochain_cohomology K2 n,
              cochain_cohomology K3 n)
             (cochain_cohomology_map K2 n u,cochain_cohomology_map K3 n v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`; `n:num`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_cochain_sequence; cochain_complex; cochain_homomorphism;
    short_exact_module_sequence; module_homomorphism; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE; FORALL_AND_THM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`;
                 `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
                 `u:num->X->Y`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
                 `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
                 `v:num->Y->Z`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  MP_TAC(ISPECL [`r:A ring`; `C2:num->Y group#(A->Y->Y)`;
                 `d2:num->Y->Y`; `n:num`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`;
                 `d3:num->Z->Z`; `n:num`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o
    MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`r:A ring`; `C2:num->Y group#(A->Y->Y)`;
                 `d2:num->Y->Y`; `n:num`] SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
             ONCE_REWRITE_RULE[GSYM PAIR]) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`;
                 `d3:num->Z->Z`; `n:num`] SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
             ONCE_REWRITE_RULE[GSYM PAIR]) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C2:num->Y group#(A->Y->Y)`;
                 `d2:num->Y->Y`; `n:num`] SUBGROUP_COCHAIN_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`;
                 `d3:num->Z->Z`; `n:num`] SUBGROUP_COCHAIN_COCYCLES) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C1:num->X group#(A->X->X),d1:num->X->X)`)) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`)) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:num->X->Y) n a IN
      cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n /\
      a IN group_carrier(FST((C1:num->X group#(A->X->X)) n))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`] THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1) n` THEN
        SIMP_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(u:num->X->Y) n a` THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:Y->bool` THEN X_GEN_TAC `b:Y` THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(v:num->Y->Z) n b IN
    cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n /\
    b IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
    (d2:num->Y->Y) n b =
    group_id(FST(C2 (SUC n)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`] THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `b IN cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n` THEN
      SIMP_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
    `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
    `v:num->Y->Z`; `n:num`; `(v:num->Y->Z) n (b:Y)`]
   COCHAIN_COBOUNDARIES_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:Y` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `w IN cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COCHAIN_COBOUNDARIES_SUBSET_COCYCLES; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN group_carrier(FST((C2:num->Y group#(A->Y->Y)) n)) /\
    (d2:num->Y->Y) n w =
    group_id(FST(C2 (SUC n)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `w IN cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n` THEN
    SIMP_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `group_mul (FST((C2:num->Y group#(A->Y->Y)) n))
     (group_inv (FST(C2 n)) (w:Y)) b` o
   CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
   MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o SPEC `n:num`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:X` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1:num->X->X) n`
  ASSUME_TAC THENL
   [REWRITE_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o SPEC `SUC n`) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV; GROUP_INV_ID;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC
   `cochain_cohomology_class
     (C1:num->X group#(A->X->X),d1:num->X->X) n (a:X)` THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `a:X` THEN
                  ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
               GROUP_MUL_LID; GROUP_INV; GROUP_MUL]);;

let COCHAIN_COHOMOLOGY_EXACTNESS_2 = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) u v n.
        short_exact_cochain_sequence r (K1,K2,K3) (u,v)
        ==> module_exactness r
             (cochain_cohomology K2 n,cochain_cohomology K3 n,
              cochain_cohomology K1 (SUC n))
             (cochain_cohomology_map K3 n v,
              cochain_connecting_map (K1,K2) (u,v) n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`; `n:num`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_cochain_sequence; cochain_complex; cochain_homomorphism;
    short_exact_module_sequence; module_homomorphism; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE; FORALL_AND_THM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  MP_TAC(SPEC `n:num`
         (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                  `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`] COCHAIN_CONNECTING_MAP)) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
                 `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`;
                 `v:num->Y->Z`; `n:num`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                 `d1:num->X->X`; `SUC n`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`;
                 `d3:num->Z->Z`; `n:num`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o
    MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                 `d1:num->X->X`; `SUC n`] SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
             ONCE_REWRITE_RULE[GSYM PAIR]) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C3:num->Z group#(A->Z->Z)`;
                 `d3:num->Z->Z`; `n:num`] SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
             ONCE_REWRITE_RULE[GSYM PAIR]) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`)) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`)) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(v:num->Y->Z) n b IN
      cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `(v:num->Y->Z) n b` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[cochain_cocycles; group_kernel;
      IN_ELIM_THM] o check (fun th -> rand(concl th) =
        `cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n`))
    THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `(v:num->Y->Z) n b`;
                  `group_id(FST((C1:num->X group#(A->X->X)) (SUC n)))`;
                  `b:Y`]
     (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`]
    COCHAIN_CONNECTING_MAP_CLASS)) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_id(FST((C1:num->X group#(A->X->X)) (SUC n)))
      IN cochain_cocycles (C1:num->X group#(A->X->X),d1:num->X->X) (SUC n)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                   `d1:num->X->X`; `SUC n`] SUBGROUP_COCHAIN_COCYCLES) THEN
    ASM_SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:Z->bool` THEN X_GEN_TAC `z:Z` THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`] COCHAIN_CONNECTING_LIFT) THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `z:Z`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:X`; `b:Y`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1:num->X->X)
                        (SUC n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COCHAIN_CONNECTING_LIFT_COCYCLE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
      `u:num->X->Y`; `b:Y`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `z:Z`; `a:X`; `b:Y`]
   (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`]
    COCHAIN_CONNECTING_MAP_CLASS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(d2:num->Y->Y) n b =
    d2 n ((u:num->X->Y) n c)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check
                  (fun th -> lhs(concl th) = `a:X`)) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b' = group_mul (FST((C2:num->Y group#(A->Y->Y)) n))
          b (group_inv (FST(C2 n))
                       ((u:num->X->Y) n c))` THEN
  SUBGOAL_THEN
   `(z:Z) IN group_carrier(FST((C3:num->Z group#(A->Z->Z)) n))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `b' IN cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n /\
    (v:num->Y->Z) n b' = z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b'" THEN
    REWRITE_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV; GROUP_INV_ID;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC
   `cochain_cohomology_class
     (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) n (b':Y)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV];
    EXISTS_TAC `b':Y` THEN ASM_REWRITE_TAC[]]);;

let COCHAIN_COHOMOLOGY_EXACTNESS_3 = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) u v n.
        short_exact_cochain_sequence r (K1,K2,K3) (u,v)
        ==> module_exactness r
             (cochain_cohomology K3 n,cochain_cohomology K1 (SUC n),
              cochain_cohomology K2 (SUC n))
             (cochain_connecting_map (K1,K2) (u,v) n,
              cochain_cohomology_map K2 (SUC n) u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`;
    `u:num->X->Y`; `v:num->Y->Z`; `n:num`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_cochain_sequence; cochain_complex; cochain_homomorphism;
    short_exact_module_sequence; module_homomorphism; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE; FORALL_AND_THM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  MP_TAC(SPEC `n:num`
         (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                  `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`] COCHAIN_CONNECTING_MAP)) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`;
                 `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
                 `u:num->X->Y`; `SUC n`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                 `d1:num->X->X`; `SUC n`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C2:num->Y group#(A->Y->Y)`;
                 `d2:num->Y->Y`; `SUC n`]
    COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o
    MATCH_MP SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE o SPEC `SUC n`) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`)) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C1:num->X group#(A->X->X),d1:num->X->X)`)) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:Z` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`] COCHAIN_CONNECTING_LIFT) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `z:Z`]) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `b:Y`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1:num->X->X)
                          (SUC n) /\
      (d2:num->Y->Y) n b IN
      cochain_coboundaries (C2:num->Y group#(A->Y->Y),d2) (SUC n) /\
      d2 n b IN cochain_cocycles (C2,d2) (SUC n)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC COCHAIN_CONNECTING_LIFT_COCYCLE THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
          `u:num->X->Y`; `b:Y`] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; group_image] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[COCHAIN_COBOUNDARIES_SUBSET_COCYCLES; SUBSET]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `z:Z`; `a:X`; `b:Y`]
     (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`]
    COCHAIN_CONNECTING_MAP_CLASS)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `a:X` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:X->bool` THEN X_GEN_TAC `a:X` THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(a:X) IN group_carrier(FST((C1:num->X group#(A->X->X)) (SUC n)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `a IN cochain_cocycles (C1:num->X group#(A->X->X),d1) (SUC n)` THEN
    SIMP_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:num->X->Y) (SUC n) a IN
    cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) (SUC n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
      [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:Y` STRIP_ASSUME_TAC o
    REWRITE_RULE[COCHAIN_COBOUNDARIES_PAIR; group_image; IN_IMAGE]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(v:num->Y->Z) n b IN
    cochain_cocycles (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n`
  ASSUME_TAC THENL
   [REWRITE_TAC[cochain_cocycles; group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(d3:num->Z->Z) n
       ((v:num->Y->Z) n b) =
      v (SUC n) ((u:num->X->Y) (SUC n) a)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `cochain_cohomology_class
     (C3:num->Z group#(A->Z->Z),d3:num->Z->Z) n ((v:num->Y->Z) n b)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`n:num`;
                  `(v:num->Y->Z) n (b:Y)`;
                  `a:X`; `b:Y`]
     (ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `C3:num->Z group#(A->Z->Z)`;
    `d3:num->Z->Z`; `u:num->X->Y`; `v:num->Y->Z`]
    COCHAIN_CONNECTING_MAP_CLASS)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(v:num->Y->Z) n (b:Y)` THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_MONOMORPHISM_COCHAIN_COHOMOLOGY_MAP_0 = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y)) u.
        cochain_complex r K1 /\ cochain_complex r K2 /\
        cochain_homomorphism r (K1,K2) u /\
        module_monomorphism r (FST K1 0,FST K2 0) (u 0)
        ==> module_monomorphism r
             (cochain_cohomology K1 0,cochain_cohomology K2 0)
             (cochain_cohomology_map K2 0 u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`; `u:num->X->Y`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP COCHAIN_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE; FORALL_AND_THM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`;
                 `(C2:num->Y group#(A->Y->Y),d2:num->Y->Y)`;
                 `u:num->X->Y`; `0`] COCHAIN_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_monomorphism; group_monomorphism] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`;
                 `d1:num->X->X`; `0`] COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `C2:num->Y group#(A->Y->Y)`;
                 `d2:num->Y->Y`; `0`] COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_COCHAIN_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
                     `(C1:num->X group#(A->X->X),d1:num->X->X)`)) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:X` THEN DISCH_TAC THEN
  X_GEN_TAC `a':X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:num->X->Y) 0 a IN
    cochain_cocycles (C2:num->Y group#(A->Y->Y),d2:num->Y->Y) 0 /\
    u 0 a' IN cochain_cocycles (C2,d2) 0 /\
    a IN group_carrier(FST((C1:num->X group#(A->X->X)) 0)) /\
    a' IN group_carrier(FST(C1 0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [cochain_cocycles; group_kernel; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COCHAIN_COBOUNDARIES_PAIR; IN_SING] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[module_monomorphism; group_monomorphism]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]);;

let COCHAIN_COHOMOLOGY_LONG_EXACT_SEQUENCE = prove
 (`!r (K1:(num->X group#(A->X->X))#(num->X->X))
     (K2:(num->Y group#(A->Y->Y))#(num->Y->Y))
     (K3:(num->Z group#(A->Z->Z))#(num->Z->Z)) u v.
        short_exact_cochain_sequence r (K1,K2,K3) (u,v)
        ==> (!n. module_exactness r
                  (cochain_cohomology K1 n,cochain_cohomology K2 n,
                   cochain_cohomology K3 n)
                  (cochain_cohomology_map K2 n u,
                   cochain_cohomology_map K3 n v)) /\
            (!n. module_exactness r
                  (cochain_cohomology K2 n,cochain_cohomology K3 n,
                   cochain_cohomology K1 (SUC n))
                  (cochain_cohomology_map K3 n v,
                   cochain_connecting_map (K1,K2) (u,v) n)) /\
            (!n. module_exactness r
                  (cochain_cohomology K3 n,cochain_cohomology K1 (SUC n),
                   cochain_cohomology K2 (SUC n))
                  (cochain_connecting_map (K1,K2) (u,v) n,
                   cochain_cohomology_map K2 (SUC n) u)) /\
            module_monomorphism r
             (cochain_cohomology K1 0,cochain_cohomology K2 0)
             (cochain_cohomology_map K2 0 u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THENL
   [MATCH_MP_TAC COCHAIN_COHOMOLOGY_EXACTNESS_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COCHAIN_COHOMOLOGY_EXACTNESS_2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COCHAIN_COHOMOLOGY_EXACTNESS_3 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_MONOMORPHISM_COCHAIN_COHOMOLOGY_MAP_0 THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [short_exact_cochain_sequence]) THEN
    SIMP_TAC[short_exact_module_sequence]]);;

(* ------------------------------------------------------------------------- *)
(* Periodic pairs (Neukirch-Schmidt-Wingberg, Cohomology of Number Fields).  *)
(* A periodic pair on an abelian group G is a pair of endomorphisms f, g     *)
(* with f g = g f = 0 (group_periodic_pair G (f,g)); the notion is symmetric *)
(* in f and g. Its homology group_periodic_homology G f g is ker f / im g,   *)
(* whose elements are the cosets of im g by the elements of ker f. On a      *)
(* finite group the homologies ker f / im g and ker g / im f have the same   *)
(* order. A homomorphism that commutes with two periodic pairs induces the   *)
(* homomorphism group_periodic_homology_map of their homologies.             *)
(* ------------------------------------------------------------------------- *)

let group_periodic_pair = new_definition
 `group_periodic_pair (G:A group) (f:A->A,g:A->A) <=>
        abelian_group G /\
        group_homomorphism (G,G) f /\ group_homomorphism (G,G) g /\
        !x. x IN group_carrier G
            ==> f(g x) = group_id G /\ g(f x) = group_id G`;;

let GROUP_PERIODIC_PAIR_SYM = prove
 (`!G (f:A->A) g. group_periodic_pair G (f,g) <=> group_periodic_pair G (g,f)`,
  REWRITE_TAC[group_periodic_pair] THEN MESON_TAC[]);;

let group_periodic_homology = new_definition
 `group_periodic_homology (G:A group) (f:A->A) (g:A->A) =
        quotient_group (subgroup_generated G (group_kernel (G,G) f))
                       (group_image (G,G) g)`;;

(* The basic facts in one theorem: ker f and im g are subgroups, im g is a   *)
(* normal subgroup of ker f, and the carrier, the identity, the products and *)
(* the equality of cosets in ker f / im g.                                   *)
let GROUP_PERIODIC_HOMOLOGY = prove
 (`!G (f:A->A) g.
        group_periodic_pair G (f,g)
        ==> group_kernel (G,G) f subgroup_of G /\
            group_image (G,G) g subgroup_of G /\
            group_image (G,G) g SUBSET group_kernel (G,G) f /\
            group_image (G,G) g normal_subgroup_of
            subgroup_generated G (group_kernel (G,G) f) /\
            group_carrier(group_periodic_homology G f g) =
            {right_coset G (group_image (G,G) g) x | x |
             x IN group_kernel (G,G) f} /\
            group_id(group_periodic_homology G f g) = group_image (G,G) g /\
            (!x y. x IN group_kernel (G,G) f /\ y IN group_kernel (G,G) f
                   ==> group_mul (group_periodic_homology G f g)
                        (right_coset G (group_image (G,G) g) x)
                        (right_coset G (group_image (G,G) g) y) =
                       right_coset G (group_image (G,G) g)
                                   (group_mul G x y)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> (right_coset G (group_image (G,G) g) x =
                        right_coset G (group_image (G,G) g) y <=>
                        group_div G x y IN group_image (G,G) g)) /\
            (!x. x IN group_carrier G
                 ==> (right_coset G (group_image (G,G) g) x =
                      group_image (G,G) g <=>
                      x IN group_image (G,G) g))`,
  REWRITE_TAC[group_periodic_pair] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; SUBGROUP_GROUP_IMAGE] THEN
  SUBGOAL_THEN
   `group_image (G,G) (g:A->A) SUBSET group_kernel (G,G) (f:A->A)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `group_image (G,G) (g:A->A) normal_subgroup_of
    subgroup_generated G (group_kernel (G,G) (f:A->A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ; SUBGROUP_GROUP_IMAGE;
                 SUBGROUP_GROUP_KERNEL; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[group_periodic_homology; QUOTIENT_GROUP;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_KERNEL;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (group_kernel (G,G) (f:A->A))`;
                   `group_image (G,G) (g:A->A)`; `x:A`; `y:A`]
                  QUOTIENT_GROUP_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_KERNEL;
                 RIGHT_COSET_SUBGROUP_GENERATED; QUOTIENT_GROUP;
                 CONJUNCT2 SUBGROUP_GENERATED];
    ASM_SIMP_TAC[RIGHT_COSET_EQ; SUBGROUP_GROUP_IMAGE; group_div];
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBGROUP_GROUP_IMAGE]]);;

let TRIVIAL_GROUP_PERIODIC_HOMOLOGY = prove
 (`!G (f:A->A) g.
        group_periodic_pair G (f,g)
        ==> (trivial_group(group_periodic_homology G f g) <=>
             group_kernel (G,G) f SUBSET group_image (G,G) g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_PERIODIC_HOMOLOGY) THEN
  REWRITE_TAC[group_periodic_homology] THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM SET_TAC[]);;

let CARD_GROUP_PERIODIC_HOMOLOGY_FINITE = prove
 (`!G (f:A->A) g.
        group_periodic_pair G (f,g) /\ FINITE(group_carrier G)
        ==> CARD(group_carrier(group_periodic_homology G f g)) =
            CARD(group_carrier(group_periodic_homology G g f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_periodic_homology] THEN
  ASSUME_TAC(ONCE_REWRITE_RULE[GROUP_PERIODIC_PAIR_SYM]
   (ASSUME `group_periodic_pair G (f:A->A,g)`)) THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->A`; `f:A->A`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  MP_TAC(ISPECL [`G:A group`; `f:A->A`; `g:A->A`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_periodic_pair] o
    check (fun th -> concl th = `group_periodic_pair G (f:A->A,g)`)) THEN
  MP_TAC(ISPECL [`subgroup_generated G (group_kernel (G,G) (g:A->A))`;
                 `group_image (G,G) (f:A->A)`]
                CARD_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`subgroup_generated G (group_kernel (G,G) (f:A->A))`;
                 `group_image (G,G) (g:A->A)`]
                CARD_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `g:A->A`]
    CARD_GROUP_IMAGE_KERNEL) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `f:A->A`]
    CARD_GROUP_IMAGE_KERNEL) THEN
  SUBGOAL_THEN
   `FINITE(group_kernel (G,G) (f:A->A)) /\ FINITE(group_kernel (G,G) (g:A->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier G:A->bool` THEN
    ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_KERNEL;
               ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
  MATCH_MP_TAC(NUM_RING
   `~((n:num) = 0)
    ==> (imf:num) * (kf:num) = n ==> (img:num) * (kg:num) = n ==>
        (a:num) * img = kf ==> (b:num) * imf = kg ==> a = b`) THEN
  ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `group_id G:A` THEN REWRITE_TAC[GROUP_ID]);;

(* A map h that need not be a homomorphism induces a homomorphism of the     *)
(* homologies if it takes ker f into ker f' and im g into im g' and is       *)
(* additive on ker f modulo im g'.                                           *)
let GROUP_PERIODIC_HOMOLOGY_MAP_GEN = prove
 (`!G (f:A->A) g H (f':B->B) g' (h:A->B).
        group_periodic_pair G (f,g) /\ group_periodic_pair H (f',g') /\
        (!x. x IN group_kernel (G,G) f ==> h x IN group_kernel (H,H) f') /\
        (!x y. x IN group_kernel (G,G) f /\ y IN group_kernel (G,G) f
               ==> group_div H (h(group_mul G x y))
                    (group_mul H (h x) (h y)) IN
                   group_image (H,H) g') /\
        (!x. x IN group_image (G,G) g ==> h x IN group_image (H,H) g')
        ==> group_homomorphism
             (group_periodic_homology G f g,group_periodic_homology H f' g')
             (\X. right_coset H (group_image (H,H) g') (h(@x. x IN X))) /\
            !x. x IN group_kernel (G,G) f
                ==> right_coset H (group_image (H,H) g')
                     (h(@y. y IN right_coset G (group_image (G,G) g) x)) =
                    right_coset H (group_image (H,H) g') (h x)`,
  REPEAT GEN_TAC THEN PURE_REWRITE_TAC[group_div] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `f':B->B`; `g':B->B`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  MP_TAC(ISPECL [`G:A group`; `f:A->A`; `g:A->A`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_periodic_pair]) THEN
  SUBGOAL_THEN
   `!x. x IN group_kernel (G,G) (f:A->A)
        ==> right_coset H (group_image (H,H) (g':B->B))
             ((h:A->B)(@y. y IN right_coset G (group_image (G,G) g) x)) =
            right_coset H (group_image (H,H) g') (h x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ABBREV_TAC `y = @y:A. y IN right_coset G (group_image (G,G) g) x` THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN right_coset G (group_image (G,G) (g:A->A)) x`
    ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:A) IN group_carrier G /\
      group_mul G y (group_inv G x) IN group_image (G,G) (g:A->A)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `group_image (G,G) (g:A->A)`; `y:A`; `x:A`]
                    IN_RIGHT_COSET) THEN
      MP_TAC(ISPECL [`G:A group`; `group_image (G,G) (g:A->A)`; `x:A`]
                    RIGHT_COSET) THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `i = group_mul G y (group_inv G (x:A))` THEN
    SUBGOAL_THEN `(y:A) = group_mul G i x /\ i IN group_kernel (G,G) (f:A->A)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "i" THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o
      check (fun th -> concl th = `(y:A) = group_mul G i x`)) THEN
    SUBGOAL_THEN
     `(h:A->B) i IN group_image (H,H) (g':B->B) /\
      h i IN group_carrier H /\ h x IN group_carrier H /\
      h(group_mul G i x) IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `group_kernel (H,H) (f':B->B) SUBSET group_carrier H /\
                    group_mul G i x IN group_kernel (G,G) (f:A->A)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; subgroup_of]; ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul H (h(group_mul G i x)) (group_inv H ((h:A->B) x)) =
      group_mul H (group_mul H (h(group_mul G i x))
                    (group_inv H (group_mul H (h i) (h x)))) (h i)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(h:A->B)(group_mul G i x) IN group_carrier H` THEN
      SPEC_TAC(`(h:A->B)(group_mul G i x)`,`z:B`) THEN
      REPEAT STRIP_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o REWRITE_RULE[subgroup_of] o
      check (fun th -> concl th =
        `group_image (H,H) (g':B->B) subgroup_of H`)) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) x` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_mul G x y IN group_kernel (G,G) (f:A->A)` ASSUME_TAC
  THENL [ASM_SMT_TAC[subgroup_of]; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `(h:A->B) x IN group_carrier H /\ h y IN group_carrier H /\
    h(group_mul G x y) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `group_kernel (H,H) (f':B->B) SUBSET group_carrier H`
    MP_TAC THENL [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let group_periodic_homology_map = new_definition
 `group_periodic_homology_map (H:B group) (g:B->B) (u:A->B) x =
        right_coset H (group_image (H,H) g) (u(@a. a IN x))`;;

let GROUP_PERIODIC_HOMOLOGY_MAP = prove
 (`!G (f:A->A) g H (f':B->B) g' u.
        group_periodic_pair G (f,g) /\ group_periodic_pair H (f',g') /\
        group_homomorphism (G,H) u /\
        (!x. x IN group_carrier G ==> u(f x) = f'(u x) /\ u(g x) = g'(u x))
        ==> group_homomorphism
             (group_periodic_homology G f g,group_periodic_homology H f' g')
             (group_periodic_homology_map H g' u) /\
            !x. x IN group_kernel (G,G) f
                ==> group_periodic_homology_map H g' u
                     (right_coset G (group_image (G,G) g) x) =
                    right_coset H (group_image (H,H) g') (u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_periodic_homology_map H (g':B->B) (u:A->B) =
    \X. right_coset H (group_image (H,H) g') (u(@x. x IN X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; group_periodic_homology_map]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC GROUP_PERIODIC_HOMOLOGY_MAP_GEN THEN
  ASM_REWRITE_TAC[group_div] THEN
  MP_TAC(ISPECL [`H:B group`; `f':B->B`; `g':B->B`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_periodic_pair]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
    FORALL_IN_IMAGE] o check (fun th -> concl th =
      `group_homomorphism (G:A group,H:B group) u`)) THEN
  REWRITE_TAC[group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL] THEN
    EXISTS_TAC `group_id H:B` THEN
    ASM_SMT_TAC[group_homomorphism; GROUP_ID];
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u:A->B) y` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Periodic short exact sequences. A short exact sequence                    *)
(* 0 -> A -u-> B -v-> C -> 0 of abelian groups with periodic pairs (fA,gA),  *)
(* (fB,gB), (fC,gC) on its terms that commute with u and v                   *)
(* (group_periodic_short_exact). For c in ker fC, group_periodic_lift takes  *)
(* a lift b of c and the a with u a = fB b; it lies in ker gA, and another   *)
(* lift changes it by an element of im fA. So group_periodic_connecting_map  *)
(* is a homomorphism from ker fC / im gC to ker gA / im fA.                  *)
(* ------------------------------------------------------------------------- *)

let group_periodic_short_exact = new_definition
 `group_periodic_short_exact (A:A group,B:B group,C:C group) (u:A->B,v:B->C)
                             (fA,gA) (fB,gB) (fC,gC) <=>
        short_exact_sequence (A,B,C) (u,v) /\
        group_periodic_pair A (fA,gA) /\ group_periodic_pair B (fB,gB) /\
        group_periodic_pair C (fC,gC) /\
        (!x. x IN group_carrier A
             ==> u(fA x) = fB(u x) /\ u(gA x) = gB(u x)) /\
        (!y. y IN group_carrier B
             ==> v(fB y) = fC(v y) /\ v(gB y) = gC(v y))`;;

let GROUP_PERIODIC_SHORT_EXACT_SYM = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC) <=>
        group_periodic_short_exact (A,B,C) (u,v) (gA,fA) (gB,fB) (gC,fC)`,
  REWRITE_TAC[group_periodic_short_exact] THEN
  SMT_TAC[GROUP_PERIODIC_PAIR_SYM]);;

let group_periodic_lift = new_definition
 `group_periodic_lift (A:A group,B:B group) (fB:B->B) (u:A->B,v:B->C) c =
        @a. a IN group_carrier A /\
            u a = fB(@b. b IN group_carrier B /\ v b = c)`;;

let GROUP_PERIODIC_LIFT = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC c.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC) /\
        c IN group_kernel (C,C) fC
        ==> group_periodic_lift (A,B) fB (u,v) c IN group_kernel (A,A) gA /\
            (?b. b IN group_carrier B /\ v b = c /\
                 u(group_periodic_lift (A,B) fB (u,v) c) = fB b) /\
            !a b. a IN group_carrier A /\ b IN group_carrier B /\
                  v b = c /\ u a = fB b
                  ==> group_div A a (group_periodic_lift (A,B) fB (u,v) c) IN
                      group_image (A,A) fA`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_periodic_short_exact; SHORT_EXACT_SEQUENCE;
              group_periodic_pair; group_monomorphism; group_epimorphism] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(c:C) IN group_kernel (C,C) fC` THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[group_periodic_lift; group_div] THEN
  ABBREV_TAC `b0 = @b:B. b IN group_carrier B /\ (v:B->C) b = c` THEN
  SUBGOAL_THEN `(b0:B) IN group_carrier B /\ (v:B->C) b0 = c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `(c:C) IN group_carrier C` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]
      THEN ASSUME_TAC th) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_kernel (B,C) (v:B->C)
        ==> ?a. a IN group_carrier A /\ (u:A->B) a = y`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `group_image (A:A group,B:B group) (u:A->B)`)) THEN
    REWRITE_TAC[group_image; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a0 = @a:A. a IN group_carrier A /\ (u:A->B) a = fB(b0:B)` THEN
  SUBGOAL_THEN `(a0:A) IN group_carrier A /\ (u:A->B) a0 = fB(b0:B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `b0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul B b (group_inv B (b0:B))` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_kernel (B:B group,C:C group) (v:B->C)`))
          (concl th))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV];
    DISCH_THEN(X_CHOOSE_THEN `a'':A` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `a'':A` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let group_periodic_connecting_map = new_definition
 `group_periodic_connecting_map (A:A group,B:B group) (fA:A->A) (fB:B->B)
                                (u:A->B,v:B->C) x =
        right_coset A (group_image (A,A) fA)
                    (group_periodic_lift (A,B) fB (u,v) (@c. c IN x))`;;

let GROUP_PERIODIC_CONNECTING_MAP = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> group_homomorphism
             (group_periodic_homology C fC gC,group_periodic_homology A gA fA)
             (group_periodic_connecting_map (A,B) fA fB (u,v)) /\
            !c. c IN group_kernel (C,C) fC
                ==> group_periodic_connecting_map (A,B) fA fB (u,v)
                     (right_coset C (group_image (C,C) gC) c) =
                    right_coset A (group_image (A,A) fA)
                     (group_periodic_lift (A,B) fB (u,v) c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_periodic_connecting_map (A,B) fA fB (u:A->B,v:B->C) =
    \X. right_coset A (group_image (A,A) fA)
         (group_periodic_lift (A,B) fB (u,v) (@x. x IN X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; group_periodic_connecting_map]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC GROUP_PERIODIC_HOMOLOGY_MAP_GEN THEN
  MP_TAC(ISPECL [`A:A group`; `B:B group`; `C:C group`; `u:A->B`; `v:B->C`;
                 `fA:A->A`; `gA:A->A`; `fB:B->B`; `gB:B->B`; `fC:C->C`;
                 `gC:C->C`] GROUP_PERIODIC_LIFT) THEN
  ASM_REWRITE_TAC[group_div] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_periodic_short_exact] o
    check (fun th -> can (term_match []
     `group_periodic_short_exact (A:A group,B:B group,C:C group)
        (u:A->B,v:B->C) (fA,gA) (fB,gB) (fC,gC)`) (concl th))) THEN
  SUBGOAL_THEN `group_periodic_pair A (gA:A->A,fA)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GROUP_PERIODIC_PAIR_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`A:A group`; `gA:A->A`; `fA:A->A`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  MP_TAC(ISPECL [`C:C group`; `fC:C->C`; `gC:C->C`]
                GROUP_PERIODIC_HOMOLOGY) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SHORT_EXACT_SEQUENCE; group_periodic_pair;
    GROUP_MONOMORPHISM; group_epimorphism; group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul C x y IN group_kernel (C,C) (fC:C->C)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun lift ->
      MP_TAC(MATCH_MP lift (ASSUME
        `group_mul C x y IN group_kernel (C,C) (fC:C->C)`)) THEN
      MP_TAC(MATCH_MP lift (ASSUME `(y:C) IN group_kernel (C,C) fC`)) THEN
      MP_TAC(MATCH_MP lift (ASSUME `(x:C) IN group_kernel (C,C) fC`))) o
      check (fun th -> can (find_term (fun t ->
        try fst(dest_const t) = "group_periodic_lift" with _ -> false))
        (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[group_kernel; IN_ELIM_THM])
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `bx:B` STRIP_ASSUME_TAC)
                       (K ALL_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[group_kernel; IN_ELIM_THM])
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `by:B` STRIP_ASSUME_TAC)
                       (K ALL_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[group_kernel; IN_ELIM_THM])
      (MP_TAC o SPECL
     [`group_mul A (group_periodic_lift (A,B) fB (u,v) x)
                   (group_periodic_lift (A,B) fB (u:A->B,v:B->C) y)`;
      `group_mul B bx by:B`] o CONJUNCT2)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `group_inv (A:A group)`)) (concl th) &&
        can (find_term ((=) `group_image (A:A group,A) fA`)) (concl th)))) THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL];
    X_GEN_TAC `x:C` THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':C`
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    SUBGOAL_THEN `?b':B. b' IN group_carrier B /\ (v:B->C) b' = c'`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:C) IN group_kernel (C,C) fC` ASSUME_TAC THENL
     [UNDISCH_TAC `(gC:C->C) c' = x` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun lift ->
      MP_TAC(MATCH_MP lift (ASSUME `(x:C) IN group_kernel (C,C) fC`))) o
      check (fun th -> can (find_term (fun t ->
        try fst(dest_const t) = "group_periodic_lift" with _ -> false))
        (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o REWRITE_RULE[group_kernel; IN_ELIM_THM])
     (MP_TAC o SPECL [`group_id A:A`; `(gB:B->B) b'`] o CONJUNCT2)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV; group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_inv A a':A` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_INV]] THEN
    TRANS_TAC EQ_TRANS
     `group_inv A (group_inv A
        (group_periodic_lift (A,B) fB (u:A->B,v:B->C) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GSYM GROUP_INV_INV) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Periodic pairs as cochain complexes. A periodic pair (f,g) on G is a      *)
(* cochain complex of modules over the integers: C n = zmodule G for every   *)
(* n, with the differential f in even and g in odd degrees. A homomorphism   *)
(* that commutes with two periodic pairs is a homomorphism of these          *)
(* complexes, and a periodic short exact sequence is a short exact sequence  *)
(* of them. In positive degrees the cohomology of the complex is the         *)
(* periodic homology, ker g / im f in odd and ker f / im g in even degrees;  *)
(* the induced maps are those of the periodic pairs, and the connecting      *)
(* homomorphism of the complexes in degree 2 agrees on the homology of C     *)
(* with group_periodic_connecting_map.                                       *)
(* ------------------------------------------------------------------------- *)

let COCHAIN_COMPLEX_GROUP_PERIODIC_PAIR = prove
 (`!G (f:A->A) g.
        group_periodic_pair G (f,g)
        ==> cochain_complex integer_ring
             ((\n. zmodule G),(\n. if EVEN n then f else g))`,
  REWRITE_TAC[group_periodic_pair; COCHAIN_COMPLEX_PAIR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_ZMODULE; MODULE_HOMOMORPHISM_ZMODULE; ZMODULE; EVEN] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `EVEN n` THEN ASM_SIMP_TAC[]]);;

let COCHAIN_HOMOMORPHISM_GROUP_PERIODIC_PAIR = prove
 (`!G H (f:A->A) g (f':B->B) g' u.
        group_homomorphism (G,H) u /\
        (!x. x IN group_carrier G ==> u(f x) = f'(u x) /\ u(g x) = g'(u x))
        ==> cochain_homomorphism integer_ring
             (((\n. zmodule G),(\n. if EVEN n then f else g)),
              ((\n. zmodule H),(\n. if EVEN n then f' else g')))
             (\n. u)`,
  REWRITE_TAC[COCHAIN_HOMOMORPHISM_PAIR; MODULE_HOMOMORPHISM_ZMODULE;
              ZMODULE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_PERIODIC_SHORT_EXACT = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> short_exact_cochain_sequence integer_ring
             (((\n. zmodule A),(\n. if EVEN n then fA else gA)),
              ((\n. zmodule B),(\n. if EVEN n then fB else gB)),
              ((\n. zmodule C),(\n. if EVEN n then fC else gC)))
             ((\n. u),(\n. v))`,
  REWRITE_TAC[group_periodic_short_exact;
              SHORT_EXACT_COCHAIN_SEQUENCE_PAIR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_PERIODIC_PAIR] THEN
  SUBGOAL_THEN
   `group_homomorphism (A,B) (u:A->B) /\ group_homomorphism (B,C) (v:B->C)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SHORT_EXACT_SEQUENCE]) THEN
    SIMP_TAC[group_monomorphism; group_epimorphism];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COCHAIN_HOMOMORPHISM_GROUP_PERIODIC_PAIR THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC COCHAIN_HOMOMORPHISM_GROUP_PERIODIC_PAIR THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[zmodule; SHORT_EXACT_MODULE_SEQUENCE] THEN
    ASM_REWRITE_TAC[GSYM zmodule; MODULE_HOMOMORPHISM_ZMODULE]]);;

let COCHAIN_COHOMOLOGY_GROUP_PERIODIC_PAIR = prove
 (`!G (f:A->A) g n.
        FST(cochain_cohomology
             ((\n. zmodule G),(\n. if EVEN n then f else g)) (SUC n)) =
        if EVEN n then group_periodic_homology G g f
        else group_periodic_homology G f g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cochain_cohomology; module_on; quotient_module;
              cochain_cocycles; cochain_coboundaries;
              group_periodic_homology; ZMODULE; EVEN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let COCHAIN_COHOMOLOGY_MAP_GROUP_PERIODIC_PAIR = prove
 (`!H (f:B->B) g (u:A->B) n.
        cochain_cohomology_map
         ((\n. zmodule H),(\n. if EVEN n then f else g)) (SUC n) (\n. u) =
        group_periodic_homology_map H (if EVEN n then f else g) u`,
  REWRITE_TAC[FUN_EQ_THM; cochain_cohomology_map; cochain_cohomology_class;
              cochain_coboundaries; group_periodic_homology_map; ZMODULE]);;

let COCHAIN_CONNECTING_MAP_GROUP_PERIODIC_SHORT_EXACT = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC x.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC) /\
        x IN group_carrier(group_periodic_homology C fC gC)
        ==> cochain_connecting_map
             (((\n. zmodule A),(\n. if EVEN n then fA else gA)),
              ((\n. zmodule B),(\n. if EVEN n then fB else gB)))
             ((\n. u),(\n. v)) (SUC 1) x =
            group_periodic_connecting_map (A,B) fA fB (u,v) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_PERIODIC_SHORT_EXACT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_periodic_short_exact]) THEN
  MP_TAC(ISPECL [`C:C group`; `fC:C->C`; `gC:C->C`]
    GROUP_PERIODIC_HOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`A:A group`; `B:B group`; `C:C group`; `u:A->B`; `v:B->C`;
                 `fA:A->A`; `gA:A->A`; `fB:B->B`; `gB:B->B`; `fC:C->C`;
                 `gC:C->C`] GROUP_PERIODIC_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:C` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`A:A group`; `B:B group`; `C:C group`; `u:A->B`; `v:B->C`;
                 `fA:A->A`; `gA:A->A`; `fB:B->B`; `gB:B->B`; `fC:C->C`;
                 `gC:C->C`; `c:C`] GROUP_PERIODIC_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`SUC 1`; `c:C`;
    `group_periodic_lift (A,B) (fB:B->B) ((u:A->B),(v:B->C)) c`;
    `b:B`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] COCHAIN_CONNECTING_MAP_CLASS)) THEN
  REWRITE_TAC[cochain_cohomology_class; cochain_cocycles;
              cochain_coboundaries; ZMODULE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `group_periodic_lift (A,B) (fB:B->B) ((u:A->B),(v:B->C)) c IN
    group_kernel (A,A) (gA:A->A)` THEN
  SIMP_TAC[group_kernel; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The exact hexagon (Serre, Local Fields). For a periodic short exact       *)
(* sequence, with H_fg(X) for ker fX / im gX and H_gf(X) for ker gX / im fX, *)
(* the hexagon                                                               *)
(*                                                                           *)
(*      H_fg(A) --> H_fg(B) --> H_fg(C)                                      *)
(*         ^                       |                                         *)
(*         |                       v                                         *)
(*      H_gf(C) <-- H_gf(B) <-- H_gf(A)                                      *)
(*                                                                           *)
(* of the induced maps and the two connecting homomorphisms is exact         *)
(* (GROUP_PERIODIC_HOMOLOGY_HEXAGON): at H_fg(B), H_fg(C) and H_gf(A) by the *)
(* long exact sequence of cohomology of the complexes of the periodic pairs, *)
(* and at the other three places by the same for the swapped pairs. If the   *)
(* homologies of A and C are finite, so are those of B, and                  *)
(*                                                                           *)
(* |H_fg(A)| |H_fg(C)| |H_gf(B)| = |H_fg(B)| |H_gf(A)| |H_gf(C)|.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_PERIODIC_HOMOLOGY_EXACTNESS_1 = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> group_exactness
             (group_periodic_homology A fA gA,group_periodic_homology B fB gB,
              group_periodic_homology C fC gC)
             (group_periodic_homology_map B gB u,
              group_periodic_homology_map C gC v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC 1` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_1 o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_PERIODIC_SHORT_EXACT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_PERIODIC_PAIR;
              COCHAIN_COHOMOLOGY_MAP_GROUP_PERIODIC_PAIR] THEN
  REWRITE_TAC[EVEN; ARITH_EVEN]);;

let GROUP_PERIODIC_HOMOLOGY_EXACTNESS_2 = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> group_exactness
             (group_periodic_homology B fB gB,group_periodic_homology C fC gC,
              group_periodic_homology A gA fA)
             (group_periodic_homology_map C gC v,
              group_periodic_connecting_map (A,B) fA fB (u,v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC 1` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_2 o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_PERIODIC_SHORT_EXACT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_PERIODIC_PAIR;
              COCHAIN_COHOMOLOGY_MAP_GROUP_PERIODIC_PAIR] THEN
  REWRITE_TAC[EVEN; ARITH_EVEN] THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_EXACTNESS_EQ)) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COCHAIN_CONNECTING_MAP_GROUP_PERIODIC_SHORT_EXACT THEN
  ASM_MESON_TAC[]);;

let GROUP_PERIODIC_HOMOLOGY_EXACTNESS_3 = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> group_exactness
             (group_periodic_homology C fC gC,group_periodic_homology A gA fA,
              group_periodic_homology B gB fB)
             (group_periodic_connecting_map (A,B) fA fB (u,v),
              group_periodic_homology_map B fB u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC 1` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_3 o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_PERIODIC_SHORT_EXACT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_PERIODIC_PAIR;
              COCHAIN_COHOMOLOGY_MAP_GROUP_PERIODIC_PAIR] THEN
  REWRITE_TAC[EVEN; ARITH_EVEN] THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_EXACTNESS_EQ)) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COCHAIN_CONNECTING_MAP_GROUP_PERIODIC_SHORT_EXACT THEN
  ASM_MESON_TAC[]);;

let GROUP_PERIODIC_HOMOLOGY_HEXAGON = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC)
        ==> group_exactness
             (group_periodic_homology A fA gA,group_periodic_homology B fB gB,
              group_periodic_homology C fC gC)
             (group_periodic_homology_map B gB u,
              group_periodic_homology_map C gC v) /\
            group_exactness
             (group_periodic_homology B fB gB,group_periodic_homology C fC gC,
              group_periodic_homology A gA fA)
             (group_periodic_homology_map C gC v,
              group_periodic_connecting_map (A,B) fA fB (u,v)) /\
            group_exactness
             (group_periodic_homology C fC gC,group_periodic_homology A gA fA,
              group_periodic_homology B gB fB)
             (group_periodic_connecting_map (A,B) fA fB (u,v),
              group_periodic_homology_map B fB u) /\
            group_exactness
             (group_periodic_homology A gA fA,group_periodic_homology B gB fB,
              group_periodic_homology C gC fC)
             (group_periodic_homology_map B fB u,
              group_periodic_homology_map C fC v) /\
            group_exactness
             (group_periodic_homology B gB fB,group_periodic_homology C gC fC,
              group_periodic_homology A fA gA)
             (group_periodic_homology_map C fC v,
              group_periodic_connecting_map (A,B) gA gB (u,v)) /\
            group_exactness
             (group_periodic_homology C gC fC,group_periodic_homology A fA gA,
              group_periodic_homology B fB gB)
             (group_periodic_connecting_map (A,B) gA gB (u,v),
              group_periodic_homology_map B gB u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    ONCE_REWRITE_RULE[GROUP_PERIODIC_SHORT_EXACT_SYM]) THEN
  ASM_SIMP_TAC[GROUP_PERIODIC_HOMOLOGY_EXACTNESS_1;
               GROUP_PERIODIC_HOMOLOGY_EXACTNESS_2;
               GROUP_PERIODIC_HOMOLOGY_EXACTNESS_3]);;

let CARD_GROUP_PERIODIC_HOMOLOGY_HEXAGON = prove
 (`!A B C (u:A->B) (v:B->C) fA gA fB gB fC gC.
        group_periodic_short_exact (A,B,C) (u,v) (fA,gA) (fB,gB) (fC,gC) /\
        FINITE(group_carrier(group_periodic_homology A fA gA)) /\
        FINITE(group_carrier(group_periodic_homology A gA fA)) /\
        FINITE(group_carrier(group_periodic_homology C fC gC)) /\
        FINITE(group_carrier(group_periodic_homology C gC fC))
        ==> FINITE(group_carrier(group_periodic_homology B fB gB)) /\
            FINITE(group_carrier(group_periodic_homology B gB fB)) /\
            CARD(group_carrier(group_periodic_homology A fA gA)) *
            CARD(group_carrier(group_periodic_homology C fC gC)) *
            CARD(group_carrier(group_periodic_homology B gB fB)) =
            CARD(group_carrier(group_periodic_homology B fB gB)) *
            CARD(group_carrier(group_periodic_homology A gA fA)) *
            CARD(group_carrier(group_periodic_homology C gC fC))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_PERIODIC_HOMOLOGY_HEXAGON) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`group_periodic_homology A (fA:A->A) gA`;
        `group_periodic_homology B (fB:B->B) gB`;
        `group_periodic_homology C (fC:C->C) gC`;
        `group_periodic_homology_map B (gB:B->B) (u:A->B)`;
        `group_periodic_homology_map C (gC:C->C) (v:B->C)`]
       FINITE_GROUP_EXACTNESS);
      MP_TAC(ISPECL
       [`group_periodic_homology A (gA:A->A) fA`;
        `group_periodic_homology B (gB:B->B) fB`;
        `group_periodic_homology C (gC:C->C) fC`;
        `group_periodic_homology_map B (fB:B->B) (u:A->B)`;
        `group_periodic_homology_map C (fC:C->C) (v:B->C)`]
       FINITE_GROUP_EXACTNESS)] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`group_periodic_homology A (fA:A->A) gA`;
      `group_periodic_homology B (fB:B->B) gB`;
      `group_periodic_homology C (fC:C->C) gC`;
      `group_periodic_homology A (gA:A->A) fA`;
      `group_periodic_homology B (gB:B->B) fB`;
      `group_periodic_homology C (gC:C->C) fC`;
      `group_periodic_homology_map B (gB:B->B) (u:A->B)`;
      `group_periodic_homology_map C (gC:C->C) (v:B->C)`;
      `group_periodic_connecting_map (A,B) (fA:A->A) (fB:B->B)
         (u:A->B,v:B->C)`;
      `group_periodic_homology_map B (fB:B->B) (u:A->B)`;
      `group_periodic_homology_map C (fC:C->C) (v:B->C)`;
      `group_periodic_connecting_map (A,B) (gA:A->A) (gB:B->B)
         (u:A->B,v:B->C)`]
     CARD_EXACT_HEXAGON) THEN
    ASM_REWRITE_TAC[]]);;
