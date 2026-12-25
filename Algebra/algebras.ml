(* ========================================================================= *)
(* Algebras over a commutative ring, and tensor products of algebras.        *)
(*                                                                           *)
(* An r-algebra is a ring homomorphism h: r -> s, as in Atiyah-Macdonald,    *)
(* Introduction to Commutative Algebra; there is no type of algebras. Every  *)
(* notion takes the rings and then the structure maps:                       *)
(*                                                                           *)
(*   algebra_homomorphism (r,s,t) (h,k) f  f: s -> t is a ring homomorphism  *)
(*                                         with f o h = k on r: a map of     *)
(*                                         r-algebras from h: r -> s to      *)
(*                                         k: r -> t                         *)
(*   algebra_isomorphism (r,s,t) (h,k) f   such a map that is a ring         *)
(*                                         isomorphism                       *)
(*   isomorphic_algebra (r,s,t) (h,k)      there is an algebra isomorphism   *)
(*   finite_algebra (r,s) h                s is finitely generated as an     *)
(*                                         r-module                          *)
(*   finite_type_algebra (r,s) h           s is generated as a ring by the   *)
(*                                         image of r and a finite set       *)
(*   flat_algebra (r,s) h                  s is a flat r-module              *)
(*   poly_quotient r v ps                  the ring r[X_v]/(ps)              *)
(*   poly_quotient_const r v ps            its structure map from r          *)
(*   poly_quotient_var r v ps i            the class of the variable X_i     *)
(*   poly_quotient_lift (r,w) v ps u x     the map r[X_v]/(ps) -> w over     *)
(*                                         u: r -> w with X_i |-> x i        *)
(*   tensor_ring (r,s,t) (h,k)             the ring s (x)_r t, with the      *)
(*                                         product tensor_ring_mul           *)
(*   tensor_ring_inl (r,s,t) (h,k)         the map s -> s (x)_r t            *)
(*   tensor_ring_inr (r,s,t) (h,k)         the map t -> s (x)_r t            *)
(*   tensor_ring_lift (r,s,t,w) (h,k) (f,g)                                  *)
(*                                         the map [f,g]: s (x)_r t -> w     *)
(*                                         with x (x) y |-> f x * g y        *)
(*   tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)                         *)
(*                                         the map f (x) g from s (x)_r t to *)
(*                                         s' (x)_r t'                       *)
(*                                                                           *)
(* Each of the predicates algebra_homomorphism, algebra_isomorphism,         *)
(* finite_algebra, finite_type_algebra and flat_algebra includes that h is a *)
(* ring homomorphism. The r-module s is algebra_module (r,s) h of            *)
(* Algebra/modules.ml.                                                       *)
(*                                                                           *)
(* Main results: an algebra is of finite type iff it is a quotient of a      *)
(* polynomial ring in finitely many variables                                *)
(* (FINITE_TYPE_ALGEBRA_EQ_QUOTIENT_POLY_RING); presentations                *)
(* poly_quotient r v ps = r[X_v]/(ps); the basis 1, x, ..., x^(n-1) of       *)
(* r[x]/(f) for a monic f of degree n (MODULE_BASIS_POLY_QUOTIENT_MONIC);    *)
(* the tensor product as the coproduct of two algebras                       *)
(* (TENSOR_RING_UNIVERSAL), with the lift tensor_ring_lift of two algebra    *)
(* maps and their tensor product tensor_ring_map; it commutes with           *)
(* quotients, with localization and with presentations; base change is       *)
(* transitive (ISOMORPHIC_ALGEBRA_TENSOR_RING_CANCEL) and preserves finite,  *)
(* finite-type and flat algebras, and flat algebras compose.                 *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/field_modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/flat.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms and isomorphisms of algebras. An algebra homomorphism from  *)
(* h: r -> s to k: r -> t is a ring homomorphism f: s -> t with f o h = k on *)
(* the carrier of r. The definition also asks that h is a ring homomorphism; *)
(* then so is k (ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE), and f is linear *)
(* for the algebra modules. An algebra isomorphism is an algebra             *)
(* homomorphism that is a ring isomorphism (ALGEBRA_ISOMORPHISM); a map that *)
(* inverts it on the carrier of s is an algebra isomorphism back             *)
(* (ALGEBRA_ISOMORPHISM_INVERSE), so being isomorphic as algebras is         *)
(* symmetric (ISOMORPHIC_ALGEBRA_SYM). An algebra map may be changed off the *)
(* carrier of s, so its RESTRICTION to that carrier is again an algebra map, *)
(* and its structure maps may be changed off the carrier of r                *)
(* (ALGEBRA_HOMOMORPHISM_STRUCTURE_EQ). Two algebra maps that agree on a set *)
(* b agree on the subring generated by b and the image of r                  *)
(* (ALGEBRA_HOMOMORPHISMS_EQ_ON_GENERATORS).                                 *)
(* ------------------------------------------------------------------------- *)

let algebra_homomorphism = new_definition
 `algebra_homomorphism (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                       (f:B->C) <=>
        ring_homomorphism(s,t) f /\
        (!a. a IN ring_carrier r ==> f(h a) = k a) /\
        ring_homomorphism(r,s) h`;;

let algebra_isomorphism = new_definition
 `algebra_isomorphism (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (f:B->C) <=>
        ring_isomorphism(s,t) f /\
        (!a. a IN ring_carrier r ==> f(h a) = k a) /\
        ring_homomorphism(r,s) h`;;

let isomorphic_algebra = new_definition
 `isomorphic_algebra (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) <=>
        ?f. algebra_isomorphism (r,s,t) (h,k) f`;;

let ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f ==> ring_homomorphism(s,t) f`,
  SIMP_TAC[algebra_homomorphism]);;

let ALGEBRA_HOMOMORPHISM_IMP_SOURCE_STRUCTURE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[algebra_homomorphism]);;

let ALGEBRA_HOMOMORPHISM_ID = prove
 (`!r s (h:A->B).
        algebra_homomorphism (r,s,s) (h,h) (\x. x) <=>
        ring_homomorphism(r,s) h`,
  REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_ID]);;

let ALGEBRA_HOMOMORPHISM_COMPOSE = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D) f g.
        algebra_homomorphism (r,s,t) (h,k) f /\
        algebra_homomorphism (r,t,u) (k,m) g
        ==> algebra_homomorphism (r,s,u) (h,m) (g o f)`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ASM_SIMP_TAC[o_THM];
    ASM_REWRITE_TAC[]]);;

let ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP = prove
 (`!r s (h:A->B).
        algebra_homomorphism (r,r,s) ((\x. x),h) h <=>
        ring_homomorphism(r,s) h`,
  REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_ID]);;

let ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,t) k) f`,
  REWRITE_TAC[algebra_homomorphism; ring_homomorphism; algebra_module;
              module_homomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_isomorphism (r,s,t) (h,k) f
        ==> algebra_homomorphism (r,s,t) (h,k) f`,
  SIMP_TAC[algebra_isomorphism; algebra_homomorphism;
           RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ALGEBRA_ISOMORPHISM_IMP_RING_ISOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_isomorphism (r,s,t) (h,k) f ==> ring_isomorphism(s,t) f`,
  SIMP_TAC[algebra_isomorphism]);;

let ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_isomorphism (r,s,t) (h,k) f
        ==> module_isomorphism r
             (algebra_module (r,s) h,algebra_module (r,t) k) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_isomorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_ALGEBRA_MODULE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_isomorphism; RING_ISOMORPHISM]) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM; algebra_module;
                    RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[]]);;

let ALGEBRA_ISOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_isomorphism (r,s,t) (h,k) f <=>
        algebra_homomorphism (r,s,t) (h,k) f /\ ring_isomorphism(s,t) f`,
  REWRITE_TAC[algebra_isomorphism; algebra_homomorphism] THEN
  MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ALGEBRA_ISOMORPHISM_COMPOSE = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D) f g.
        algebra_isomorphism (r,s,t) (h,k) f /\
        algebra_isomorphism (r,t,u) (k,m) g
        ==> algebra_isomorphism (r,s,u) (h,m) (g o f)`,
  REWRITE_TAC[algebra_isomorphism; o_THM] THEN
  MESON_TAC[RING_ISOMORPHISM_COMPOSE]);;

let ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f ==> ring_homomorphism(r,t) k`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(f:B->C) o (h:A->B)` THEN
  ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]);;

let ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f
        ==> ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
            ring_homomorphism(s,t) f`,
  MESON_TAC[ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISM;
            ALGEBRA_HOMOMORPHISM_IMP_SOURCE_STRUCTURE;
            ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE]);;

let ALGEBRA_ISOMORPHISM_INVERSE = prove
 (`!r s t (h:A->B) (k:A->C) f g.
        algebra_isomorphism (r,s,t) (h,k) f /\
        (!x. x IN ring_carrier s ==> g(f x) = x)
        ==> algebra_isomorphism (r,t,s) (k,h) g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE o
    MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_isomorphism]) THEN
  ASM_REWRITE_TAC[algebra_isomorphism] THEN
  ASM_MESON_TAC[RING_ISOMORPHISM_INVERSE; RING_HOMOMORPHISM_IN_CARRIER]);;

let ISOMORPHIC_ALGEBRA_REFL = prove
 (`!r s (h:A->B).
        isomorphic_algebra (r,s,s) (h,h) <=> ring_homomorphism(r,s) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  EQ_TAC THENL [STRIP_TAC; DISCH_TAC] THEN
  EXISTS_TAC `\x:B. x` THEN ASM_REWRITE_TAC[RING_ISOMORPHISM_ID]);;

let ISOMORPHIC_ALGEBRA_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k) <=> isomorphic_algebra (r,t,s) (k,h)`,
  let lemma = prove
   (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k) ==> isomorphic_algebra (r,t,s) (k,h)`,
    REWRITE_TAC[isomorphic_algebra] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP ALGEBRA_ISOMORPHISM_IMP_RING_ISOMORPHISM) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    ASM_MESON_TAC[ALGEBRA_ISOMORPHISM_INVERSE]) in
  REPEAT GEN_TAC THEN EQ_TAC THEN MATCH_ACCEPT_TAC lemma);;

let ISOMORPHIC_ALGEBRA_TRANS = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D).
        isomorphic_algebra (r,s,t) (h,k) /\ isomorphic_algebra (r,t,u) (k,m)
        ==> isomorphic_algebra (r,s,u) (h,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `f:B->C`) (X_CHOOSE_TAC `g:C->D`)) THEN
  EXISTS_TAC `(g:C->D) o (f:B->C)` THEN
  ASM_SMT_TAC[RING_ISOMORPHISM_COMPOSE; o_THM]);;

let ISOMORPHIC_ALGEBRA_IMP_ISOMORPHIC_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k) ==> s isomorphic_ring t`,
  REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; isomorphic_ring] THEN
  MESON_TAC[]);;

let ALGEBRA_HOMOMORPHISM_EQ = prove
 (`!r s t (h:A->B) (k:A->C) f f'.
        algebra_homomorphism (r,s,t) (h,k) f /\
        (!x. x IN ring_carrier s ==> f' x = f x)
        ==> algebra_homomorphism (r,s,t) (h,k) f'`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `f:B->C` THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_REWRITE_TAC[]]);;

let ALGEBRA_HOMOMORPHISM_STRUCTURE_EQ = prove
 (`!r s t (h:A->B) (k:A->C) h' k' f.
        algebra_homomorphism (r,s,t) (h,k) f /\
        (!a. a IN ring_carrier r ==> h' a = h a) /\
        (!a. a IN ring_carrier r ==> k' a = k a)
        ==> algebra_homomorphism (r,s,t) (h',k') f`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_EQ]);;

let ALGEBRA_HOMOMORPHISM_RESTRICTION = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_homomorphism (r,s,t) (h,k) f
        ==> algebra_homomorphism (r,s,t) (h,k)
          (RESTRICTION (ring_carrier s) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->C` THEN ASM_SIMP_TAC[RESTRICTION]);;

let ALGEBRA_HOMOMORPHISMS_EQ_ON_GENERATORS = prove
 (`!r s t (h:A->B) (k:A->C) b f g.
        algebra_homomorphism (r,s,t) (h,k) f /\
        algebra_homomorphism (r,s,t) (h,k) g /\
        (!x. x IN ring_carrier s /\ x IN b ==> f x = g x)
        ==> !x. x IN ring_carrier
                      (subring_generated s
                        (IMAGE h (ring_carrier r) UNION b))
                ==> f x = g x`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `t:C ring` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras (finitely generated as modules) and algebras of finite    *)
(* type (generated as rings by the image of r and a finite set). A finite    *)
(* algebra is of finite type. Both notions are transitive; if t is finite,   *)
(* or of finite type, over r through s, it is so over s; both pass to        *)
(* epimorphic images, so to quotients, and hold for a ring epimorphism       *)
(* r -> s. Both depend on the structure map only through its values on the   *)
(* carrier of r, and both are invariant under isomorphism of algebras.       *)
(* ------------------------------------------------------------------------- *)

let finite_algebra = new_definition
 `finite_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h)`;;

let finite_type_algebra = new_definition
 `finite_type_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        ?b. FINITE b /\ b SUBSET ring_carrier s /\
            subring_generated s (IMAGE h (ring_carrier r) UNION b) = s`;;

let FINITE_ALGEBRA_IMP_RING_HOMOMORPHISM = prove
 (`!r s (h:A->B). finite_algebra (r,s) h ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[finite_algebra]);;

let FINITE_ALGEBRA_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r s (h:A->B).
        finite_algebra (r,s) h
        ==> finitely_generated_module r (algebra_module (r,s) h)`,
  SIMP_TAC[finite_algebra]);;

let FINITE_TYPE_ALGEBRA_IMP_RING_HOMOMORPHISM = prove
 (`!r s (h:A->B). finite_type_algebra (r,s) h ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[finite_type_algebra]);;

let FINITE_IMP_FINITE_TYPE_ALGEBRA = prove
 (`!r s (h:A->B). finite_algebra (r,s) h ==> finite_type_algebra (r,s) h`,
  REWRITE_TAC[finite_algebra; finite_type_algebra] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_EQ; GSYM SUBSET_ANTISYM_EQ;
                  RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED]);;

let FINITE_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        finite_algebra (r,s) h /\ finite_algebra (s,t) k
        ==> finite_algebra (r,t) (k o h)`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `algebra_module (s:B ring,t:C ring) (k:B->C)`]
                FINITELY_GENERATED_MODULE_RESTRICT_SCALARS) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[restrict_scalars; algebra_module; o_THM]);;

let FINITE_ALGEBRA_INTERMEDIATE = prove
 (`!r s t (h:A->B) (k:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\
        finite_algebra (r,t) (k o h)
        ==> finite_algebra (s,t) k`,
  REWRITE_TAC[finite_algebra; algebra_module; finitely_generated_module;
              o_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `s':C->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULE_SPAN_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `algebra_module (s:B ring,t:C ring) k`;
                   `s':C->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    REWRITE_TAC[algebra_module; submodule] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC(SET_RULE
                 `(s:C->bool) SUBSET t ==> (g:C->bool) INTER s SUBSET t`) THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]]);;

let FINITE_TYPE_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        finite_type_algebra (r,s) h /\ finite_type_algebra (s,t) k
        ==> finite_type_algebra (r,t) (k o h)`,
  REWRITE_TAC[finite_type_algebra] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (k:B->C) b UNION c` THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier s /\
    IMAGE (k:B->C) (ring_carrier s) SUBSET ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; UNION_SUBSET] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `k:B->C`;
                 `IMAGE (h:A->B) (ring_carrier r) UNION b`]
                SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[UNION_SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[IMAGE_o; GSYM UNION_ASSOC; GSYM IMAGE_UNION] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_UNION_LEFT] THEN
  ASM_REWRITE_TAC[]);;

let FINITE_TYPE_ALGEBRA_INTERMEDIATE = prove
 (`!r s t (h:A->B) (k:B->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\
        finite_type_algebra (r,t) (k o h)
        ==> finite_type_algebra (s,t) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:C->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN REWRITE_TAC[IMAGE_o] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM SET_TAC[]);;

let FINITE_ALGEBRA_EPIMORPHIC_IMAGE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        finite_algebra (r,s) h /\
        algebra_homomorphism (r,s,t) (h,k) f /\ ring_epimorphism(s,t) f
        ==> finite_algebra (r,t) k`,
  REWRITE_TAC[finite_algebra] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) (k:A->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,s:B ring) h`; `f:B->C`] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[ring_epimorphism]) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]]);;

let FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        finite_type_algebra (r,s) h /\
        algebra_homomorphism (r,s,t) (h,k) f /\ ring_epimorphism(s,t) f
        ==> finite_type_algebra (r,t) k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE
     (CONJUNCT1(CONJUNCT2 th))) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[finite_type_algebra; algebra_homomorphism;
                  ring_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (f:B->C) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  SUBGOAL_THEN
   `IMAGE (k:A->C) (ring_carrier r) UNION IMAGE (f:B->C) b =
    IMAGE f (IMAGE (h:A->B) (ring_carrier r) UNION b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `f:B->C`;
                 `IMAGE (h:A->B) (ring_carrier r) UNION b`]
                SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let FINITE_ALGEBRA_EQ = prove
 (`!r s (h:A->B) h'.
        finite_algebra (r,s) h /\ (!x. x IN ring_carrier r ==> h' x = h x)
        ==> finite_algebra (r,s) h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `\x:B. x`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ALGEBRA_IMP_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[algebra_homomorphism; RING_EPIMORPHISM_ID;
               RING_HOMOMORPHISM_ID]);;

let FINITE_TYPE_ALGEBRA_EQ = prove
 (`!r s (h:A->B) h'.
        finite_type_algebra (r,s) h /\
        (!x. x IN ring_carrier r ==> h' x = h x)
        ==> finite_type_algebra (r,s) h'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `\x:B. x`] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITE_TYPE_ALGEBRA_IMP_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[algebra_homomorphism; RING_EPIMORPHISM_ID;
               RING_HOMOMORPHISM_ID]);;

let FINITE_ALGEBRA_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        finite_algebra (r,s) h /\ ring_ideal s j
        ==> finite_algebra (r,quotient_ring s j) (ring_coset s j o h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_algebra]) THEN
  MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `ring_coset s (j:B->bool)`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; algebra_homomorphism; o_THM;
               RING_HOMOMORPHISM_RING_COSET]);;

let FINITE_TYPE_ALGEBRA_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        finite_type_algebra (r,s) h /\ ring_ideal s j
        ==> finite_type_algebra (r,quotient_ring s j) (ring_coset s j o h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_type_algebra]) THEN
  MATCH_MP_TAC FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `ring_coset s (j:B->bool)`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; algebra_homomorphism; o_THM;
               RING_HOMOMORPHISM_RING_COSET]);;

let FINITE_ALGEBRA_EPIMORPHISM = prove
 (`!r s (h:A->B). ring_epimorphism(r,s) h ==> finite_algebra (r,s) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  ASM_REWRITE_TAC[finite_algebra; finitely_generated_module; algebra_module;
                  RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `{ring_1 s:B}` THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; RING_1] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group s:B group`;
                 `\a x. ring_mul s ((h:A->B) a) x`; `ring_1 s:B`]
                MODULE_SPAN_SING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_MESON_TAC[RING_MUL_RID]);;

let FINITE_TYPE_ALGEBRA_EPIMORPHISM = prove
 (`!r s (h:A->B). ring_epimorphism(r,s) h ==> finite_type_algebra (r,s) h`,
  SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; FINITE_IMP_FINITE_TYPE_ALGEBRA]);;

let FINITE_ALGEBRA_ID = prove
 (`!r:A ring. finite_algebra (r,r) (\x. x)`,
  SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; RING_EPIMORPHISM_ID]);;

let FINITE_TYPE_ALGEBRA_ID = prove
 (`!r:A ring. finite_type_algebra (r,r) (\x. x)`,
  SIMP_TAC[FINITE_TYPE_ALGEBRA_EPIMORPHISM; RING_EPIMORPHISM_ID]);;

let ISOMORPHIC_ALGEBRA_FINITENESS = prove
 (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k)
        ==> (finite_algebra (r,s) h <=> finite_algebra (r,t) k)`,
  REWRITE_TAC[isomorphic_algebra; finite_algebra] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_SOURCE_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_FINITE_GENERATION THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `f:B->C` THEN
  MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let ISOMORPHIC_ALGEBRA_FINITE_TYPE = prove
 (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k)
        ==> (finite_type_algebra (r,s) h <=> finite_type_algebra (r,t) k)`,
  let lemma = prove
   (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k) /\ finite_type_algebra (r,s) h
        ==> finite_type_algebra (r,t) k`,
    REWRITE_TAC[isomorphic_algebra; ALGEBRA_ISOMORPHISM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `f:B->C`] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM]) in
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC lemma THEN MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`];
    MATCH_MP_TAC(INST_TYPE [`:C`,`:B`; `:B`,`:C`] lemma) THEN
    MAP_EVERY EXISTS_TAC [`t:C ring`; `k:A->C`]] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_ALGEBRA_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras as spans. An algebra is finite iff its ring is the span,  *)
(* ring_span of Library/fieldtheory.ml, of a finite set. For the subring     *)
(* generated by a set t, the homomorphism condition says that the image of r *)
(* lies in it. A product of finitely many finite algebras is finite.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_RING_SPAN = prove
 (`!r s (h:A->B).
        finite_algebra (r,s) h <=>
        ring_homomorphism(r,s) h /\
        ?b. FINITE b /\ b SUBSET ring_carrier s /\
            ring_span (r,s) h b = ring_carrier s`,
  REWRITE_TAC[finite_algebra] THEN
  MESON_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN]);;

let FINITE_ALGEBRA_SUBRING_GENERATED = prove
 (`!r s (h:A->B) t.
        finite_algebra (r,subring_generated s t) h <=>
        ring_homomorphism(r,s) h /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier(subring_generated s t) /\
        finitely_generated_module r
         (algebra_module (r,subring_generated s t) h)`,
  REWRITE_TAC[finite_algebra; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
              CONJ_ASSOC]);;

let FINITE_ALGEBRA_PRODUCT_RING = prove
 (`!k s (a:K->B ring) (h:K->A->B).
        FINITE s /\ (!i. i IN s ==> finite_algebra (k,a i) (h i))
        ==> finite_algebra (k,product_ring s a)
                           (\c. RESTRICTION s (\i. h i c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_algebra] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; ETA_AX; FINITE_ALGEBRA_IMP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_module (k,product_ring s (a:K->B ring))
                   (\c:A. RESTRICTION s (\i. (h:K->A->B) i c)) =
    sum_module s (\i. algebra_module (k,a i) (h i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    REWRITE_TAC[algebra_module; product_module; PAIR_EQ;
                RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; PRODUCT_RING; RESTRICTION] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    MATCH_MP_TAC FINITELY_GENERATED_SUM_MODULE THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FINITE_ALGEBRA_IMP_RING_HOMOMORPHISM;
                 FINITE_ALGEBRA_IMP_FINITELY_GENERATED_MODULE]]);;

(* A Nakayama corollary. If f: s -> t is a homomorphism of r-algebras, t is  *)
(* finite over r, a is in the Jacobson radical of r and every element of t   *)
(* is f(y) + a z, then f is surjective: its image is an r-submodule of t, to *)
(* which MODULE_NAKAYAMA_JACOBSON of Algebra/modules.ml applies.             *)
let FINITE_ALGEBRA_NAKAYAMA_SURJECTIVE = prove
 (`!(r:A ring) (s:B ring) (t:C ring) i j f a.
        ring_homomorphism(r,s) i /\ finite_algebra(r,t) j /\
        ring_homomorphism(s,t) f /\
        (!x. x IN ring_carrier r ==> f(i x) = j x) /\
        a IN jacobson_radical r /\
        (!x. x IN ring_carrier t
             ==> ?y z. y IN ring_carrier s /\ z IN ring_carrier t /\
                       x = ring_add t (f y) (ring_mul t (j a) z))
        ==> IMAGE f (ring_carrier s) = ring_carrier t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module(r:A ring,t:C ring) j`;
    `group_carrier(FST(algebra_module(r:A ring,t:C ring) j))`;
    `IMAGE (f:B->C) (ring_carrier s)`; `a:A`]
   (MODULE_VAR_RULE MODULE_NAKAYAMA_JACOBSON)) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; MODULE_ALGEBRA_MODULE;
               SUBMODULE_CARRIER_GEN] THEN
  REWRITE_TAC[ALGEBRA_MODULE; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `algebra_module(r:A ring,s:B ring) i`;
      `algebra_module(r:A ring,t:C ring) j`; `f:B->C`]
     SUBMODULE_GROUP_IMAGE_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; algebra_homomorphism; group_image;
                 ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM; ALGEBRA_MODULE];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Field extensions as algebras. In the terms of Library/fieldtheory.ml a    *)
(* finite extension is a finite algebra between fields, and an algebra of    *)
(* finite type between fields is a finitely generated extension. The members *)
(* of ring_homomorphism_extensions (k,l,m) (h,g) are the algebra             *)
(* homomorphisms from h to g that are EXTENSIONAL on the carrier of l.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_EQ_FINITE_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h <=>
        field k /\ field l /\ finite_algebra (k,l) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_extension; field_extension; FINITE_ALGEBRA_RING_SPAN] THEN
  MESON_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING;
            RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let FINITE_TYPE_ALGEBRA_IMP_FINITELY_GENERATED_EXTENSION = prove
 (`!(k:A ring) (l:B ring) h.
        field k /\ field l /\ finite_type_algebra (k,l) h
        ==> finitely_generated_extension (k,l) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_type_algebra; finitely_generated_extension;
              field_extension] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
               FIELD_IMP_NONTRIVIAL_RING] THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED]);;

let IN_RING_HOMOMORPHISM_EXTENSIONS_ALGEBRA_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (m:C ring) h g f.
        ring_homomorphism(k,l) h
        ==> (f IN ring_homomorphism_extensions (k,l,m) (h,g) <=>
             f IN EXTENSIONAL (ring_carrier l) /\
             algebra_homomorphism (k,l,m) (h,g) f)`,
  SIMP_TAC[ring_homomorphism_extensions; algebra_homomorphism;
           IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings as algebras. The map poly_extend out of r[X_v] is an     *)
(* algebra homomorphism. A polynomial ring in finitely many variables is of  *)
(* finite type, and an r-algebra is of finite type iff it is an epimorphic   *)
(* image of such a polynomial ring, compatibly with the structure maps, iff  *)
(* it is isomorphic as an r-algebra to a quotient of one. So, by the Hilbert *)
(* basis theorem, an algebra of finite type over a Noetherian ring is        *)
(* Noetherian. The localization of r at the powers of an element x is of     *)
(* finite type: it is generated by 1/x.                                      *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_POLY_EXTEND = prove
 (`!r w (v:V->bool) (u:A->D) x.
        ring_homomorphism(r,w) u /\ (!i. i IN v ==> x i IN ring_carrier w)
        ==> algebra_homomorphism (r,poly_ring r v,w) (poly_const r,u)
                                 (poly_extend (r,w) u x)`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_POLY_EXTEND;
           POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST]);;

let FINITE_TYPE_ALGEBRA_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        FINITE s ==> finite_type_algebra (r,poly_ring r s) (poly_const r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_type_algebra; RING_HOMOMORPHISM_POLY_CONST] THEN
  EXISTS_TAC `IMAGE (poly_var (r:A ring)) (s:V->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE; POLY_VAR] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN ONCE_REWRITE_TAC[UNION_COMM] THEN
  MP_TAC(ISPECL [`poly_const(r:A ring):A->(V->num)->A`; `r:A ring`;
                 `poly_ring (r:A ring) (s:V->bool)`; `s:V->bool`;
                 `poly_var(r:A ring):V->(V->num)->A`] IMAGE_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:(V->num)->A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  REWRITE_TAC[POLY_EXTEND_ID]);;

let FINITE_TYPE_ALGEBRA_EQ_POLY_EPIMORPHISM = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h <=>
        ?n f. ring_epimorphism(poly_ring r (1..n),s) f /\
              !c. c IN ring_carrier r ==> f(poly_const r c) = h c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->B` (ASSUME_TAC o CONJUNCT2)) THEN
    SUBGOAL_THEN
     `!i. i IN 1..CARD(b:B->bool) ==> (g:num->B) i IN ring_carrier s`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(b:B->bool)`;
      `poly_extend (r:A ring,s:B ring) (h:A->B) (g:num->B)`] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; ring_epimorphism;
                 RING_HOMOMORPHISM_POLY_EXTEND; IMAGE_POLY_EXTEND] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [SYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `f:((num->num)->A)->B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(f:((num->num)->A)->B) o poly_const r` THEN
      ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (\i. (f:((num->num)->A)->B) (poly_var r i)) (1..n)` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier r) UNION
      IMAGE (\i. (f:((num->num)->A)->B) (poly_var r i)) (1..n) =
      IMAGE f ({poly_const r c | c | c IN ring_carrier r} UNION
               {poly_var r x | x IN 1..n})`
    SUBST1_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; IMAGE_UNION; GSYM IMAGE_o; o_DEF] THEN
      BINOP_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (1..n)`; `s:B ring`;
                   `f:((num->num)->A)->B`;
                   `{poly_const r c | c | c IN ring_carrier r} UNION
                    {poly_var (r:A ring) x | x IN 1..n}`]
                  SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[POLY_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_GSPEC; POLY_CONST;
                  POLY_VAR] THEN
      SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let FINITE_TYPE_ALGEBRA_EQ_QUOTIENT_POLY_RING = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h <=>
        ?n j. ring_ideal (poly_ring r (1..n)) j /\
              isomorphic_algebra
               (r,quotient_ring (poly_ring r (1..n)) j,s)
               (ring_coset (poly_ring r (1..n)) j o poly_const r,h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FINITE_TYPE_ALGEBRA_EQ_POLY_EPIMORPHISM] THEN
  REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; LEFT_IMP_EXISTS_THM;
              o_THM] THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `f:((num->num)->A)->B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP RING_ISOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `ring_kernel (poly_ring (r:A ring) (1..n),s:B ring) f`] THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    EXISTS_TAC `ring_quotient_lift (poly_ring r (1..n))
         (ring_kernel (poly_ring (r:A ring) (1..n),s:B ring) f) f` THEN
    ASM_SIMP_TAC[POLY_CONST] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_RING_COSET;
                 RING_IDEAL_RING_KERNEL];
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`n:num`; `j:((num->num)->A)->bool`;
      `g:(((num->num)->A)->bool)->B`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `(g:(((num->num)->A)->bool)->B) o
                ring_coset (poly_ring (r:A ring) (1..n)) j`] THEN
    ASM_SIMP_TAC[o_THM] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (poly_ring (r:A ring) (1..n)) j` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
                 RING_ISOMORPHISM_IMP_EPIMORPHISM]]);;

let NOETHERIAN_FINITE_TYPE_ALGEBRA = prove
 (`!r s (h:A->B).
        noetherian_ring r /\ finite_type_algebra (r,s) h
        ==> noetherian_ring s`,
  REWRITE_TAC[FINITE_TYPE_ALGEBRA_EQ_POLY_EPIMORPHISM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`poly_ring (r:A ring) (1..n)`; `s:B ring`;
                       `f:((num->num)->A)->B`]
                      NOETHERIAN_RING_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[NOETHERIAN_POLY_RING; FINITE_NUMSEG]);;

let FINITE_TYPE_ALGEBRA_LOCALIZATION_POWERS = prove
 (`!(r:A ring) x.
        x IN ring_carrier r
        ==> finite_type_algebra
             (r,ring_localization r {ring_pow r x n | n IN (:num)})
             (ring_fractionate r {ring_pow r x n | n IN (:num)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_multsys r {ring_pow r (x:A) n | n IN (:num)} /\
    !n. ring_pow r (x:A) n IN {ring_pow r x n | n IN (:num)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_POWERS] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S = {ring_pow r (x:A) n | n IN (:num)}` THEN
  ASM_SIMP_TAC[finite_type_algebra; RING_HOMOMORPHISM_FRACTIONATE] THEN
  EXISTS_TAC
   `{ring_inv (ring_localization r S) (ring_fractionate r S (x:A))}` THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; RING_INV;
               RING_FRACTIONATE_IN_CARRIER] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n. b = ring_pow r (x:A) n`
   (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `(b:A) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; ring_div] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:A->bool`] RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_FRACTIONATE_IN_CARRIER] THEN
  MATCH_MP_TAC RING_MUL_IN_SUBRING_GENERATED THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RING_POW_IN_SUBRING_GENERATED] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[IN_UNION; IN_SING; FUN_IN_IMAGE; RING_INV;
               RING_FRACTIONATE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Presentations by generators and relations. poly_quotient r v ps is the    *)
(* ring r[X_v]/(ps), an r-algebra by poly_quotient_const r v ps, and its     *)
(* generators are the classes poly_quotient_var r v ps i of the variables.   *)
(* For a ring homomorphism u: r -> w and elements x i of w that satisfy the  *)
(* relations ps, poly_quotient_lift (r,w) v ps u x is the algebra map into w *)
(* with X_i |-> x i (POLY_QUOTIENT_LIFT); it is ring_quotient_lift of        *)
(* Library/ringtheory.ml applied to poly_extend (r,w) u x. The generators    *)
(* satisfy the relations and generate, so two ring homomorphisms out of      *)
(* poly_quotient r v ps that agree on the image of r and on the generators   *)
(* agree (RING_HOMOMORPHISMS_EQ_FROM_POLY_QUOTIENT), and for finite v the    *)
(* algebra is of finite type (FINITE_TYPE_ALGEBRA_POLY_QUOTIENT).            *)
(* ------------------------------------------------------------------------- *)

let poly_quotient = new_definition
 `poly_quotient (r:A ring) (v:V->bool) ps =
        quotient_ring (poly_ring r v) (ideal_generated (poly_ring r v) ps)`;;

let poly_quotient_const = new_definition
 `poly_quotient_const (r:A ring) (v:V->bool) ps =
        ring_coset (poly_ring r v) (ideal_generated (poly_ring r v) ps) o
        poly_const r`;;

let poly_quotient_var = new_definition
 `poly_quotient_var (r:A ring) (v:V->bool) ps (i:V) =
        ring_coset (poly_ring r v) (ideal_generated (poly_ring r v) ps)
                   (poly_var r i)`;;

let poly_quotient_lift = new_definition
 `poly_quotient_lift (r:A ring,w:D ring) (v:V->bool) ps (u:A->D) x =
        ring_quotient_lift (poly_ring r v) (ideal_generated (poly_ring r v) ps)
                           (poly_extend (r,w) u x)`;;

let POLY_QUOTIENT = prove
 (`!r (v:V->bool) (ps:((V->num)->A)->bool).
        ring_homomorphism(r,poly_quotient r v ps)
          (poly_quotient_const r v ps) /\
        (!i. i IN v
             ==> poly_quotient_var r v ps i IN
                 ring_carrier(poly_quotient r v ps)) /\
        ring_carrier(subring_generated (poly_quotient r v ps)
          (IMAGE (poly_quotient_const r v ps) (ring_carrier r) UNION
           IMAGE (poly_quotient_var r v ps) v)) =
        ring_carrier(poly_quotient r v ps)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`]
         RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN
    ASM_REWRITE_TAC[POLY_VAR];
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (v:V->bool)`;
      `quotient_ring (poly_ring (r:A ring) (v:V->bool))
                     (ideal_generated (poly_ring r v) ps)`;
      `ring_coset (poly_ring (r:A ring) (v:V->bool))
                  (ideal_generated (poly_ring r v) ps)`;
      `{poly_const r c |c| c IN ring_carrier r} UNION
       {poly_var (r:A ring) x | x IN (v:V->bool)}`]
     SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[POLY_SUBRING_GENERATED] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[POLY_CONST; POLY_VAR];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_UNION; IN_ELIM_THM; o_THM;
                  poly_quotient_var] THEN
      MESON_TAC[];
      SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN SET_TAC[]]]);;

let FINITE_TYPE_ALGEBRA_POLY_QUOTIENT = prove
 (`!r (v:V->bool) (ps:((V->num)->A)->bool).
        FINITE v
        ==> finite_type_algebra (r,poly_quotient r v ps)
                                (poly_quotient_const r v ps)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_type_algebra; POLY_QUOTIENT] THEN
  EXISTS_TAC
   `IMAGE (poly_quotient_var r v ps:V->((V->num)->A)->bool) v` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE; POLY_QUOTIENT] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ; POLY_QUOTIENT]);;

let POLY_QUOTIENT_LIFT = prove
 (`!r w (v:V->bool) ps (u:A->D) x.
        ring_homomorphism(r,w) u /\ (!i. i IN v ==> x i IN ring_carrier w) /\
        (!p. p IN ps /\ p IN ring_carrier(poly_ring r v)
             ==> poly_extend (r,w) u x p = ring_0 w)
        ==> algebra_homomorphism (r,poly_quotient r v ps,w)
             (poly_quotient_const r v ps,u)
             (poly_quotient_lift (r,w) v ps u x) /\
            (!i. i IN v
                 ==> poly_quotient_lift (r,w) v ps u x
                      (poly_quotient_var r v ps i) = x i) /\
            (!p. p IN ring_carrier(poly_ring r v)
                 ==> poly_quotient_lift (r,w) v ps u x
                      (ring_coset (poly_ring r v)
                         (ideal_generated (poly_ring r v) ps) p) =
                     poly_extend (r,w) u x p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `v:V->bool`; `u:A->D`; `x:V->D`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`; `w:D ring`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`;
                 `poly_extend (r,w) (u:A->D) (x:V->D)`]
         RING_QUOTIENT_LIFT) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; GSYM poly_quotient_lift] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                   `ring_kernel(poly_ring (r:A ring) (v:V->bool),w)
                               (poly_extend (r,w) (u:A->D) (x:V->D))`;
                   `ps:((V->num)->A)->bool`] IDEAL_GENERATED_MINIMAL_EQ) THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[ring_kernel] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[algebra_homomorphism; POLY_QUOTIENT] THEN
  ASM_REWRITE_TAC[poly_quotient] THEN
  ASM_SIMP_TAC[poly_quotient_const; poly_quotient_var; o_THM; POLY_CONST;
               POLY_VAR; POLY_EXTEND_CONST; POLY_EXTEND_VAR]);;

let RING_HOMOMORPHISMS_EQ_FROM_POLY_QUOTIENT = prove
 (`!r (v:V->bool) ps w (f:(((V->num)->A)->bool)->D) g.
        ring_homomorphism(poly_quotient r v ps,w) f /\
        ring_homomorphism(poly_quotient r v ps,w) g /\
        (!c. c IN ring_carrier r
             ==> f(poly_quotient_const r v ps c) =
                 g(poly_quotient_const r v ps c)) /\
        (!i. i IN v
             ==> f(poly_quotient_var r v ps i) =
                 g(poly_quotient_var r v ps i))
        ==> !z. z IN ring_carrier(poly_quotient r v ps) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 2 (CONJUNCTS(SPEC_ALL POLY_QUOTIENT)))] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let POLY_QUOTIENT_RELATION = prove
 (`!r (v:V->bool) ps (p:(V->num)->A).
        p IN ps /\ p IN ring_carrier(poly_ring r v)
        ==> poly_extend (r,poly_quotient r v ps) (poly_quotient_const r v ps)
                        (poly_quotient_var r v ps) p =
            ring_0 (poly_quotient r v ps)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V->bool`; `ps:((V->num)->A)->bool`]
         POLY_QUOTIENT) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_quotient (r:A ring) (v:V->bool) ps`;
                 `v:V->bool`; `poly_quotient_const (r:A ring) (v:V->bool) ps`;
                 `poly_quotient_var (r:A ring) (v:V->bool) ps`;
                 `ring_coset (poly_ring (r:A ring) (v:V->bool))
                             (ideal_generated (poly_ring r v) ps)`;
                 `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var;
                o_THM] THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[poly_quotient] THEN
  SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`;
                 `p:(V->num)->A`] RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings as free modules, and the quotients r[x]/(f) of the       *)
(* polynomial ring in one variable. r[X_s] is the free r-module on the       *)
(* monomials. For a polynomial d in one variable whose leading coefficient   *)
(* is a unit, division with remainder makes r[x]/(d) free on the classes     *)
(* of 1, x, ..., x^(n-1), n the degree of d. This is stated twice: for such  *)
(* a d as an isomorphism from the free module on {k | k < n}, and for a      *)
(* monic f as a basis of poly_quotient r (:1) {f} that consists of powers of *)
(* the class of x.                                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_FREE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        module_isomorphism r
         (free_module r {m | monomial s m},
          algebra_module (r,poly_ring r s) (poly_const r))
         (\c m. if monomial s m then c m else ring_0 r)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(FST(free_module r {m:V->num | monomial s m}))
        ==> (\m. if monomial s m then (c:(V->num)->A) m else ring_0 r) IN
            ring_carrier(poly_ring r s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(V->num)->A` THEN
    REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
                poly_vars] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      REWRITE_TAC[monomial] THEN MESON_TAC[INFINITE];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN {m:V->num | monomial s m} /\
                       ~((c:(V->num)->A) i = ring_0 r)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[monomial] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[MODULE_ISOMORPHISM; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[POLY_RING; FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; poly_add; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(V->num)->A` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; POLY_RING] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[POLY_MUL_CONST] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:(V->num)->A` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:(V->num)->A` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; POLY_RING];
      STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION {m:V->num | monomial s m} (p:(V->num)->A)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_polynomial; ring_powerseries;
                                  poly_vars;
                                  UNIONS_SUBSET; FORALL_IN_GSPEC]) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[monomial] THEN
        ASM_SMT_TAC[INFINITE];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{m:V->num | ~((p:(V->num)->A) m = ring_0 r)}` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `{m:V->num | monomial s m}` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `m:V->num` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[]]);;

(* The isomorphism takes a family c to the class of the polynomial with the  *)
(* coefficients c 0, ..., c (n-1).                                           *)
let MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING = prove
 (`!(r:A ring) d.
     d IN ring_carrier(poly_ring r (:1)) /\
     ring_unit r (coeff (poly_deg r d) d)
     ==> module_isomorphism r
          (free_module r {k | k < poly_deg r d},
           algebra_module
            (r,quotient_ring (poly_ring r (:1))
                             (ideal_generated (poly_ring r (:1)) {d}))
            (ring_coset (poly_ring r (:1))
                        (ideal_generated (poly_ring r (:1)) {d}) o
             poly_const r))
          (\c. ring_coset (poly_ring r (:1))
                          (ideal_generated (poly_ring r (:1)) {d})
                (\m. if m one < poly_deg r d then c(m one) else ring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = poly_deg (r:A ring) (d:(1->num)->A)` THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> (c:num->A) i IN ring_carrier r)
        ==> (\m:1->num. if m one < n then c(m one) else ring_0 r) IN
            ring_carrier(poly_ring r (:1)) /\
            (poly_deg r (\m:1->num. if m one < n then c(m one) else ring_0 r)
             < n \/
             (\m:1->num. if m one < n then c(m one) else ring_0 r) =
             ring_0(poly_ring r (:1)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; POLY_RING_CLAUSES] THEN
      REWRITE_TAC[RING_POLYNOMIAL_COEFF; coeff] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
        MESON_TAC[]];
      DISCH_TAC THEN
      ASM_CASES_TAC
       `(\m:1->num. if m one < n then (c:num->A)(m one) else ring_0 r) =
        ring_0(poly_ring r (:1))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `(n <= x ==> F) ==> x < n:num`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
        `\m:1->num. if m one < n then (c:num->A)(m one) else ring_0 r`]
        POLY_TOP_NONZERO) THEN
      ASM_REWRITE_TAC[coeff] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[NOT_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring (r:A ring) (:1))
               (ideal_generated (poly_ring r (:1)) {d})`
  ASSUME_TAC THENL [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SIMP_TAC[MODULE_ISOMORPHISM; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP;
              FREE_MODULE; o_THM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CONJUNCT1 FREE_MODULE;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
       EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th)]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[POLY_RING; poly_add; FUN_EQ_THM] THEN
      X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_const r (a:A) IN ring_carrier(poly_ring r (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[POLY_MUL_CONST] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC; ALL_TAC] THENL
  [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
     GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
     X_GEN_TAC `X:((1->num)->A)->bool` THEN EQ_TAC THENL
      [DISCH_THEN(X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC) THEN
       EXISTS_TAC
        `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r` THEN
       ASM_SIMP_TAC[];
       DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)] THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`]
       POLY_DEG_REM) THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`]
       POLY_DIVIDES_REM) THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`]
       POLY_REM) THEN
     ASM_REWRITE_TAC[] THEN
     ABBREV_TAC `t = poly_rem (r:A ring) q d` THEN REPEAT DISCH_TAC THEN
     EXISTS_TAC
      `RESTRICTION {k:num | k < n} (\i. coeff i (t:(1->num)->A))` THEN
     REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
     REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
     SUBGOAL_THEN `ring_polynomial r (t:(1->num)->A)` ASSUME_TAC THENL
      [ASM_SMT_TAC[RING_POLYNOMIAL; POLY_RING_CLAUSES]; ALL_TAC] THEN
     REPEAT CONJ_TAC THENL
      [TRANS_TAC EQ_TRANS
        `ring_coset (poly_ring r (:1)) (ideal_generated (poly_ring r (:1)) {d})
                    (t:(1->num)->A)` THEN
       CONJ_TAC THENL
        [ASM_SIMP_TAC[RING_COSET_EQ; IDEAL_GENERATED_SING; IN_ELIM_THM];
         AP_TERM_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
         X_GEN_TAC `k:num` THEN GEN_REWRITE_TAC RAND_CONV [COEFF] THEN
         BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
         FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
          [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
           ASM_ARITH_TAC;
           ASM_REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0]]];
       ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES];
       MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
       REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
   MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
     SUBGOAL_THEN
      `(\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r) =
       (\m:1->num. if m one < n then (y:num->A)(m one) else ring_0 r)`
     MP_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
       FIRST_ASSUM((fun th -> MP_TAC(SPEC `y:num->A` th) THEN
                              MP_TAC(SPEC `x:num->A` th)) o
         check (fun th ->
           is_forall(concl th) &&
           type_of(fst(dest_forall(concl th))) = `:num->A`)) THEN
       ASM_REWRITE_TAC[] THEN
       ASM_SIMP_TAC[RING_COSET_EQ; IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
       DISCH_TAC THEN
       MP_TAC(ISPECL [`r:A ring`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`;
         `d:(1->num)->A`;
         `\m:1->num. if m one < n then (y:num->A)(m one) else ring_0 r`]
         POLY_REM_UNIQUE) THEN
       MP_TAC(ISPECL [`r:A ring`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`;
         `d:(1->num)->A`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`]
         POLY_REM_UNIQUE) THEN
       ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0];
       DISCH_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
       EXISTS_TAC `{k:num | k < n}` THEN
       REPEAT CONJ_TAC THENL
        [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
       REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o C AP_THM `\v:1. (k:num)` o
         check (is_eq o concl)) THEN
       ASM_REWRITE_TAC[]]]);;

let RING_MONOMORPHISM_POLY_QUOTIENT_CONST = prove
 (`!(r:A ring) f.
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        ~(poly_deg r f = 0)
        ==> ring_monomorphism(r,poly_quotient r (:1) {f})
              (poly_quotient_const r (:1) {f})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; POLY_QUOTIENT] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  UNDISCH_TAC
   `poly_quotient_const r (:1) {f} (a:A) =
    ring_0 (poly_quotient r (:1) {f})` THEN
  REWRITE_TAC[poly_quotient_const; poly_quotient; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
               RING_COSET_EQ_IDEAL; POLY_CONST;
               IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `poly_const r (a:A) = ring_0(poly_ring r (:1))` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[POLY_RING; POLY_CONST_EQ_0]] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `poly_rem r (poly_const r (a:A)) f` THEN
  UNDISCH_TAC `monic r (f:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[POLY_REM_UNIQUE; POLY_CONST; RING_UNIT_1; POLY_DEG_CONST;
                 RING_SUB_REFL; RING_DIVIDES_0] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[POLY_REM_UNIQUE; POLY_CONST; RING_UNIT_1; RING_0;
                 RING_SUB_RZERO]]);;

(* For f monic of degree n, the powers 1, z, ..., z^(n-1) of the class z of  *)
(* x are distinct and form a basis of r[x]/(f) over r (for n = 0 the         *)
(* quotient is the trivial ring and the basis is empty): the isomorphism of  *)
(* MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING takes the standard basis of    *)
(* the free module to these powers.                                          *)
let MODULE_BASIS_POLY_QUOTIENT_MONIC = prove
 (`!(r:A ring) f.
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f
        ==> (!i j. i < poly_deg r f /\ j < poly_deg r f /\
                   ring_pow (poly_quotient r (:1) {f})
                     (poly_quotient_var r (:1) {f} one) i =
                   ring_pow (poly_quotient r (:1) {f})
                     (poly_quotient_var r (:1) {f} one) j
                   ==> i = j) /\
            IMAGE (\i. ring_pow (poly_quotient r (:1) {f})
                         (poly_quotient_var r (:1) {f} one) i)
                  {i | i < poly_deg r f} HAS_SIZE poly_deg r f /\
            module_basis r
             (algebra_module (r,poly_quotient r (:1) {f})
                 (poly_quotient_const r (:1) {f}))
             (IMAGE (\i. ring_pow (poly_quotient r (:1) {f})
                           (poly_quotient_var r (:1) {f} one) i)
                    {i | i < poly_deg r f})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`]
    MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN ASM_REWRITE_TAC[RING_UNIT_1];
    REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var]] THEN
  ABBREV_TAC `n = poly_deg r (f:(1->num)->A)` THEN
  ABBREV_TAC
   `q = ring_coset (poly_ring r (:1))
                   (ideal_generated (poly_ring r (:1)) {f:(1->num)->A})` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (q:((1->num)->A)->((1->num)->A)->bool)
             (\m. if m one < n
                  then free_module_basis r {k | k < n} i (m one)
                  else ring_0 r) =
            ring_pow (quotient_ring (poly_ring r (:1))
                        (ideal_generated (poly_ring r (:1)) {f}))
                     (q(poly_var r one)) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`;
                   `ideal_generated (poly_ring r (:1)) {f:(1->num)->A}`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(fun th ->
      SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); POLY_VAR_UNIV]) THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; GSYM FUN_EQ_COEFF; COEFF_POLY_VARPOW] THEN
    REWRITE_TAC[coeff; free_module_basis; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `d:num` THEN ASM_CASES_TAC `d:num = i` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FREE_MODULE_BASIS_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `{k:num | k < n}`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`] TRIVIAL_RING_POLY_0) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `poly_deg r (poly_0 r:(1->num)->A) = n` THEN
      REWRITE_TAC[POLY_DEG_0] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I
         [MATCH_MP MODULE_ISOMORPHISM (SPEC_ALL MODULE_FREE_MODULE)]) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    DISCH_TAC THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] MODULE_BASIS_ISOMORPHIC_IMAGE_GEN)
      (SPEC_ALL MODULE_BASIS_FREE_MODULE))) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN MATCH_MP_TAC IMAGE_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* Reduction of the coefficients. For an epimorphism h: r -> k and           *)
(* polynomials ps over r, the map of r-algebras from r[X_v]/(ps) to          *)
(* k[X_v]/(h ps) that takes the class of X_i to the class of X_i (a          *)
(* poly_quotient_lift; h ps is the set of the polynomials of ps with h       *)
(* applied to the coefficients) is an epimorphism, and its kernel is         *)
(* generated by the image of the kernel of h                                 *)
(* (POLY_QUOTIENT_LIFT_REDUCTION_EPIMORPHISM). So h induces an epimorphism   *)
(* r[x]/(f) -> k[x]/(h o f) that is compatible with the constants and takes  *)
(* the class of x to the class of x, with that kernel.                       *)
let POLY_QUOTIENT_LIFT_REDUCTION_EPIMORPHISM = prove
 (`!(r:A ring) (k:B ring) h (v:V->bool) ps.
        ring_epimorphism(r,k) h /\ ps SUBSET ring_carrier(poly_ring r v)
        ==> algebra_homomorphism
             (r,poly_quotient r v ps,poly_quotient k v (IMAGE (\p. h o p) ps))
             (poly_quotient_const r v ps,
              poly_quotient_const k v (IMAGE (\p. h o p) ps) o h)
             (poly_quotient_lift
               (r,poly_quotient k v (IMAGE (\p. h o p) ps)) v ps
               (poly_quotient_const k v (IMAGE (\p. h o p) ps) o h)
               (poly_quotient_var k v (IMAGE (\p. h o p) ps))) /\
            (!i. i IN v
                 ==> poly_quotient_lift
                      (r,poly_quotient k v (IMAGE (\p. h o p) ps)) v ps
                      (poly_quotient_const k v (IMAGE (\p. h o p) ps) o h)
                      (poly_quotient_var k v (IMAGE (\p. h o p) ps))
                      (poly_quotient_var r v ps i) =
                     poly_quotient_var k v (IMAGE (\p. h o p) ps) i) /\
            ring_epimorphism
             (poly_quotient r v ps,poly_quotient k v (IMAGE (\p. h o p) ps))
             (poly_quotient_lift
               (r,poly_quotient k v (IMAGE (\p. h o p) ps)) v ps
               (poly_quotient_const k v (IMAGE (\p. h o p) ps) o h)
               (poly_quotient_var k v (IMAGE (\p. h o p) ps))) /\
            ring_kernel
             (poly_quotient r v ps,poly_quotient k v (IMAGE (\p. h o p) ps))
             (poly_quotient_lift
               (r,poly_quotient k v (IMAGE (\p. h o p) ps)) v ps
               (poly_quotient_const k v (IMAGE (\p. h o p) ps) o h)
               (poly_quotient_var k v (IMAGE (\p. h o p) ps))) =
            ideal_generated (poly_quotient r v ps)
              (IMAGE (poly_quotient_const r v ps) (ring_kernel(r,k) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `ps' = IMAGE (\p:(V->num)->A. (h:A->B) o p) ps` THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V->bool`; `ps:((V->num)->A)->bool`]
    POLY_QUOTIENT) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:V->bool`; `ps':((V->num)->B)->bool`]
    POLY_QUOTIENT) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cs = ring_coset (poly_ring r v)
    (ideal_generated (poly_ring r v) (ps:((V->num)->A)->bool))` THEN
  ABBREV_TAC `cs' = ring_coset (poly_ring k v)
    (ideal_generated (poly_ring k v) (ps':((V->num)->B)->bool))` THEN
  SUBGOAL_THEN
   `ring_epimorphism(poly_ring r v,poly_ring k v)
      (\p:(V->num)->A. (h:A->B) o p) /\
    ring_epimorphism(poly_ring r v,poly_quotient r v ps)
      (cs:((V->num)->A)->((V->num)->A)->bool) /\
    ring_epimorphism(poly_ring k v,poly_quotient k v ps')
      (cs':((V->num)->B)->((V->num)->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cs"; "cs'"] THEN REWRITE_TAC[poly_quotient] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_POLY_RINGS; RING_EPIMORPHISM_RING_COSET;
                 RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN ring_carrier(poly_ring r v)
         ==> (cs:((V->num)->A)->((V->num)->A)->bool) p IN
             ring_carrier(poly_quotient r v ps)) /\
    (!x. x IN ring_carrier(poly_quotient r v ps)
         ==> ?p. p IN ring_carrier(poly_ring r v) /\ x = cs p) /\
    (!y. y IN ring_carrier(poly_quotient k v ps')
         ==> ?p. p IN ring_carrier(poly_ring r v) /\
                 y = (cs':((V->num)->B)->((V->num)->B)->bool)
                     ((h:A->B) o (p:(V->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_epimorphism])) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FUN_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(V->num)->A.
        p IN ring_carrier(poly_ring r v)
        ==> ((cs':((V->num)->B)->((V->num)->B)->bool) ((h:A->B) o p) =
             ring_0(poly_quotient k v ps') <=>
             ?u. u IN ideal_generated (poly_ring r v) ps /\ h o p = h o u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) o p IN ring_carrier(poly_ring k (v:V->bool))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SIMP_TAC[poly_quotient; QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL
     [`poly_ring (k:B ring) (v:V->bool)`;
      `ideal_generated (poly_ring k v) (ps':((V->num)->B)->bool)`;
      `(h:A->B) o (p:(V->num)->A)`] RING_COSET_EQ_IDEAL) THEN
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (v:V->bool)`; `poly_ring (k:B ring) (v:V->bool)`;
      `\p:(V->num)->A. (h:A->B) o p`; `ps:((V->num)->A)->bool`]
     IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IMAGE] THEN
    REPEAT(DISCH_THEN(K ALL_TAC)) THEN MESON_TAC[];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC
    (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM th)
   with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r v)
        ==> poly_extend (r,poly_quotient k v ps')
              (poly_quotient_const k v ps' o (h:A->B))
              (poly_quotient_var k v ps') (p:(V->num)->A) = cs'(h o p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `poly_quotient k (v:V->bool) ps':(((V->num)->B)->bool)ring`;
      `v:V->bool`; `poly_quotient_const k (v:V->bool) ps' o (h:A->B)`;
      `poly_quotient_var (k:B ring) (v:V->bool) ps'`;
      `\p:(V->num)->A. cs'((h:A->B) o p):((V->num)->B)->bool`;
      `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `poly_ring (k:B ring) (v:V->bool)` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN REWRITE_TAC[poly_quotient_const] THEN
      ASM_REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[POLY_COMPOSE_HOMOMORPHISM_CONST];
      REPEAT STRIP_TAC THEN REWRITE_TAC[poly_quotient_var] THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[POLY_COMPOSE_HOMOMORPHISM_VAR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_quotient k (v:V->bool) ps':(((V->num)->B)->bool)ring`;
    `v:V->bool`; `ps:((V->num)->A)->bool`;
    `poly_quotient_const k (v:V->bool) ps' o (h:A->B)`;
    `poly_quotient_var (k:B ring) (v:V->bool) ps'`] POLY_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
      ASM_MESON_TAC[IDEAL_GENERATED_INC_GEN]];
    ASM_SIMP_TAC[] THEN STRIP_TAC] THEN
  ABBREV_TAC `g = poly_quotient_lift (r,poly_quotient k (v:V->bool) ps') v ps
    (poly_quotient_const k v ps' o (h:A->B)) (poly_quotient_var k v ps')` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[o_THM] o
    GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_EPIMORPHISM_ALT; ring_image; SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `y:((V->num)->B)->bool` THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(X_CHOOSE_THEN `p:(V->num)->A`
      STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    EXISTS_TAC `(cs:((V->num)->A)->((V->num)->A)->bool) p` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0]] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (v:V->bool)) /\
        (h:A->B) o p = ring_0(poly_ring k v)
        ==> p IN ideal_generated (poly_ring r v)
                   (IMAGE (poly_const r) (ring_kernel(r,k) h))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_KERNEL_POLY_COSET_IDEAL;
                 RING_IDEAL_RING_KERNEL] THEN
    X_GEN_TAC `p:(V->num)->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ring_kernel] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_const; COND_ID; o_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_RING_KERNEL;
                 RING_COSET_EQ_IDEAL] THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS
   `IMAGE cs (ideal_generated (poly_ring r (v:V->bool))
                (IMAGE (poly_const r) (ring_kernel(r,k) (h:A->B)))):
    (((V->num)->A)->bool)->bool` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[poly_quotient_const] THEN ASM_REWRITE_TAC[IMAGE_o] THEN
    MATCH_MP_TAC IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POLY_CONST] THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:((V->num)->A)->bool` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ring_kernel] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> FIRST_ASSUM(X_CHOOSE_THEN
    `p:(V->num)->A` STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(V->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:(V->num)->A) IN ring_carrier(poly_ring r v)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_sub (poly_ring r v) p (u:(V->num)->A)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:A ring) (v:V->bool)`;
      `ideal_generated (poly_ring r v) (ps:((V->num)->A)->bool)`;
      `p:(V->num)->A`; `ring_sub (poly_ring r v) p (u:(V->num)->A)`]
     RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_SUB; RING_IDEAL_IDEAL_GENERATED;
                 RING_RULE `ring_sub r p (ring_sub r p u):A = u`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                   `poly_ring (k:B ring) (v:V->bool)`;
                   `\p:(V->num)->A. (h:A->B) o p`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let POLY_QUOTIENT_REDUCTION_EPIMORPHISM = prove
 (`!(r:A ring) (k:B ring) h f.
        ring_epimorphism(r,k) h /\ f IN ring_carrier(poly_ring r (:1))
        ==> ?g. ring_epimorphism(poly_quotient r (:1) {f},
                                 poly_quotient k (:1) {h o f}) g /\
                (!a. a IN ring_carrier r
                     ==> g(poly_quotient_const r (:1) {f} a) =
                         poly_quotient_const k (:1) {h o f} (h a)) /\
                g(poly_quotient_var r (:1) {f} one) =
                poly_quotient_var k (:1) {h o f} one /\
                ring_kernel(poly_quotient r (:1) {f},
                            poly_quotient k (:1) {h o f}) g =
                ideal_generated (poly_quotient r (:1) {f})
                  (IMAGE (poly_quotient_const r (:1) {f})
                         (ring_kernel(r,k) h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `(:1)`; `{f:(1->num)->A}`]
    POLY_QUOTIENT_LIFT_REDUCTION_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES; algebra_homomorphism; IN_UNIV;
                  o_THM] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `poly_quotient_lift (r,poly_quotient k (:1) {h o f}) (:1) {f:(1->num)->A}
      (poly_quotient_const k (:1) {h o f} o (h:A->B))
      (poly_quotient_var k (:1) {h o f})` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degree of a Kronecker extension. For an irreducible f over a field k  *)
(* the ideal (f) is maximal (MAXIMAL_IDEAL_SING, PID_POLY_RING), so          *)
(* l = poly_quotient k (:1) {f} is a field extension of k                    *)
(* (KRONECKER_FIELD_EXTENSION). It is generated by the class z of x          *)
(* (POLY_QUOTIENT), f(z) = 0 (POLY_QUOTIENT_RELATION), so f is an associate  *)
(* of the minimal polynomial of z                                            *)
(* (MINIMAL_POLYNOMIAL_ASSOCIATES_IRREDUCIBLE) and [l : k] = deg f           *)
(* (EXTENSION_DEGREE_SIMPLE).                                                *)
(* ------------------------------------------------------------------------- *)

let KRONECKER_EXTENSION_DEGREE = prove
 (`!(k:A ring) f.
        field k /\ ring_irreducible (poly_ring k (:1)) f
        ==> field_extension (k,poly_quotient k (:1) {f})
                            (poly_quotient_const k (:1) {f}) /\
            extension_degree (k,poly_quotient k (:1) {f})
                             (poly_quotient_const k (:1) {f}) =
            poly_deg k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `maximal_ideal (poly_ring (k:A ring) (:1))
      (ideal_generated (poly_ring k (:1)) {f})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_SING; PID_POLY_RING] THEN
    COND_CASES_TAC THEN
    ASM_MESON_TAC[ring_irreducible];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ideal_generated (poly_ring (k:A ring) (:1)) {f}`]
    KRONECKER_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[GSYM poly_quotient; GSYM poly_quotient_const] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `{f:(1->num)->A}`] POLY_QUOTIENT) THEN
  REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
  ABBREV_TAC `z = poly_quotient_var (k:A ring) (:1) {f} one` THEN
  SUBGOAL_THEN `(\v:1. z) = poly_quotient_var (k:A ring) (:1) {f}`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "z" THEN MESON_TAC[one];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_quotient_const (k:A ring) (:1) {f}`; `k:A ring`;
                 `poly_quotient (k:A ring) (:1) {f}`; `f:(1->num)->A`;
                 `z:((1->num)->A)->bool`]
    MINIMAL_POLYNOMIAL_ASSOCIATES_IRREDUCIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[poly_eval] THEN CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP POLY_EXTEND_EVALUATE th)]) THEN
      MATCH_MP_TAC POLY_QUOTIENT_RELATION THEN ASM_REWRITE_TAC[IN_SING]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`poly_quotient_const (k:A ring) (:1) {f}`; `k:A ring`;
                 `poly_quotient (k:A ring) (:1) {f}`;
                 `z:((1->num)->A)->bool`] EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  SUBGOAL_THEN
   `(z:((1->num)->A)->bool) INSERT
    IMAGE (poly_quotient_const k (:1) {f}) (ring_carrier k) =
    IMAGE (poly_quotient_const k (:1) {f}) (ring_carrier k) UNION
    IMAGE (poly_quotient_var k (:1) {f}) (:1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_UNION; IN_IMAGE; IN_UNIV] THEN
    EXPAND_TAC "z" THEN SMT_TAC[one];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product of two r-algebras h: r -> s and k: r -> t as a ring.   *)
(* Its carrier and additive structure are those of the tensor product of the *)
(* algebra modules. For w in the tensor product, the map that takes (a,b) to *)
(* the image of w under (multiplication by a) (x) (multiplication by b) is   *)
(* bilinear, and it is linear in w, so MODULE_BILINEAR_TENSOR_LIFT_PARAM of  *)
(* Algebra/tensor.ml lifts it to a bilinear product z w with                 *)
(* (a (x) b) (a' (x) b') = (a a') (x) (b b'). The unit is 1 (x) 1.           *)
(* TENSOR_RING gives the components of tensor_ring (r,s,t) (h,k) for ring    *)
(* homomorphisms h and k.                                                    *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_mul = new_definition
 `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) =
    \z w. tensor_lift r (algebra_module (r,s) h,algebra_module (r,t) k)
           (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
           (\a b. tensor_module_map r
                   (algebra_module (r,s) h,algebra_module (r,t) k)
                   (algebra_module (r,s) h,algebra_module (r,t) k)
                   (ring_mul s a) (ring_mul t b) w) z`;;

let TENSOR_MODULE_MAP_RING_MUL = prove
 (`!r s t (h:A->B) (k:A->C) a b.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        a IN ring_carrier s /\ b IN ring_carrier t
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (tensor_module_map r
               (algebra_module (r,s) h,algebra_module (r,t) k)
               (algebra_module (r,s) h,algebra_module (r,t) k)
               (ring_mul s a) (ring_mul t b)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_module_map r
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (ring_mul s a) (ring_mul t b)
                        (pure_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y) =
                       pure_tensor r
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (ring_mul s a x) (ring_mul t b y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `ring_mul s (a:B)`; `ring_mul t (b:C)`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
               MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let MODULE_BILINEAR_TENSOR_RING_MUL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_bilinear r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (tensor_ring_mul (r,s,t) (h,k)) /\
            (!a b w. a IN ring_carrier s /\ b IN ring_carrier t /\
                     w IN group_carrier(FST(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k)))
                     ==> tensor_ring_mul (r,s,t) (h,k)
                          (pure_tensor r
                            (algebra_module (r,s) h,algebra_module (r,t) k)
                            a b) w =
                         tensor_module_map r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s a) (ring_mul t b) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_ring_mul] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_MODULE_MAP_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                PURE_TENSOR_BILINEAR_GEN) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!c. c IN ring_carrier r ==> (k:A->C) c IN ring_carrier t)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               algebra_module (r:A ring,t:C ring) (k:A->C))))
        ==> module_bilinear r
             (algebra_module (r,s) h,algebra_module (r,t) k,
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (\a b. tensor_module_map r
                     (algebra_module (r,s) h,algebra_module (r,t) k)
                     (algebra_module (r,s) h,algebra_module (r,t) k)
                     (ring_mul s a) (ring_mul t b) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BILINEAR_TENSOR_MODULE_PARAM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP; ETA_AX] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `\w a b. tensor_module_map r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               algebra_module (r:A ring,t:C ring) (k:A->C))
              (algebra_module (r,s) h,algebra_module (r,t) k)
              (ring_mul s a) (ring_mul t b) w`]
   MODULE_BILINEAR_TENSOR_LIFT_PARAM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ETA_AX;
                 ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `\a b. tensor_module_map r
            (algebra_module (r:A ring,s:B ring) (h:A->B),
             algebra_module (r:A ring,t:C ring) (k:A->C))
            (algebra_module (r,s) h,algebra_module (r,t) k)
            (ring_mul s a) (ring_mul t b) (w:(B#C->A)->bool)`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP]);;

let TENSOR_RING_MUL_TENSOR = prove
 (`!r s t (h:A->B) (k:A->C) x y x' y'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t /\
        x' IN ring_carrier s /\ y' IN ring_carrier t
        ==> tensor_ring_mul (r,s,t) (h,k)
             (pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            x y)
             (pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            x' y') =
            pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s x x') (ring_mul t y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `x:B`; `y:C`] TENSOR_MODULE_MAP_RING_MUL) THEN
  ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER]);;

let TENSOR_RING_MUL_SYM = prove
 (`!r s t (h:A->B) (k:A->C) z w.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k) z w =
            tensor_ring_mul (r,s,t) (h,k) w z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k)`;
    `\z w. tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k) w z`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BILINEAR_SWAP) THEN REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR] THEN
      BINOP_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_MUL_LID = prove
 (`!r s t (h:A->B) (k:A->C) w.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k)
             (pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            (ring_1 s) (ring_1 t)) w = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[module_bilinear] o CONJUNCT1) THEN
  UNDISCH_TAC
   `(w:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
      (algebra_module (r:A ring,s:B ring) (h:A->B),
       algebra_module (r:A ring,t:C ring) (k:A->C))))` THEN
  SPEC_TAC(`w:(B#C->A)->bool`,`w:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
               PURE_TENSOR_IN_CARRIER; ETA_AX] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let TENSOR_RING_MUL_ASSOC = prove
 (`!r s t (h:A->B) (k:A->C) z w v.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        v IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k) z
             (tensor_ring_mul (r,s,t) (h,k) w v) =
            tensor_ring_mul (r,s,t) (h,k)
             (tensor_ring_mul (r,s,t) (h,k) z w) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k)`]
   MODULE_BILINEAR_TENSOR_MODULE_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_BILINEAR_TENSOR_RING_MUL] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_MUL; RING_MUL_ASSOC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let tensor_ring = new_definition
 `tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) =
    ring(group_carrier(FST(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k))),
         group_id(FST(tensor_module r
                       (algebra_module (r,s) h,algebra_module (r,t) k))),
         pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                       (ring_1 s) (ring_1 t),
         group_inv(FST(tensor_module r
                        (algebra_module (r,s) h,algebra_module (r,t) k))),
         group_mul(FST(tensor_module r
                        (algebra_module (r,s) h,algebra_module (r,t) k))),
         tensor_ring_mul (r,s,t) (h,k))`;;

let TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_carrier(tensor_ring (r,s,t) (h,k)) =
            group_carrier(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_0(tensor_ring (r,s,t) (h,k)) =
            group_id(FST(tensor_module r
                          (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_1(tensor_ring (r,s,t) (h,k)) =
            pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_1 s) (ring_1 t) /\
            ring_neg(tensor_ring (r,s,t) (h,k)) =
            group_inv(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_add(tensor_ring (r,s,t) (h,k)) =
            group_mul(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_mul(tensor_ring (r,s,t) (h,k)) =
            tensor_ring_mul (r,s,t) (h,k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl tensor_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM tensor_ring] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `abelian_group(FST(tensor_module r
        (algebra_module (r:A ring,s:B ring) (h:A->B),
         algebra_module (r:A ring,t:C ring) (k:A->C))))`
    ASSUME_TAC THENL
     [MESON_TAC[MODULE_TENSOR_MODULE; MODULE_IMP_ABELIAN_GROUP; PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                  MODULE_BILINEAR_TENSOR_RING_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_BILINEAR_GEN] o
               CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID];
      REWRITE_TAC[PURE_TENSOR_IN_CARRIER];
      SIMP_TAC[GROUP_INV];
      SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[GSYM abelian_group];
      SIMP_TAC[GROUP_MUL_ASSOC];
      SIMP_TAC[GROUP_MUL_LID];
      SIMP_TAC[GROUP_MUL_LINV];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_SYM THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_ASSOC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_LID THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The maps inl: s -> s (x) t and inr: t -> s (x) t, x |-> x (x) 1 and       *)
(* y |-> 1 (x) y, and the universal property of s (x) t as the coproduct of  *)
(* r-algebras. The structure map of s (x) t is written inl o h throughout;   *)
(* it agrees with inr o k on the carrier of r (TENSOR_RING_INL_INR), and inl *)
(* is also an algebra map over inr o k                                       *)
(* (ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT). The ring s (x) t and the two  *)
(* maps depend on h and k only through their values on the carrier of r      *)
(* (TENSOR_RING_STRUCTURE_EQ). The algebra module of s (x) t is the tensor   *)
(* module of the algebra modules (TENSOR_RING_ALGEBRA_MODULE), with the same *)
(* linear maps out of it (MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE),   *)
(* and these are determined by their values on the pure tensors              *)
(* (MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_RING). The images under inl and inr  *)
(* of sets that generate s and t as rings generate s (x) t                   *)
(* (TENSOR_RING_SUBRING_GENERATED_GENERATORS), so two ring homomorphisms out *)
(* of s (x) t that agree on the images of inl and inr agree, and algebra     *)
(* maps f: s -> w and g: t -> w into one r-algebra factor through s (x) t,   *)
(* by x (x) y |-> f x * g y (TENSOR_RING_UNIVERSAL).                         *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_inl = new_definition
 `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x =
    pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                  x (ring_1 t)`;;

let tensor_ring_inr = new_definition
 `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y =
    pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                  (ring_1 s) y`;;

let TENSOR_RING_STRUCTURE_EQ = prove
 (`!r s t (h:A->B) h' (k:A->C) k'.
        (!a. a IN ring_carrier r ==> h' a = h a) /\
        (!a. a IN ring_carrier r ==> k' a = k a)
        ==> tensor_ring (r,s,t) (h',k') = tensor_ring (r,s,t) (h,k) /\
            tensor_ring_inl (r,s,t) (h',k') = tensor_ring_inl (r,s,t) (h,k) /\
            tensor_ring_inr (r,s,t) (h',k') = tensor_ring_inr (r,s,t) (h,k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(algebra_module (r:A ring,s:B ring) h') =
    FST(algebra_module (r,s) h) /\
    FST(algebra_module (r:A ring,t:C ring) k') =
    FST(algebra_module (r,t) k) /\
    (!a x. a IN ring_carrier r /\
           x IN group_carrier(FST(algebra_module (r,s) h))
           ==> SND(algebra_module (r,s) h') a x =
               SND(algebra_module (r,s) h) a x) /\
    (!a y. a IN ring_carrier r /\
           y IN group_carrier(FST(algebra_module (r,t) k))
           ==> SND(algebra_module (r,t) k') a y =
               SND(algebra_module (r,t) k) a y)`
  (fun th -> let th' = MATCH_MP TENSOR_MODULE_SOURCE_EQ th in
             REWRITE_TAC[FUN_EQ_THM; tensor_ring_inl; tensor_ring_inr;
                         tensor_ring; tensor_ring_mul; th'] THEN
             REWRITE_TAC[algebra_module; tensor_module_map] THEN
             REWRITE_TAC[REWRITE_RULE[algebra_module] th']) THEN
  ASM_SIMP_TAC[algebra_module]);;

let RING_ADDITIVE_GROUP_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_additive_group(tensor_ring (r,s,t) (h,k)) =
            FST(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k))`,
  SIMP_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; TENSOR_RING]);;

(* The pure tensors x (x) y in the ring s (x) t: they are additive in x and  *)
(* in y, balanced over r, and multiply componentwise.                        *)
let TENSOR_RING_PURE_TENSOR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> (!x y. pure_tensor r
                    (algebra_module (r,s) h,algebra_module (r,t) k) x y IN
                   ring_carrier(tensor_ring (r,s,t) (h,k))) /\
            (!x x' y. x IN ring_carrier s /\ x' IN ring_carrier s /\
                      y IN ring_carrier t
                      ==> pure_tensor r
                           (algebra_module (r,s) h,algebra_module (r,t) k)
                           (ring_add s x x') y =
                          ring_add (tensor_ring (r,s,t) (h,k))
                           (pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)
                           (pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x' y)) /\
            (!x y y'. x IN ring_carrier s /\ y IN ring_carrier t /\
                      y' IN ring_carrier t
                      ==> pure_tensor r
                           (algebra_module (r,s) h,algebra_module (r,t) k)
                           x (ring_add t y y') =
                          ring_add (tensor_ring (r,s,t) (h,k))
                           (pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)
                           (pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y')) /\
            (!c x y. c IN ring_carrier r /\ x IN ring_carrier s /\
                     y IN ring_carrier t
                     ==> pure_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s (h c) x) y =
                         pure_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x (ring_mul t (k c) y)) /\
            (!x y x' y'. x IN ring_carrier s /\ y IN ring_carrier t /\
                         x' IN ring_carrier s /\ y' IN ring_carrier t
                         ==> ring_mul (tensor_ring (r,s,t) (h,k))
                              (pure_tensor r
                                (algebra_module (r,s) h,algebra_module (r,t) k)
                                x y)
                              (pure_tensor r
                                (algebra_module (r,s) h,algebra_module (r,t) k)
                                x' y') =
                             pure_tensor r
                              (algebra_module (r,s) h,algebra_module (r,t) k)
                              (ring_mul s x x') (ring_mul t y y'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                PURE_TENSOR_BILINEAR_GEN) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  ASM_SIMP_TAC[TENSOR_RING; TENSOR_RING_MUL_TENSOR; PURE_TENSOR_IN_CARRIER]);;

let TENSOR_RING_POW_TENSOR = prove
 (`!k (s:B ring) (t:C ring) (h:A->B) (g:A->C) x y n.
     ring_homomorphism(k,s) h /\ ring_homomorphism(k,t) g /\
     x IN ring_carrier s /\ y IN ring_carrier t
     ==> ring_pow (tensor_ring (k,s,t) (h:A->B,g:A->C))
          (pure_tensor k
            (algebra_module (k,s) (h:A->B),algebra_module (k,t) (g:A->C))
            x y) n =
         pure_tensor k
          (algebra_module (k,s) (h:A->B),algebra_module (k,t) (g:A->C))
          (ring_pow s x n) (ring_pow t y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; TENSOR_RING; TENSOR_RING_MUL_TENSOR; RING_POW]);;

let RING_HOMOMORPHISM_TENSOR_RING_INL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; tensor_ring_inl] THEN
  ASM_SIMP_TAC[TENSOR_RING_PURE_TENSOR; RING_1; RING_MUL_LID] THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let RING_HOMOMORPHISM_TENSOR_RING_INR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inr (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; tensor_ring_inr] THEN
  ASM_SIMP_TAC[TENSOR_RING_PURE_TENSOR; RING_1; RING_MUL_LID] THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let TENSOR_RING_INL = prove
 (`!r s t (h:A->B) (k:A->C) x.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> tensor_ring_inl (r,s,t) (h,k) x IN
            ring_carrier(tensor_ring (r,s,t) (h,k))`,
  SIMP_TAC[TENSOR_RING; tensor_ring_inl; PURE_TENSOR_IN_CARRIER]);;

let TENSOR_RING_INR = prove
 (`!r s t (h:A->B) (k:A->C) y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> tensor_ring_inr (r,s,t) (h,k) y IN
            ring_carrier(tensor_ring (r,s,t) (h,k))`,
  SIMP_TAC[TENSOR_RING; tensor_ring_inr; PURE_TENSOR_IN_CARRIER]);;

let RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]);;

let TENSOR_RING_INL_INR = prove
 (`!r s t (h:A->B) (k:A->C) c.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        c IN ring_carrier r
        ==> tensor_ring_inl (r,s,t) (h,k) (h c) =
            tensor_ring_inr (r,s,t) (h,k) (k c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_PURE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `ring_1 s:B`; `ring_1 t:C`] o
             CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s /\ (k:A->C) c IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID]);;

let TENSOR_RING_MUL_INL_INR = prove
 (`!r s t (h:A->B) (k:A->C) x y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,s,t) (h,k) x)
             (tensor_ring_inr (r,s,t) (h,k) y) =
            pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  ASM_SIMP_TAC[TENSOR_RING_PURE_TENSOR; RING_1; RING_MUL_LID;
               RING_MUL_RID]);;

let TENSOR_RING_MUL_INR_INL = prove
 (`!r s t (h:A->B) (k:A->C) x y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inr (r,s,t) (h,k) y)
             (tensor_ring_inl (r,s,t) (h,k) x) =
            pure_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) x)
      (tensor_ring_inr (r,s,t) (h,k) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `t:C ring`; EXISTS_TAC `s:B ring`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    MATCH_MP_TAC TENSOR_RING_MUL_INL_INR THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_SMUL = prove
 (`!r s t (h:A->B) (k:A->C) c z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        c IN ring_carrier r /\ z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,s,t) (h,k) (h c)) z =
            SND(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k)) c z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[module_bilinear] o
             CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                PURE_TENSOR_BILINEAR_GEN) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))` THEN
  ASM_SIMP_TAC[TENSOR_RING; tensor_ring_inl] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_SCALAR_GEN; RING_1;
               ETA_AX; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let TENSOR_RING_ALGEBRA_MODULE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> FST(algebra_module (r,tensor_ring (r,s,t) (h,k))
                               (tensor_ring_inl (r,s,t) (h,k) o h)) =
            FST(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k)) /\
            (!a z. a IN ring_carrier r /\
                   z IN group_carrier(FST(tensor_module r
                         (algebra_module (r,s) h,algebra_module (r,t) k)))
                   ==> SND(algebra_module (r,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k) o h)) a z =
                       SND(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k))
                         a z)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[GROUPS_EQ; ALGEBRA_MODULE; TENSOR_RING];
    REWRITE_TAC[ALGEBRA_MODULE; o_THM] THEN
    MATCH_MP_TAC TENSOR_RING_SMUL THEN ASM_SIMP_TAC[TENSOR_RING]]);;

let MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE = prove
 (`!r s t (h:A->B) (k:A->C) (P:D group#(A->D->D)) f.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> (module_homomorphism r
              (algebra_module (r,tensor_ring (r,s,t) (h,k))
                              (tensor_ring_inl (r,s,t) (h,k) o h),P) f <=>
             module_homomorphism r
              (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
               P) f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_SOURCE_EQ THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C) (P:D group#(A->D->D)) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        module_homomorphism r
         (algebra_module (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h),P) f /\
        module_homomorphism r
         (algebra_module (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h),P) g /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier t
               ==> f(pure_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
                   g(pure_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u:((B#C->A)->bool)->D.
        module_homomorphism (r:A ring)
         (algebra_module (r,tensor_ring (r,s:B ring,t:C ring) (h,k))
                         (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h),
          P:D group#(A->D->D)) u <=>
        module_homomorphism r
         (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),P)
         u`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SOURCE_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_RING] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`; `P:D group#(A->D->D)`;
    `f:((B#C->A)->bool)->D`; `g:((B#C->A)->bool)->D`]
   MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

let MODULE_ISOMORPHISM_ALGEBRA_MODULE_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_isomorphism r
             (algebra_module (r,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k) o h),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (\z. z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_isomorphism] THEN EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
  REWRITE_TAC[module_isomorphisms; module_homomorphism;
              ALGEBRA_MODULE; o_THM] THEN
  ASM_SIMP_TAC[TENSOR_RING_ALGEBRA_MODULE; GROUP_HOMOMORPHISM_ID] THEN
  REPEAT STRIP_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC TENSOR_RING_SMUL THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,s,tensor_ring (r,s,t) (h,k))
             (h,tensor_ring_inl (r,s,t) (h,k) o h)
             (tensor_ring_inl (r,s,t) (h,k))`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_INL; o_THM]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,t,tensor_ring (r,s,t) (h,k))
             (k,tensor_ring_inl (r,s,t) (h,k) o h)
             (tensor_ring_inr (r,s,t) (h,k))`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_INR; o_THM;
           TENSOR_RING_INL_INR]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,s,tensor_ring (r,s,t) (h,k))
             (h,tensor_ring_inr (r,s,t) (h,k) o k)
             (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; TENSOR_RING_INL_INR]);;

let TENSOR_RING_SUBRING_GENERATED = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> subring_generated (tensor_ring (r,s,t) (h,k))
             (IMAGE (tensor_ring_inl (r,s,t) (h,k)) (ring_carrier s) UNION
              IMAGE (tensor_ring_inr (r,s,t) (h,k)) (ring_carrier t)) =
            tensor_ring (r,s,t) (h,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `S = ring_carrier(subring_generated (tensor_ring (r,s,t) (h,k))
         (IMAGE (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
                (ring_carrier s) UNION
          IMAGE (tensor_ring_inr (r,s,t) (h,k)) (ring_carrier t)))` THEN
  SUBGOAL_THEN
   `(S:((B#C->A)->bool)->bool) subring_of tensor_ring (r,s,t) (h,k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier s /\ y IN ring_carrier t
          ==> pure_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),
                               algebra_module (r:A ring,t:C ring) (k:A->C))
                              x y IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                   `x:B`; `y:C`] TENSOR_RING_MUL_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S" THEN CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[tensor_ring_inl; tensor_ring_inr; TENSOR_RING_PURE_TENSOR;
                 RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
    SUBGROUP_GENERATED_PURE_TENSOR) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; TENSOR_RING] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING;
               SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; ALGEBRA_MODULE] THEN
  ASM_SIMP_TAC[]);;

let TENSOR_RING_SUBRING_GENERATED_GENERATORS = prove
 (`!r s t (h:A->B) (k:A->C) b c.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        subring_generated s b = s /\ subring_generated t c = t
        ==> subring_generated (tensor_ring (r,s,t) (h,k))
             (IMAGE (tensor_ring_inl (r,s,t) (h,k)) b UNION
              IMAGE (tensor_ring_inr (r,s,t) (h,k)) c) =
            tensor_ring (r,s,t) (h,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `S = ring_carrier(subring_generated (tensor_ring (r,s,t) (h:A->B,k:A->C))
         (IMAGE (tensor_ring_inl (r,s,t) (h,k)) b UNION
          IMAGE (tensor_ring_inr (r,s,t) (h,k)) c))` THEN
  SUBGOAL_THEN
   `(S:((B#C->A)->bool)->bool) subring_of
    tensor_ring (r,s,t) (h:A->B,k:A->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s
         ==> tensor_ring_inl (r,s,t) (h:A->B,k:A->C) x IN S) /\
    (!y. y IN ring_carrier t
         ==> tensor_ring_inr (r,s,t) (h:A->B,k:A->C) y IN S)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET THEN
    EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THENL
     [EXISTS_TAC `b:B->bool`; EXISTS_TAC `c:C->bool`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR; ETA_AX] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring`; EXISTS_TAC `t:C ring`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE]);;

let RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING = prove
 (`!r s t w (h:A->B) (k:A->C) (f:((B#C->A)->bool)->D) g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) f /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) g /\
        (!x. x IN ring_carrier s
             ==> f(tensor_ring_inl (r,s,t) (h,k) x) =
                 g(tensor_ring_inl (r,s,t) (h,k) x)) /\
        (!y. y IN ring_carrier t
             ==> f(tensor_ring_inr (r,s,t) (h,k) y) =
                 g(tensor_ring_inr (r,s,t) (h,k) y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let TENSOR_RING_UNIVERSAL = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g
        ==> ?q. algebra_homomorphism
                   (r,tensor_ring (r,s,t) (h,k),w)
                   (tensor_ring_inl (r,s,t) (h,k) o h,u) q /\
                  (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                         ==> q(pure_tensor r
                                  (algebra_module (r,s) h,
                                   algebra_module (r,t) k) x y) =
                             ring_mul w (f x) (g y)) /\
                  (!x. x IN ring_carrier s
                       ==> q(tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
                  (!y. y IN ring_carrier t
                       ==> q(tensor_ring_inr (r,s,t) (h,k) y) = g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM th)
   with Failure _ -> ALL_TAC) THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE th)
   with Failure _ -> ALL_TAC) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [algebra_homomorphism])) THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (GEN_REWRITE_RULE I [ring_homomorphism] th))
   with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`]
                MODULE_BILINEAR_ALGEBRA_MODULE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r
     (algebra_module (r:A ring,s:B ring) (h:A->B),
      algebra_module (r:A ring,t:C ring) (k:A->C),
      algebra_module (r:A ring,w:D ring) (u:A->D))
     (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                          `algebra_module (r:A ring,w:D ring) u`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = tensor_lift r (algebra_module (r:A ring,s:B ring) h,
                         algebra_module (r:A ring,t:C ring) k)
                        (algebra_module (r:A ring,w:D ring) u)
                        (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\x y. ring_mul w ((f:B->D) x) ((g:C->D) y)`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN MP_TAC(MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))
   ASSUME_TAC) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  EXISTS_TAC `q:((B#C->A)->bool)->D` THEN
  ASM_SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE;
               tensor_ring_inl; tensor_ring_inr; o_THM;
               RING_1; RING_MUL_LID; RING_MUL_RID] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[TENSOR_RING; RING_1; RING_MUL_LID] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\z z'. (q:((B#C->A)->bool)->D)
             (tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k) z z')`;
    `\z z'. ring_mul w ((q:((B#C->A)->bool)->D) z) (q z')`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_BILINEAR THEN
      EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                   algebra_module (r:A ring,t:C ring) k)` THEN
      ASM_SIMP_TAC[MODULE_BILINEAR_TENSOR_RING_MUL; ETA_AX];
      MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                            `algebra_module (r:A ring,w:D ring) u`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lift [f,g]: s (x) t -> w of algebra maps f: s -> w and g: t -> w: the *)
(* map of TENSOR_RING_UNIVERSAL under a name (homomorphisms A (x) B -> R     *)
(* correspond to pairs of homomorphisms A, B -> R). An additive map out of   *)
(* s (x) t is determined by its values on the pure tensors                   *)
(* (GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_RING), and                            *)
(* tensor_ring_lift (r,s,t,w) (h,k) (f,g) is the additive map with           *)
(* x (x) y |-> f x * g y, cut down to the carrier of s (x) t; any additive   *)
(* map with these values agrees with it there                                *)
(* (TENSOR_RING_LIFT_UNIQUE_ADDITIVE). So it is EXTENSIONAL and depends only *)
(* on f and g on the carriers. For algebra maps f and g it is the ring       *)
(* homomorphism with [f,g] o inl = f and [f,g] o inr = g (TENSOR_RING_LIFT), *)
(* and every ring homomorphism q out of s (x) t is the lift                  *)
(* [q o inl,q o inr] on the carrier (TENSOR_RING_LIFT_UNIQUE). The lift is   *)
(* natural: p o [f,g] = [p o f,p o g]; [inl,inr] is the identity. Whenever   *)
(* x, y |-> f x * g y is bilinear into an algebra module of w, as it also is *)
(* for two linear forms into r, the lift is the tensor_lift of that map      *)
(* (TENSOR_RING_LIFT_TENSOR_LIFT); for algebra maps f and g this is          *)
(* TENSOR_RING_LIFT_AS_TENSOR_LIFT. On a sum of products inl(a y) inr(b y)   *)
(* the lift [p,q] acts termwise (TENSOR_RING_LIFT_SUM_INL_INR). The lift     *)
(* [f,g] is an algebra isomorphism as soon as a ring homomorphism q back     *)
(* from w has q o f = inl, q o g = inr and [f,g] o q = id on w               *)
(* (ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT).                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C) (G:D group) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        group_homomorphism
         (ring_additive_group(tensor_ring (r,s,t) (h,k)),G) f /\
        group_homomorphism
         (ring_additive_group(tensor_ring (r,s,t) (h,k)),G) g /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier t
               ==> f(pure_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
                   g(pure_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP RING_ADDITIVE_GROUP_TENSOR_RING
   (CONJ (ASSUME `ring_homomorphism(r:A ring,s:B ring) h`)
         (ASSUME `ring_homomorphism(r:A ring,t:C ring) k`))]) THEN
  ASM_SIMP_TAC[TENSOR_RING] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE THEN
  EXISTS_TAC `G:D group` THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE]);;

let tensor_ring_lift = new_definition
 `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring)
                   (h:A->B,k:A->C) (f:B->D,g:C->D) =
        RESTRICTION (ring_carrier(tensor_ring (r,s,t) (h,k)))
         (@q. group_homomorphism
               (ring_additive_group(tensor_ring (r,s,t) (h,k)),
                ring_additive_group w) q /\
              !x y. x IN ring_carrier s /\ y IN ring_carrier t
                    ==> q(pure_tensor r
                           (algebra_module (r,s) h,algebra_module (r,t) k)
                           x y) =
                        ring_mul w (f x) (g y))`;;

let TENSOR_RING_LIFT_UNIQUE_ADDITIVE = prove
 (`!r s t w (h:A->B) (k:A->C) (f:B->D) g q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        group_homomorphism
         (ring_additive_group(tensor_ring (r,s,t) (h,k)),
          ring_additive_group w) q /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier t
               ==> q(pure_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
                   ring_mul w (f x) (g y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> q z = tensor_ring_lift (r,s,t,w) (h,k) (f,g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_ring_lift] THEN
  ABBREV_TAC
   `p = @q. group_homomorphism
             (ring_additive_group(tensor_ring (r,s,t) (h:A->B,k:A->C)),
              ring_additive_group w) q /\
            !x y. x IN ring_carrier s /\ y IN ring_carrier t
                  ==> q(pure_tensor r
                         (algebra_module (r,s) h,algebra_module (r,t) k)
                         x y) =
                      ring_mul w ((f:B->D) x) ((g:C->D) y)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group(tensor_ring (r,s,t) (h:A->B,k:A->C)),
      ring_additive_group w) (p:((B#C->A)->bool)->D) /\
    !x y. x IN ring_carrier s /\ y IN ring_carrier t
          ==> p(pure_tensor r
                 (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
              ring_mul w ((f:B->D) x) ((g:C->D) y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `q:((B#C->A)->bool)->D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `ring_additive_group w:D group` THEN ASM_SIMP_TAC[]);;

let TENSOR_RING_LIFT = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g
        ==> algebra_homomorphism
               (r,tensor_ring (r,s,t) (h,k),w)
               (tensor_ring_inl (r,s,t) (h,k) o h,u)
               (tensor_ring_lift (r,s,t,w) (h,k) (f,g)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g)
                         (pure_tensor r
                            (algebra_module (r,s) h,algebra_module
                             (r,t) k) x y) =
                       ring_mul w (f x) (g y)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g)
                       (tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g)
                       (tensor_ring_inr (r,s,t) (h,k) y) = g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`]
         TENSOR_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B#C->A)->bool)->D` STRIP_ASSUME_TAC) THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `f:B->D`; `g:C->D`; `q:((B#C->A)->bool)->D`]
         TENSOR_RING_LIFT_UNIQUE_ADDITIVE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  ASM_SIMP_TAC[TENSOR_RING_PURE_TENSOR; TENSOR_RING_INL; TENSOR_RING_INR] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `q:((B#C->A)->bool)->D` THEN ASM_REWRITE_TAC[]);;

let TENSOR_RING_LIFT_EXTENSIONAL = prove
 (`!r s t w (h:A->B) (k:A->C) (f:B->D) g.
        tensor_ring_lift (r,s,t,w) (h,k) (f,g) IN
        EXTENSIONAL (ring_carrier(tensor_ring (r,s,t) (h,k)))`,
  REWRITE_TAC[tensor_ring_lift; RESTRICTION_IN_EXTENSIONAL]);;

let TENSOR_RING_LIFT_EQ = prove
 (`!r s t w (h:A->B) (k:A->C) (f:B->D) g f' g'.
        (!x. x IN ring_carrier s ==> f' x = f x) /\
        (!y. y IN ring_carrier t ==> g' y = g y)
        ==> tensor_ring_lift (r,s,t,w) (h,k) (f',g') =
            tensor_ring_lift (r,s,t,w) (h,k) (f,g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_lift] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN ASM_SIMP_TAC[]);;

let TENSOR_RING_LIFT_TENSOR_LIFT = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,w) u /\
        module_bilinear r
         (algebra_module (r,s) h,algebra_module (r,t) k,
          algebra_module (r,w) u)
         (\x y. ring_mul w (f x) (g y))
        ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g) =
            tensor_lift r (algebra_module (r,s) h,algebra_module (r,t) k)
                        (algebra_module (r,w) u)
                        (\x y. ring_mul w (f x) (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\x y. ring_mul w ((f:B->D) x) ((g:C->D) y)`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier(tensor_ring (r,s,t) (h:A->B,k:A->C))` THEN
  REWRITE_TAC[TENSOR_RING_LIFT_EXTENSIONAL] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING; TENSOR_LIFT_EXTENSIONAL]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_UNIQUE_ADDITIVE THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP_TENSOR_RING; algebra_module; ETA_AX]);;

let TENSOR_RING_LIFT_AS_TENSOR_LIFT = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g
        ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g) =
            tensor_lift r (algebra_module (r,s) h,algebra_module (r,t) k)
                        (algebra_module (r,w) u)
                        (\x y. ring_mul w (f x) (g y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_LIFT_TENSOR_LIFT THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
  REPEAT(EXISTS_TAC `algebra_module (r:A ring,w:D ring) u`) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM;
               MODULE_BILINEAR_ALGEBRA_MODULE_MUL]);;

let TENSOR_RING_LIFT_UNIQUE = prove
 (`!r s t w (h:A->B) (k:A->C) (f:B->D) g q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) q /\
        (!x. x IN ring_carrier s
             ==> q(tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
        (!y. y IN ring_carrier t
             ==> q(tensor_ring_inr (r,s,t) (h,k) y) = g y)
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> q z = tensor_ring_lift (r,s,t,w) (h,k) (f,g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_UNIQUE_ADDITIVE THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP ::
    GSYM TENSOR_RING_MUL_INL_INR :: TENSOR_RING_INL :: TENSOR_RING_INR ::
    mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl)));;

let TENSOR_RING_LIFT_COMPOSE = prove
 (`!r s t w w' (h:A->B) (k:A->C) (u:A->D) f g (p:D->E).
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g /\
        ring_homomorphism(w,w') p
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> p(tensor_ring_lift (r,s,t,w) (h,k) (f,g) z) =
                    tensor_ring_lift (r,s,t,w') (h,k) (p o f,p o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_UNIQUE THEN ASM_SIMP_TAC[o_THM] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[ETA_AX]);;

let TENSOR_RING_LIFT_INJECTIONS = prove
 (`!r s t (h:A->B) (k:A->C) z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_lift (r,s,t,tensor_ring (r,s,t) (h,k)) (h,k)
              (tensor_ring_inl (r,s,t) (h,k),tensor_ring_inr (r,s,t)
               (h,k)) z = z`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C)`;
                 `tensor_ring_inr (r,s,t) (h:A->B,k:A->C)`;
                 `\z:(B#C->A)->bool. z`] TENSOR_RING_LIFT_UNIQUE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID]);;

let TENSOR_RING_LIFT_SUM_INL_INR = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->W) p q (a:K->B) (b:K->C) g.
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,t,w) (k,u) q /\ FINITE g /\
        (!y. y IN g ==> a y IN ring_carrier s /\ b y IN ring_carrier t)
        ==> tensor_ring_lift (r,s,t,w) (h,k) (p,q)
              (ring_sum (tensor_ring (r,s,t) (h,k)) g
                 (\y. ring_mul (tensor_ring (r,s,t) (h,k))
                        (tensor_ring_inl (r,s,t) (h,k) (a y))
                        (tensor_ring_inr (r,s,t) (h,k) (b y)))) =
            ring_sum w g (\y. ring_mul w (p(a y)) (q(b y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:W ring`; `h:A->B`;
                 `k:A->C`; `u:A->W`; `p:B->W`; `q:C->W`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`tensor_ring (r,s,t) (h:A->B,k:A->C)`; `w:W ring`;
                 `tensor_ring_lift (r,s,t,w) (h:A->B,k:A->C) (p:B->W,q)`;
                 `g:K->bool`;
                 `\y:K. tensor_ring_inl (r,s,t) (h:A->B,k:A->C) (a y)`;
                 `\y:K. tensor_ring_inr (r,s,t) (h:A->B,k:A->C) (b y)`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[TENSOR_RING_INL; TENSOR_RING_INR] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g q.
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g /\
        ring_homomorphism(w,tensor_ring (r,s,t) (h,k)) q /\
        (!x. x IN ring_carrier s
             ==> q(f x) = tensor_ring_inl (r,s,t) (h,k) x) /\
        (!y. y IN ring_carrier t
             ==> q(g y) = tensor_ring_inr (r,s,t) (h,k) y) /\
        (!z. z IN ring_carrier w
             ==> tensor_ring_lift (r,s,t,w) (h,k) (f,g) (q z) = z)
        ==> algebra_isomorphism (r,tensor_ring (r,s,t) (h,k),w)
              (tensor_ring_inl (r,s,t) (h,k) o h,u)
              (tensor_ring_lift (r,s,t,w) (h,k) (f,g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[ALGEBRA_ISOMORPHISM; ring_isomorphism;
                  ring_isomorphisms] THEN
  EXISTS_TAC `q:D->(B#C->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products of algebra maps: for f: s -> s' and g: t -> t',           *)
(* tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) is the map                *)
(* f (x) g = [inl o f,inr o g]: s (x) t -> s' (x) t', with                   *)
(* x (x) y |-> f x (x) g y. It is linear                                     *)
(* (MODULE_HOMOMORPHISM_TENSOR_RING_MAP), on the carrier it is the tensor    *)
(* product of the linear maps f and g (TENSOR_RING_MAP_TENSOR_MODULE_MAP),   *)
(* the two are the same function (TENSOR_RING_MAP_AS_TENSOR_MODULE_MAP),     *)
(* and it is functorial: id (x) id = id and                                  *)
(* (f' (x) g') o (f (x) g) = (f' o f) (x) (g' o g) on the carrier. A lift    *)
(* composed with a tensor product of maps is the lift of the composites,     *)
(* [p,q] o (f (x) g) = [p o f,q o g] (TENSOR_RING_LIFT_MAP), and f (x) g     *)
(* depends only on f and g on the carriers (TENSOR_RING_MAP_EQ).             *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_map = new_definition
 `tensor_ring_map (r:A ring,s:B ring,t:C ring,s':D ring,t':E ring)
                  (h:A->B,k:A->C,h':A->D,k':A->E) (f:B->D,g:C->E) =
        tensor_ring_lift (r,s,t,tensor_ring (r,s',t') (h',k')) (h,k)
         (tensor_ring_inl (r,s',t') (h',k') o f,
          tensor_ring_inr (r,s',t') (h',k') o g)`;;

let TENSOR_RING_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g
        ==> algebra_homomorphism
             (r,tensor_ring (r,s,t) (h,k),tensor_ring (r,s',t') (h',k'))
             (tensor_ring_inl (r,s,t) (h,k) o h,
              tensor_ring_inl (r,s',t') (h',k') o h')
             (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                        (pure_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y) =
                       pure_tensor r
                        (algebra_module (r,s') h',algebra_module (r,t') k')
                        (f x) (g y)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                      (tensor_ring_inl (r,s,t) (h,k) x) =
                     tensor_ring_inl (r,s',t') (h',k') (f x)) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                      (tensor_ring_inr (r,s,t) (h,k) y) =
                     tensor_ring_inr (r,s',t') (h',k') (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s') (h':A->D) /\ ring_homomorphism(r,t') (k':A->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s',t') (h':A->D,k':A->E)`; `h:A->B`;
                 `k:A->C`; `tensor_ring_inl (r,s',t') (h':A->D,k':A->E) o h'`;
                 `tensor_ring_inl (r,s',t') (h':A->D,k':A->E) o (f:B->D)`;
                 `tensor_ring_inr (r,s',t') (h':A->D,k':A->E) o (g:C->E)`]
         TENSOR_RING_LIFT) THEN
  REWRITE_TAC[GSYM tensor_ring_map; o_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE;
                  ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                  ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TENSOR_RING_MUL_INL_INR THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; ring_homomorphism;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_TENSOR_RING_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r
               (algebra_module (r,s') h',algebra_module (r,t') k'))
             (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g))`,
  REPEAT STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`; `f:B->D`; `g:C->E`]
    TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM o CONJUNCT1) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_TARGET_EQ THEN
  ASM_SIMP_TAC[TENSOR_RING_ALGEBRA_MODULE]);;

let TENSOR_RING_MAP_TENSOR_MODULE_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g z.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z =
            tensor_module_map r
             (algebra_module (r,s) h,algebra_module (r,t) k)
             (algebra_module (r,s') h',algebra_module (r,t') k') f g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))` THEN
  ASM_SIMP_TAC[TENSOR_RING] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s':D ring) h',
                               algebra_module (r:A ring,t':E ring) k')` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`; `f:B->D`; `g:C->E`]
    TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s':D ring) h'`;
    `algebra_module (r:A ring,t':E ring) k'`; `f:B->D`; `g:C->E`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ETA_AX;
               ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM;
               MODULE_HOMOMORPHISM_TENSOR_RING_MAP] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let TENSOR_RING_MAP_AS_TENSOR_MODULE_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g
        ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) =
            tensor_module_map r
             (algebra_module (r,s) h,algebra_module (r,t) k)
             (algebra_module (r,s') h',algebra_module (r,t') k') f g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier(tensor_ring (r,s,t) (h:A->B,k:A->C))` THEN
  ASM_SIMP_TAC[TENSOR_RING_MAP_TENSOR_MODULE_MAP] THEN
  REWRITE_TAC[tensor_ring_map; TENSOR_RING_LIFT_EXTENSIONAL] THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[TENSOR_RING; tensor_module_map; TENSOR_LIFT_EXTENSIONAL]);;

let TENSOR_RING_MAP_ID = prove
 (`!r s t (h:A->B) (k:A->C) z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_map (r,s,t,s,t) (h,k,h,k) ((\x. x),(\y. y)) z = z`,
  SIMP_TAC[IMP_CONJ; TENSOR_RING] THEN
  SIMP_TAC[TENSOR_RING_MAP_AS_TENSOR_MODULE_MAP; ALGEBRA_HOMOMORPHISM_ID;
           TENSOR_MODULE_MAP_ID]);;

let TENSOR_RING_MAP_COMPOSE = prove
 (`!r s t s' t' s'' t'' (h:A->B) (k:A->C) (h':A->D) (k':A->E)
    (h'':A->P) (k'':A->Q) f g f' g' z.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        algebra_homomorphism (r,s',s'') (h',h'') f' /\
        algebra_homomorphism (r,t',t'') (k',k'') g' /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_map (r,s',t',s'',t'') (h',k',h'',k'') (f',g')
              (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z) =
            tensor_ring_map (r,s,t,s'',t'') (h,k,h'',k'') (f' o f,g' o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s'') (h:A->B,h'':A->P) (f' o (f:B->D)) /\
    algebra_homomorphism (r,t,t'') (k:A->C,k'':A->Q) (g' o (g:C->E))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))` THEN
  ASM_SIMP_TAC[TENSOR_RING; TENSOR_RING_MAP_AS_TENSOR_MODULE_MAP] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  MATCH_MP_TAC TENSOR_MODULE_MAP_COMPOSE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
               ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM]);;

let TENSOR_RING_LIFT_MAP = prove
 (`!r s t s' t' w (h:A->B) (k:A->C) (h':A->D) (k':A->E) (u:A->P) f g p q z.
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        algebra_homomorphism (r,s',w) (h',u) p /\
        algebra_homomorphism (r,t',w) (k',u) q /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_lift (r,s',t',w) (h',k') (p,q)
              (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z) =
            tensor_ring_lift (r,s,t,w) (h,k) (p o f,q o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`; `f:B->D`; `g:C->E`]
         TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':D ring`; `t':E ring`; `w:P ring`;
                 `h':A->D`; `k':A->E`; `u:A->P`; `p:D->P`; `q:E->P`]
         TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))` THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_UNIQUE THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC(o_THM :: mapfilter
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `tensor_ring (r,s',t') (h':A->D,k':A->E)` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let TENSOR_RING_MAP_EQ = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g f' g'.
        (!x. x IN ring_carrier s ==> f' x = f x) /\
        (!y. y IN ring_carrier t ==> g' y = g y)
        ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f',g') =
            tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_map] THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Extension and restriction of scalars for algebra maps. Let u: r -> w and  *)
(* v: w -> z be ring homomorphisms, so that z is an r-algebra through v o u, *)
(* and s (x)_r w a w-algebra through inr. An r-algebra map q from s to z     *)
(* extends to the w-algebra map [q,v] from s (x)_r w, which agrees with q on *)
(* inl (TENSOR_RING_LIFT_BASE_CHANGE); conversely a w-algebra map p from     *)
(* s (x)_r w to z gives the r-algebra map p o inl                            *)
(* (ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL).                           *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) p.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) p
        ==> algebra_homomorphism (r,s,z) (h,v o u)
                                 (p o tensor_ring_inl (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o (u:A->D)`] THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `w:D ring` THEN
    ASM_REWRITE_TAC[]]);;

let TENSOR_RING_LIFT_BASE_CHANGE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) q.
        ring_homomorphism(r,w) u /\ ring_homomorphism(w,z) v /\
        algebra_homomorphism (r,s,z) (h,v o u) q
        ==> algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
             (tensor_ring_inr (r,s,w) (h,u),v)
             (tensor_ring_lift (r,s,w,z) (h,u) (q,v)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_lift (r,s,w,z) (h,u) (q,v)
                      (tensor_ring_inl (r,s,w) (h,u) x) = q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `z:E ring`;
                 `h:A->B`; `u:A->D`; `(v:D->E) o (u:A->D)`;
                 `q:B->E`; `v:D->E`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_INR]);;

(* ------------------------------------------------------------------------- *)
(* The unit laws s (x) r ~= s and r (x) t ~= t, with inl, resp. inr, as the  *)
(* isomorphism. Here r is an algebra over itself through (\x. x).            *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_ISOMORPHISM_TENSOR_RING_RID = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> algebra_isomorphism
             (r,s,tensor_ring (r,s,r) (h,(\x. x)))
             (h,tensor_ring_inl (r,s,r) (h,(\x. x)) o h)
             (tensor_ring_inl (r,s,r) (h,(\x. x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `s:B ring`; `h:A->B`;
                 `\x:A. x`; `h:A->B`; `\x:B. x`; `h:A->B`]
                TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ALGEBRA_HOMOMORPHISM_ID;
               ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms;
                  o_THM] THEN
  EXISTS_TAC `tensor_ring_lift (r,s,r,s) (h:A->B,(\x:A. x)) ((\x:B. x),h)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `tensor_ring (r:A ring,s:B ring,r) (h:A->B,(\x:A. x))` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; TENSOR_RING_INL_INR] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `s:B ring` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; RING_HOMOMORPHISM_ID;
               ETA_AX]);;

let ALGEBRA_ISOMORPHISM_TENSOR_RING_LID = prove
 (`!r t (k:A->C).
        ring_homomorphism(r,t) k
        ==> algebra_isomorphism
             (r,t,tensor_ring (r,r,t) ((\x. x),k))
             (k,tensor_ring_inl (r,r,t) ((\x. x),k) o (\x. x))
             (tensor_ring_inr (r,r,t) ((\x. x),k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `t:C ring`; `t:C ring`; `\x:A. x`;
                 `k:A->C`; `k:A->C`; `k:A->C`; `\x:C. x`]
                TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ALGEBRA_HOMOMORPHISM_ID;
               ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms;
               o_THM; GSYM TENSOR_RING_INL_INR; RING_HOMOMORPHISM_ID] THEN
  EXISTS_TAC `tensor_ring_lift (r,r,t,t) ((\x:A. x),k:A->C) (k,(\x:C. x))` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR; RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `tensor_ring (r:A ring,r,t:C ring) ((\x:A. x),k:A->C)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; GSYM TENSOR_RING_INL_INR] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `t:C ring` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR; RING_HOMOMORPHISM_ID;
               ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Symmetry: s (x) t ~= t (x) s as r-algebras, with x (x) y |-> y (x) x. So  *)
(* t (x) s, a t-algebra through inl, and s (x) t, a t-algebra through inr,   *)
(* are isomorphic as t-algebras.                                             *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_ISOMORPHISM_TENSOR_RING_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ?f. algebra_isomorphism
                 (r,tensor_ring (r,s,t) (h,k),tensor_ring (r,t,s) (k,h))
                 (tensor_ring_inl (r,s,t) (h,k) o h,
                  tensor_ring_inl (r,t,s) (k,h) o k) f /\
                !x y. x IN ring_carrier s /\ y IN ring_carrier t
                      ==> f(pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y) =
                          pure_tensor r
                           (algebra_module (r,t) k,algebra_module (r,s) h)
                           y x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:C ring`; `s:B ring`;
    `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `k:A->C`; `h:A->B`;
    `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
    `tensor_ring_inr (r,s,t) (h:A->B,k:A->C)`;
    `tensor_ring_inl (r,s,t) (h:A->B,k:A->C)`] TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`;
    `tensor_ring (r,t,s) (k:A->C,h:A->B)`; `h:A->B`; `k:A->C`;
    `tensor_ring_inl (r,t,s) (k:A->C,h:A->B) o k`;
    `tensor_ring_inr (r,t,s) (k:A->C,h:A->B)`;
    `tensor_ring_inl (r,t,s) (k:A->C,h:A->B)`] TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `tensor_ring_lift (r,s,t,tensor_ring (r,t,s) (k,h)) (h:A->B,k:A->C)
      (tensor_ring_inr (r,t,s) (k,h),tensor_ring_inl (r,t,s) (k,h))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT;
    ASM_SIMP_TAC[TENSOR_RING_MUL_INR_INL]] THEN
  EXISTS_TAC
   `tensor_ring_lift (r,t,s,tensor_ring (r,s,t) (h,k)) (k:A->C,h:A->B)
      (tensor_ring_inr (r,s,t) (h,k),tensor_ring_inl (r,s,t) (h,k))` THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISMS th)
   with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `tensor_ring (r,t,s) (k:A->C,h:A->B)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> isomorphic_algebra
             (t,tensor_ring (r,t,s) (k,h),tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,t,s) (k,h),tensor_ring_inr (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `s:B ring`; `k:A->C`; `h:A->B`]
    ALGEBRA_ISOMORPHISM_TENSOR_RING_SYM) THEN
  ASM_REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:((C#B->A)->bool)->(B#C->A)->bool` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN
  REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Tensoring with a quotient: (s / j) (x) t ~= (s (x) t) / J as r-algebras,  *)
(* where J is the ideal of s (x) t generated by inl(j), with                 *)
(* (x mod j) (x) y |-> x (x) y mod J. Both maps come from the universal      *)
(* properties of the tensor ring and the quotient ring.                      *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_ISOMORPHISM_TENSOR_RING_QUOTIENT_RING = prove
 (`!r s t (h:A->B) (k:A->C) j.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_ideal s j
        ==> ?f. algebra_isomorphism
                 (r,tensor_ring (r,quotient_ring s j,t)
                                (ring_coset s j o h,k),
                  quotient_ring (tensor_ring (r,s,t) (h,k))
                   (ideal_generated (tensor_ring (r,s,t) (h,k))
                     (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)))
                 (tensor_ring_inl (r,quotient_ring s j,t)
                                  (ring_coset s j o h,k) o
                  ring_coset s j o h,
                  ring_coset (tensor_ring (r,s,t) (h,k))
                   (ideal_generated (tensor_ring (r,s,t) (h,k))
                     (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)) o
                  tensor_ring_inl (r,s,t) (h,k) o h) f /\
                !x y. x IN ring_carrier s /\ y IN ring_carrier t
                      ==> f(pure_tensor r
                             (algebra_module (r,quotient_ring s j)
                                             (ring_coset s j o h),
                              algebra_module (r,t) k)
                             (ring_coset s j x) y) =
                          ring_coset (tensor_ring (r,s,t) (h,k))
                           (ideal_generated (tensor_ring (r,s,t) (h,k))
                             (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j))
                           (pure_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `J = ideal_generated (tensor_ring (r,s,t) (h:A->B,k:A->C))
                        (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inr (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(s,quotient_ring s j) (ring_coset s (j:B->bool)) /\
    ring_homomorphism(r,quotient_ring s j) (ring_coset s j o (h:A->B)) /\
    ring_ideal (tensor_ring (r,s,t) (h:A->B,k:A->C)) J /\
    ring_homomorphism(tensor_ring (r,s,t) (h:A->B,k:A->C),
                      quotient_ring (tensor_ring (r,s,t) (h,k)) J)
                     (ring_coset (tensor_ring (r,s,t) (h,k)) J)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR; RING_IDEAL_IDEAL_GENERATED;
                 RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN j ==> x IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
    `j:B->bool`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inl (r,s,t) (h,k)`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; TENSOR_RING_INL] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; SUBSET; FORALL_IN_IMAGE; TENSOR_RING_INL];
    REWRITE_TAC[o_THM]] THEN
  ABBREV_TAC
   `f1 = ring_quotient_lift s (j:B->bool)
          (ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
           tensor_ring_inl (r,s,t) (h,k))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring s (j:B->bool)`; `t:C ring`;
    `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
    `ring_coset s j o (h:A->B)`; `k:A->C`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inl (r,s,t) (h,k) o h`;
    `f1:(B->bool)->((B#C->A)->bool)->bool`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inr (r,s,t) (h,k)`]
   TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL
   [ASSUM_LIST(fun thl -> ASM_SIMP_TAC
     (algebra_homomorphism :: o_THM :: GSYM TENSOR_RING_INL_INR ::
      mapfilter (MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM]] THEN
  ABBREV_TAC
   `p = tensor_ring_lift
         (r,quotient_ring s j,t,
          quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J)
         (ring_coset s j o h,k)
         (f1:(B->bool)->((B#C->A)->bool)->bool,
          ring_coset (tensor_ring (r,s,t) (h,k)) J o
          tensor_ring_inr (r,s,t) (h,k))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `quotient_ring s (j:B->bool)`;
    `t:C ring`; `h:A->B`; `k:A->C`; `ring_coset s j o (h:A->B)`; `k:A->C`;
    `ring_coset s (j:B->bool)`; `\y:C. y`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID; algebra_homomorphism; o_THM] THEN
  ABBREV_TAC
   `p0 = tensor_ring_map (r,s,t,quotient_ring s j,t)
          (h:A->B,k:A->C,ring_coset s j o h,k)
          (ring_coset s (j:B->bool),(\y:C. y))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tensor_ring (r,s,t) (h:A->B,k:A->C)`;
    `tensor_ring (r,quotient_ring s j,t) (ring_coset s j o (h:A->B),k:A->C)`;
    `J:((B#C->A)->bool)->bool`;
    `p0:((B#C->A)->bool)->(((B->bool)#C->A)->bool)`]
   RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[TENSOR_RING_INL] THEN
    SUBGOAL_THEN `ring_coset s j (x:B) = ring_0(quotient_ring s j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ABBREV_TAC
     `q = ring_quotient_lift (tensor_ring (r,s,t) (h:A->B,k:A->C)) J
           (p0:((B#C->A)->bool)->(((B->bool)#C->A)->bool))` THEN
    STRIP_TAC] THEN
  EXISTS_TAC `p:(((B->bool)#C->A)->bool)->((B#C->A)->bool)->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_RING_HOMOMORPHISM) THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (algebra_isomorphism :: ring_isomorphism :: ring_isomorphisms :: o_THM ::
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE :: GSYM TENSOR_RING_MUL_INL_INR ::
    TENSOR_RING_INL :: TENSOR_RING_INR ::
    mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
    mapfilter (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
  EXISTS_TAC `q:(((B#C->A)->bool)->bool)->(((B->bool)#C->A)->bool)` THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THENL
   [EXISTS_TAC
     `tensor_ring (r,quotient_ring s j,t)
                  (ring_coset s j o (h:A->B),k:A->C)`;
    EXISTS_TAC `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`] THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (RING_HOMOMORPHISM_ID :: QUOTIENT_RING_CARRIER :: FORALL_IN_GSPEC ::
    TENSOR_RING_INL :: TENSOR_RING_INR :: ETA_AX :: mapfilter (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THENL
   [EXISTS_TAC `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
    EXISTS_TAC
     `tensor_ring (r,quotient_ring s j,t)
                  (ring_coset s j o (h:A->B),k:A->C)`] THEN
  ASM_REWRITE_TAC[]);;

let ISOMORPHIC_ALGEBRA_TENSOR_RING_QUOTIENT_RING = prove
 (`!r s t (h:A->B) (k:A->C) j.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_ideal s j
        ==> isomorphic_algebra
             (r,tensor_ring (r,quotient_ring s j,t) (ring_coset s j o h,k),
              quotient_ring (tensor_ring (r,s,t) (h,k))
               (ideal_generated (tensor_ring (r,s,t) (h,k))
                 (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)))
             (tensor_ring_inl (r,quotient_ring s j,t)
                              (ring_coset s j o h,k) o
              ring_coset s j o h,
              ring_coset (tensor_ring (r,s,t) (h,k))
               (ideal_generated (tensor_ring (r,s,t) (h,k))
                 (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)) o
              tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP ALGEBRA_ISOMORPHISM_TENSOR_RING_QUOTIENT_RING) THEN
  REWRITE_TAC[isomorphic_algebra] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization as base change: for an r-algebra h: r -> s and a             *)
(* multiplicative system S of r, (S^-1 r) (x) s ~= (h S)^-1 s as r-algebras, *)
(* with (c/1) (x) x |-> (h(c) x)/1.                                          *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_ISOMORPHISM_TENSOR_RING_LOCALIZATION = prove
 (`!r s (h:A->B) S.
        ring_homomorphism(r,s) h /\ ring_multsys r S
        ==> ?f. algebra_isomorphism
                 (r,tensor_ring (r,ring_localization r S,s)
                                (ring_fractionate r S,h),
                  ring_localization s (IMAGE h S))
                 (tensor_ring_inl (r,ring_localization r S,s)
                                  (ring_fractionate r S,h) o
                  ring_fractionate r S,
                  ring_fractionate s (IMAGE h S) o h) f /\
                !c x. c IN ring_carrier r /\ x IN ring_carrier s
                      ==> f(pure_tensor r
                             (algebra_module (r,ring_localization r S)
                                             (ring_fractionate r S),
                              algebra_module (r,s) h)
                             (ring_fractionate r S c) x) =
                          ring_fractionate s (IMAGE h S) (ring_mul s (h c) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,ring_localization r S)
                     (ring_fractionate r (S:A->bool)) /\
    ring_homomorphism(s,ring_localization s (IMAGE h S))
                     (ring_fractionate s (IMAGE (h:A->B) S)) /\
    ring_homomorphism
     (ring_localization r S,
      tensor_ring (r,ring_localization r S,s) (ring_fractionate r S,h))
     (tensor_ring_inl (r,ring_localization r S,s)
                      (ring_fractionate r (S:A->bool),h:A->B)) /\
    ring_homomorphism
     (s,tensor_ring (r,ring_localization r S,s) (ring_fractionate r S,h))
     (tensor_ring_inr (r,ring_localization r S,s)
                      (ring_fractionate r (S:A->bool),h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE;
                 RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN S ==> c IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `S:A->bool`; `ring_localization s (IMAGE (h:A->B) S)`;
    `ring_fractionate s (IMAGE (h:A->B) S) o h`]
   RING_LOCALIZATION_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    DISCH_THEN(X_CHOOSE_THEN `l:((A#A)->bool)->((B#B)->bool)`
      (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM]))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (S:A->bool)`; `s:B ring`;
    `ring_localization s (IMAGE (h:A->B) S)`;
    `ring_fractionate r (S:A->bool)`; `h:A->B`;
    `ring_fractionate s (IMAGE (h:A->B) S) o h`;
    `l:((A#A)->bool)->((B#B)->bool)`;
    `ring_fractionate s (IMAGE (h:A->B) S)`]
   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  ABBREV_TAC
   `p = tensor_ring_lift
         (r,ring_localization r S,s,ring_localization s (IMAGE h S))
         (ring_fractionate r (S:A->bool),h:A->B)
         (l:((A#A)->bool)->((B#B)->bool),
          ring_fractionate s (IMAGE h S))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `IMAGE (h:A->B) S`;
    `tensor_ring (r,ring_localization r S,s)
                 (ring_fractionate r (S:A->bool),h:A->B)`;
    `tensor_ring_inr (r,ring_localization r S,s)
                     (ring_fractionate r (S:A->bool),h:A->B)`]
   RING_LOCALIZATION_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM TENSOR_RING_INL_INR] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_localization r (S:A->bool)` THEN
    ASM_SIMP_TAC[RING_UNIT_FRACTIONATE];
    DISCH_THEN(X_CHOOSE_THEN
      `q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(ring_localization r (S:A->bool))
        ==> (q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool))
             ((l:((A#A)->bool)->((B#B)->bool)) u) =
            tensor_ring_inl (r,ring_localization r S,s)
                            (ring_fractionate r S,h:A->B) u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LOCALIZATION_HOMOMORPHISM_UNIQUE THEN
    EXISTS_TAC `tensor_ring (r,ring_localization r S,s)
                            (ring_fractionate r (S:A->bool),h:A->B)` THEN
    ASSUM_LIST(fun thl -> ASM_SIMP_TAC
     (TENSOR_RING_INL_INR :: ETA_AX :: mapfilter (MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `ring_localization s (IMAGE (h:A->B) S)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `p:((((A#A)->bool)#B->A)->bool)->((B#B)->bool)` THEN
  ASSUM_LIST(fun thl -> ASM_SIMP_TAC
   (algebra_isomorphism :: ring_isomorphism :: ring_isomorphisms :: o_THM ::
    RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE ::
    mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
    mapfilter (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) thl)) THEN
  EXISTS_TAC `q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
    EXISTS_TAC `tensor_ring (r,ring_localization r S,s)
                            (ring_fractionate r (S:A->bool),h:A->B)`;
    MATCH_MP_TAC RING_LOCALIZATION_HOMOMORPHISM_UNIQUE THEN
    EXISTS_TAC `ring_localization s (IMAGE (h:A->B) S)`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THENL
   [EXISTS_TAC `ring_localization s (IMAGE (h:A->B) S)`;
    EXISTS_TAC `tensor_ring (r,ring_localization r S,s)
                            (ring_fractionate r (S:A->bool),h:A->B)`] THEN
  ASM_REWRITE_TAC[]);;

let ISOMORPHIC_ALGEBRA_TENSOR_RING_LOCALIZATION = prove
 (`!r s (h:A->B) S.
        ring_homomorphism(r,s) h /\ ring_multsys r S
        ==> isomorphic_algebra
             (r,tensor_ring (r,ring_localization r S,s)
                            (ring_fractionate r S,h),
              ring_localization s (IMAGE h S))
             (tensor_ring_inl (r,ring_localization r S,s)
                              (ring_fractionate r S,h) o
              ring_fractionate r S,
              ring_fractionate s (IMAGE h S) o h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP ALGEBRA_ISOMORPHISM_TENSOR_RING_LOCALIZATION) THEN
  REWRITE_TAC[isomorphic_algebra] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two more isomorphisms of algebras. Base change is transitive: for a       *)
(* t-algebra m: t -> u,                                                      *)
(*   (s (x)_r t) (x)_t u ~= s (x)_r u                                        *)
(* as t-algebras, where s (x)_r t is a t-algebra through inr and s (x)_r u   *)
(* through inr o m. Base change of a presentation:                           *)
(*   s (x)_r r[X_v]/(ps) ~= s[X_v]/(h ps)                                    *)
(* as s-algebras, where h ps is the set of the polynomials of ps with h      *)
(* applied to the coefficients. In both cases the isomorphism is a lift, and *)
(* its inverse comes from the universal property of the other side           *)
(* (ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT).                                   *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_ALGEBRA_TENSOR_RING_CANCEL = prove
 (`!r s t u (h:A->B) (k:A->C) (m:C->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(t,u) m
        ==> isomorphic_algebra
             (t,tensor_ring (t,tensor_ring (r,s,t) (h,k),u)
                            (tensor_ring_inr (r,s,t) (h,k),m),
              tensor_ring (r,s,u) (h,m o k))
             (tensor_ring_inr (t,tensor_ring (r,s,t) (h,k),u)
                              (tensor_ring_inr (r,s,t) (h,k),m) o m,
              tensor_ring_inr (r,s,u) (h,m o k) o m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,u) ((m:C->D) o (k:A->C))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ABBREV_TAC `il = tensor_ring_inl (r,s,t) (h:A->B,k:A->C)` THEN
  ABBREV_TAC `ir = tensor_ring_inr (r,s,t) (h:A->B,k:A->C)` THEN
  ABBREV_TAC `st = tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN
  ABBREV_TAC `jl = tensor_ring_inl (r,s,u) (h:A->B,(m:C->D) o (k:A->C))` THEN
  ABBREV_TAC `jr = tensor_ring_inr (r,s,u) (h:A->B,(m:C->D) o (k:A->C))` THEN
  ABBREV_TAC `su = tensor_ring (r,s,u) (h:A->B,(m:C->D) o (k:A->C))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,st) (il:B->(B#C->A)->bool) /\
    ring_homomorphism(t,st) (ir:C->(B#C->A)->bool) /\
    ring_homomorphism(s,su) (jl:B->(B#D->A)->bool) /\
    ring_homomorphism(u,su) (jr:D->(B#D->A)->bool) /\
    (!a:A. a IN ring_carrier r ==> il(h a:B) = ir(k a:C)) /\
    (!a:A. a IN ring_carrier r ==> jl(h a:B) = jr((m:C->D)(k a))) /\
    (!x:B. x IN ring_carrier s ==> il x IN ring_carrier st) /\
    (!y:C. y IN ring_carrier t ==> (m:C->D) y IN ring_carrier u)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["il"; "ir"; "st"; "jl"; "jr"; "su"] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR; TENSOR_RING_INL_INR;
                 TENSOR_RING_INL; o_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `ul = tensor_ring_inl (t,st,u)
    (ir:C->(B#C->A)->bool,m:C->D)` THEN
  ABBREV_TAC `ur = tensor_ring_inr (t,st,u)
    (ir:C->(B#C->A)->bool,m:C->D)` THEN
  ABBREV_TAC `stu = tensor_ring (t,st,u) (ir:C->(B#C->A)->bool,m:C->D)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(st,stu)
      (ul:((B#C->A)->bool)->(((B#C->A)->bool)#D->C)->bool) /\
    ring_homomorphism(u,stu) (ur:D->(((B#C->A)->bool)#D->C)->bool) /\
    (!y:C. y IN ring_carrier t
           ==> ul(ir y:(B#C->A)->bool) = ur((m:C->D) y))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ul"; "ur"; "stu"] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR; TENSOR_RING_INL_INR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `su:((B#D->A)->bool)ring`;
    `h:A->B`; `k:A->C`; `(jl:B->(B#D->A)->bool) o (h:A->B)`;
    `jl:B->(B#D->A)->bool`; `(jr:D->(B#D->A)->bool) o (m:C->D)`]
   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ABBREV_TAC `p = tensor_ring_lift (r,s,t,su) (h:A->B,k:A->C)
    (jl:B->(B#D->A)->bool,(jr:D->(B#D->A)->bool) o (m:C->D))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `u:D ring`;
    `stu:((((B#C->A)->bool)#D->C)->bool)ring`;
    `h:A->B`; `(m:C->D) o (k:A->C)`;
    `(ul:((B#C->A)->bool)->(((B#C->A)->bool)#D->C)->bool) o il o (h:A->B)`;
    `(ul:((B#C->A)->bool)->(((B#C->A)->bool)#D->C)->bool) o
     (il:B->(B#C->A)->bool)`;
    `ur:D->(((B#C->A)->bool)#D->C)->bool`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `q = tensor_ring_lift (r,s,u,stu) (h:A->B,(m:C->D) o (k:A->C))
    ((ul:((B#C->A)->bool)->(((B#C->A)->bool)#D->C)->bool) o
     (il:B->(B#C->A)->bool),ur)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (t,st,su)
      (ir:C->(B#C->A)->bool,(jr:D->(B#D->A)->bool) o (m:C->D)) p /\
    algebra_homomorphism (t,u,su) (m,jr o m) jr`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[algebra_homomorphism; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`t:C ring`; `st:((B#C->A)->bool)ring`; `u:D ring`;
    `su:((B#D->A)->bool)ring`; `ir:C->(B#C->A)->bool`; `m:C->D`;
    `(jr:D->(B#D->A)->bool) o (m:C->D)`;
    `p:((B#C->A)->bool)->(B#D->A)->bool`; `jr:D->(B#D->A)->bool`]
   TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL
   [`t:C ring`; `st:((B#C->A)->bool)ring`; `u:D ring`;
    `su:((B#D->A)->bool)ring`; `ir:C->(B#C->A)->bool`; `m:C->D`;
    `(jr:D->(B#D->A)->bool) o (m:C->D)`;
    `p:((B#C->A)->bool)->(B#D->A)->bool`; `jr:D->(B#D->A)->bool`;
    `q:((B#D->A)->bool)->(((B#C->A)->bool)#D->C)->bool`]
   ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = tensor_ring_lift (t,st,u,su) (ir:C->(B#C->A)->bool,m:C->D)
    (p:((B#C->A)->bool)->(B#D->A)->bool,jr:D->(B#D->A)->bool)` THEN
  DISCH_THEN(LABEL_TAC "crit") THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[o_THM] o
    GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
  REWRITE_TAC[isomorphic_algebra] THEN
  EXISTS_TAC `l:((((B#C->A)->bool)#D->C)->bool)->(B#D->A)->bool` THEN
  REMOVE_THEN "crit" MP_TAC THEN ANTS_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[algebra_isomorphism; o_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]] THEN
  CONJ_TAC THENL [EXPAND_TAC "st"; EXPAND_TAC "su"] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THENL
   [EXISTS_TAC `stu:((((B#C->A)->bool)#D->C)->bool)ring`;
    EXISTS_TAC `su:((B#D->A)->bool)ring`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THENL
   [EXISTS_TAC `su:((B#D->A)->bool)ring`;
    EXISTS_TAC `stu:((((B#C->A)->bool)#D->C)->bool)ring`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let ISOMORPHIC_ALGEBRA_TENSOR_RING_POLY_QUOTIENT = prove
 (`!r s (h:A->B) (v:V->bool) ps.
        ring_homomorphism(r,s) h /\ ps SUBSET ring_carrier(poly_ring r v)
        ==> isomorphic_algebra
             (s,tensor_ring (r,s,poly_quotient r v ps)
                            (h,poly_quotient_const r v ps),
              poly_quotient s v (IMAGE (\p. h o p) ps))
             (tensor_ring_inl (r,s,poly_quotient r v ps)
                              (h,poly_quotient_const r v ps),
              poly_quotient_const s v (IMAGE (\p. h o p) ps))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ps' = IMAGE (\p. (h:A->B) o p) (ps:((V->num)->A)->bool)` THEN
  MP_TAC(ISPECL [`s:B ring`; `v:V->bool`; `ps':((V->num)->B)->bool`]
    POLY_QUOTIENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V->bool`; `ps:((V->num)->A)->bool`]
    POLY_QUOTIENT) THEN
  MP_TAC(ISPECL [`s:B ring`; `v:V->bool`; `ps':((V->num)->B)->bool`]
    POLY_QUOTIENT_RELATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V->bool`; `ps:((V->num)->A)->bool`]
    POLY_QUOTIENT_RELATION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_quotient s v (ps':((V->num)->B)->bool)`;
    `v:V->bool`; `ps:((V->num)->A)->bool`;
    `poly_quotient_const s v (ps':((V->num)->B)->bool) o (h:A->B)`;
    `poly_quotient_var s v (ps':((V->num)->B)->bool)`]
   POLY_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `tensor_ring (r,s,poly_quotient r v (ps:((V->num)->A)->bool))
                 (h:A->B,poly_quotient_const r v ps)`;
    `v:V->bool`; `ps':((V->num)->B)->bool`;
    `tensor_ring_inl (r,s,poly_quotient r v (ps:((V->num)->A)->bool))
                     (h:A->B,poly_quotient_const r v ps)`;
    `tensor_ring_inr (r,s,poly_quotient r v (ps:((V->num)->A)->bool))
                     (h:A->B,poly_quotient_const r v ps) o
     poly_quotient_var r v ps`] POLY_QUOTIENT_LIFT) THEN
  ABBREV_TAC `t = poly_quotient r v (ps:((V->num)->A)->bool)` THEN
  ABBREV_TAC `c = poly_quotient_const r v (ps:((V->num)->A)->bool)` THEN
  ABBREV_TAC `x = poly_quotient_var r v (ps:((V->num)->A)->bool)` THEN
  ABBREV_TAC `w = poly_quotient s v (ps':((V->num)->B)->bool)` THEN
  ABBREV_TAC `b = poly_quotient_const s v (ps':((V->num)->B)->bool)` THEN
  ABBREV_TAC `y = poly_quotient_var s v (ps':((V->num)->B)->bool)` THEN
  ABBREV_TAC `q = poly_quotient_lift
    (s,tensor_ring (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)) v ps'
    (tensor_ring_inl (r,s,t) (h,c))
    (tensor_ring_inr (r,s,t) (h,c) o (x:V->((V->num)->A)->bool))` THEN
  ABBREV_TAC `g = poly_quotient_lift (r,w) v (ps:((V->num)->A)->bool)
    (b o (h:A->B)) (y:V->((V->num)->B)->bool)` THEN
  DISCH_THEN(LABEL_TAC "q") THEN DISCH_THEN(LABEL_TAC "g") THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,c))
      (tensor_ring_inl (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,c))
      (tensor_ring_inr (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)) /\
    ring_homomorphism(r,w) ((b:B->((V->num)->B)->bool) o (h:A->B)) /\
    (!a. a IN ring_carrier r ==> h a IN ring_carrier s) /\
    (!p:(V->num)->A. p IN ps
         ==> p IN ring_carrier(poly_ring r v) /\
             h o p IN ring_carrier(poly_ring s v) /\
             (h:A->B) o p IN ps')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `v:V->bool`]
      RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "g" MP_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM POLY_EXTEND_COMPOSE_COEFFS]; STRIP_TAC] THEN
  REMOVE_THEN "q" MP_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM; TENSOR_RING_INR] THEN EXPAND_TAC "ps'" THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(V->num)->A` THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_COMPOSE_COEFFS] THEN
    TRANS_TAC EQ_TRANS
     `poly_extend (r,tensor_ring (r,s,t) (h,c))
        (tensor_ring_inr (r,s,t) (h:A->B,c:A->((V->num)->A)->bool) o c)
        (tensor_ring_inr (r,s,t) (h,c) o x) (p:(V->num)->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `v:V->bool` THEN
      ASM_SIMP_TAC[o_THM; TENSOR_RING_INL_INR; TENSOR_RING_INR];
      MP_TAC(ISPECL
       [`r:A ring`; `t:(((V->num)->A)->bool)ring`;
        `tensor_ring (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)`;
        `c:A->((V->num)->A)->bool`; `v:V->bool`; `x:V->((V->num)->A)->bool`;
        `tensor_ring_inr (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)`;
        `p:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,w)
     (h:A->B,(b:B->((V->num)->B)->bool) o h) b`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[algebra_homomorphism; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:(((V->num)->A)->bool)ring`;
    `w:(((V->num)->B)->bool)ring`; `h:A->B`; `c:A->((V->num)->A)->bool`;
    `(b:B->((V->num)->B)->bool) o (h:A->B)`; `b:B->((V->num)->B)->bool`;
    `g:(((V->num)->A)->bool)->((V->num)->B)->bool`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (REWRITE_RULE[o_THM] (GEN_REWRITE_RULE I [algebra_homomorphism] th))
   with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[isomorphic_algebra] THEN
  EXISTS_TAC
   `tensor_ring_lift (r,s,t,w) (h:A->B,c:A->((V->num)->A)->bool)
      (b:B->((V->num)->B)->bool,g)` THEN
  SUBGOAL_THEN
   `algebra_isomorphism (r,tensor_ring (r,s,t) (h,c),w)
     (tensor_ring_inl (r,s,t) (h:A->B,c:A->((V->num)->A)->bool) o h,b o h)
     (tensor_ring_lift (r,s,t,w) (h,c) (b:B->((V->num)->B)->bool,g))`
  MP_TAC THENL
   [MATCH_MP_TAC ALGEBRA_ISOMORPHISM_TENSOR_RING_LIFT THEN
    EXISTS_TAC `q:(((V->num)->B)->bool)->(B#(((V->num)->A)->bool)->A)->bool`;
    ASM_SIMP_TAC[algebra_isomorphism]] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "t" THEN
    MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_POLY_QUOTIENT THEN
    EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)`;
    EXPAND_TAC "w" THEN
    MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_POLY_QUOTIENT THEN
    EXISTS_TAC `w:(((V->num)->B)->bool)ring`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; o_THM; TENSOR_RING_INL_INR;
               ETA_AX] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THENL
   [EXISTS_TAC `w:(((V->num)->B)->bool)ring`;
    EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,c:A->((V->num)->A)->bool)`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Base change: s (x) t is an s-algebra through inl, and its s-module is the *)
(* base change of the r-module of t. Finite and finite-type algebras are     *)
(* stable under base change.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_isomorphism s
             (algebra_module (s,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k)),
              base_change_module (r,s) h (algebra_module (r,t) k))
             (\z. z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_ALGEBRA_MODULE;
               RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  REWRITE_TAC[module_homomorphism;
              ALGEBRA_MODULE; BASE_CHANGE_MODULE] THEN
  SUBGOAL_THEN
   `FST(algebra_module (s:B ring,tensor_ring (r,s,t) ((h:A->B),(k:A->C)))
                       (tensor_ring_inl (r,s,t) (h,k))) =
    FST(tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUPS_EQ; ALGEBRA_MODULE; TENSOR_RING]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM_ID; GROUP_HOMOMORPHISM_ID] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `z:(B#C->A)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `FST(algebra_module (r:A ring,t:C ring) (k:A->C))`;
                 `SND(algebra_module (r:A ring,t:C ring) (k:A->C))`; `a:B`]
                BASE_CHANGE_MODULE_ACTION) THEN
  ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[module_bilinear] o
             CONJUNCT1) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN
    ring_carrier(tensor_ring (r,s,t) ((h:A->B),(k:A->C)))` THEN
  ASM_SIMP_TAC[TENSOR_RING; tensor_ring_inl] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; PURE_TENSOR_IN_CARRIER; ETA_AX] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let FINITE_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ finite_algebra (r,t) k
        ==> finite_algebra (s,tensor_ring (r,s,t) (h,k))
                           (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `algebra_module (s:B ring,tensor_ring (r:A ring,s,t:C ring)
                                (h:A->B,k:A->C))
                    (tensor_ring_inl (r,s,t) (h,k))`;
    `base_change_module (r:A ring,s:B ring) h
                        (algebra_module (r,t:C ring) (k:A->C))`]
   ISOMORPHIC_MODULE_FINITE_GENERATION) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_TENSOR_RING_INL;
               MODULE_BASE_CHANGE_MODULE;
               FINITELY_GENERATED_BASE_CHANGE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING]);;

let FINITE_TYPE_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ finite_type_algebra (r,t) k
        ==> finite_type_algebra (s,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  EXISTS_TAC `IMAGE (tensor_ring_inr (r,s,t) (h:A->B,k:A->C)) c` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `t:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `ring_carrier s:B->bool`;
                 `IMAGE (k:A->C) (ring_carrier r) UNION c`]
    TENSOR_RING_SUBRING_GENERATED_GENERATORS) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o] THEN
  SUBGOAL_THEN
   `IMAGE (tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o k) (ring_carrier r) =
    IMAGE (tensor_ring_inl (r,s,t) (h,k) o h) (ring_carrier r)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TENSOR_RING_INL_INR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_o] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier s`
  MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite and finite-type algebras are closed under tensor products.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        finite_algebra (r,s) h /\ finite_algebra (r,t) k
        ==> finite_algebra (r,tensor_ring (r,s,t) (h,k))
                           (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN
  EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_ALGEBRA_BASE_CHANGE THEN
  ASM_MESON_TAC[FINITE_ALGEBRA_IMP_RING_HOMOMORPHISM]);;

let FINITE_TYPE_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        finite_type_algebra (r,s) h /\ finite_type_algebra (r,t) k
        ==> finite_type_algebra (r,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_TYPE_ALGEBRA_TRANS THEN
  EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_TYPE_ALGEBRA_BASE_CHANGE THEN
  ASM_MESON_TAC[FINITE_TYPE_ALGEBRA_IMP_RING_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Base change on the right. The two theorems on base change above change    *)
(* the base of the right factor t along h: r -> s, which gives the s-algebra *)
(* s (x)_r t through inl. Here the new base w is the right factor of         *)
(* s (x)_r w, which is a w-algebra through inr; the symmetry of the tensor   *)
(* product transfers finiteness and finite type, and as a w-module s (x)_r w *)
(* is the base change of s.                                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        finite_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> finite_algebra (w,tensor_ring (r,s,w) (h,u))
                           (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_algebra]) THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`]
   ISOMORPHIC_ALGEBRA_FINITENESS) THEN
  ASM_SIMP_TAC[FINITE_ALGEBRA_BASE_CHANGE;
               ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM]);;

let FINITE_TYPE_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        finite_type_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> finite_type_algebra (w,tensor_ring (r,s,w) (h,u))
                                (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITE_TYPE_ALGEBRA_IMP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`]
   ISOMORPHIC_ALGEBRA_FINITE_TYPE) THEN
  ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_BASE_CHANGE;
               ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM]);;

let ISOMORPHIC_MODULE_BASE_CHANGE_TENSOR_RING_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u
        ==> isomorphic_module w
             (algebra_module (w,tensor_ring (r,s,w) (h,u))
                             (tensor_ring_inr (r,s,w) (h,u)),
              base_change_module (r,w) u (algebra_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`;
    `algebra_module (w,tensor_ring (r,s,w) (h,u))
                    (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`;
    `algebra_module (w,tensor_ring (r,w,s) (u,h))
                    (tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h))`;
    `base_change_module (r,w:D ring) (u:A->D)
     (algebra_module (r:A ring,s:B ring) h)`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`]
      ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM) THEN
    ASM_REWRITE_TAC[isomorphic_algebra] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:((D#B->A)->bool)->(B#D->A)->bool`) THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN EXISTS_TAC
     `f:((D#B->A)->bool)->(B#D->A)->bool` THEN
    MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN EXISTS_TAC
     `\z:(D#B->A)->bool. z` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Flat algebras: h: r -> s is flat when algebra_module (r,s) h is a flat    *)
(* r-module. The identity, polynomial rings, the quotients r[x]/(d) for d    *)
(* with unit leading coefficient (both are free as modules) and              *)
(* localizations are flat. Flatness is invariant under isomorphism of        *)
(* algebras (ISOMORPHIC_ALGEBRA_FLATNESS) and depends on the structure map   *)
(* only through its values on the carrier of r (FLAT_ALGEBRA_EQ). Tensoring  *)
(* with a flat algebra preserves monomorphisms of modules. The tensor        *)
(* product of two monomorphisms of modules u: M -> M' and v: N -> N' is a    *)
(* monomorphism when N and M' are flat, and also when M and N' are           *)
(* (MODULE_MONOMORPHISM_TENSOR_MODULE_MAP of Algebra/flat.ml); so for        *)
(* monomorphisms f: s -> s' and g: t -> t' of r-algebras with t and s' flat, *)
(* or with s and t' flat, f (x) g is a monomorphism of rings                 *)
(* (RING_MONOMORPHISM_TENSOR_RING_MAP).                                      *)
(* ------------------------------------------------------------------------- *)

let flat_algebra = new_definition
 `flat_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\ flat_module r (algebra_module (r,s) h)`;;

let FLAT_ALGEBRA_IMP_RING_HOMOMORPHISM = prove
 (`!r s (h:A->B). flat_algebra (r,s) h ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[flat_algebra]);;

let FLAT_ALGEBRA_IMP_FLAT_MODULE = prove
 (`!r s (h:A->B).
        flat_algebra (r,s) h ==> flat_module r (algebra_module (r,s) h)`,
  SIMP_TAC[flat_algebra]);;

let FLAT_ALGEBRA_ID = prove
 (`!r:A ring. flat_algebra (r,r) (\x. x)`,
  GEN_TAC THEN REWRITE_TAC[flat_algebra; RING_HOMOMORPHISM_ID] THEN
  SUBGOAL_THEN `algebra_module (r:A ring,r) (\x. x) = ring_module r`
  SUBST1_TAC THENL
   [REWRITE_TAC[algebra_module; ring_module; ETA_AX];
    REWRITE_TAC[FLAT_MODULE_RING_MODULE]]);;

let FLAT_ALGEBRA_POLY_RING = prove
 (`!(r:A ring) (s:V->bool). flat_algebra (r,poly_ring r s) (poly_const r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[flat_algebra; RING_HOMOMORPHISM_POLY_CONST] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) {m:V->num | monomial s m}`;
    `algebra_module (r:A ring,poly_ring r (s:V->bool)) (poly_const r)`]
   ISOMORPHIC_MODULE_FLATNESS) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  EXISTS_TAC
   `\c:(V->num)->A. \m:V->num. if monomial s m then c m else ring_0 r` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_FREE_POLY_RING]);;

let FLAT_ALGEBRA_QUOTIENT_POLY_RING = prove
 (`!(r:A ring) d.
     d IN ring_carrier(poly_ring r (:1)) /\
     ring_unit r (coeff (poly_deg r d) d)
     ==> flat_algebra
          (r,quotient_ring (poly_ring r (:1))
                           (ideal_generated (poly_ring r (:1)) {d}))
          (ring_coset (poly_ring r (:1))
                      (ideal_generated (poly_ring r (:1)) {d}) o
           poly_const r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_algebra] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
    SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_RING_COSET;
             RING_IDEAL_IDEAL_GENERATED];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring) {k | k < poly_deg r (d:(1->num)->A)}`;
    `algebra_module
      (r:A ring,
       quotient_ring (poly_ring r (:1))
                     (ideal_generated (poly_ring r (:1)) {d}))
      (ring_coset (poly_ring r (:1))
                  (ideal_generated (poly_ring r (:1)) {d}) o
       poly_const r)`]
   ISOMORPHIC_MODULE_FLATNESS) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  MP_TAC(SPECL [`r:A ring`; `d:(1->num)->A`]
    MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let FLAT_ALGEBRA_LOCALIZATION = prove
 (`!r (S:A->bool).
        ring_multsys r S
        ==> flat_algebra (r,ring_localization r S) (ring_fractionate r S)`,
  SIMP_TAC[flat_algebra; RING_HOMOMORPHISM_FRACTIONATE;
           FLAT_MODULE_RING_LOCALIZATION]);;

let ISOMORPHIC_ALGEBRA_FLATNESS = prove
 (`!r s t (h:A->B) (k:A->C).
        isomorphic_algebra (r,s,t) (h,k)
        ==> (flat_algebra (r,s) h <=> flat_algebra (r,t) k)`,
  REWRITE_TAC[isomorphic_algebra; flat_algebra] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRA_HOMOMORPHISM_IMP_SOURCE_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_FLATNESS THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `f:B->C` THEN
  MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let FLAT_ALGEBRA_EQ = prove
 (`!r s (h:A->B) h'.
        flat_algebra (r,s) h /\ (!x. x IN ring_carrier r ==> h' x = h x)
        ==> flat_algebra (r,s) h'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FLAT_ALGEBRA_IMP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h':A->B`]
    ISOMORPHIC_ALGEBRA_FLATNESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  EXISTS_TAC `\x:B. x` THEN ASM_SIMP_TAC[RING_ISOMORPHISM_ID]);;

let FLAT_ALGEBRA_TENSOR_MONOMORPHISM = prove
 (`!r s (h:A->B) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_algebra (r,s) h /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (algebra_module (r,s) h,N'),
              tensor_module r (algebra_module (r,s) h,N))
             (tensor_module_map r (algebra_module (r,s) h,N')
                                  (algebra_module (r,s) h,N) (\x. x) u)`,
  REWRITE_TAC[flat_algebra] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]);;

let RING_MONOMORPHISM_TENSOR_RING_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        (flat_algebra (r,t) k /\ flat_algebra (r,s') h' \/
         flat_algebra (r,s) h /\ flat_algebra (r,t') k') /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        ring_monomorphism(s,s') f /\ ring_monomorphism(t,t') g
        ==> ring_monomorphism
             (tensor_ring (r,s,t) (h,k),tensor_ring (r,s',t') (h',k'))
             (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\ ring_homomorphism(r,t) (k:A->C) /\
    ring_homomorphism(r,s') (h':A->D) /\ ring_homomorphism(r,t') (k':A->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_IMP_SOURCE_STRUCTURE;
                ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ring_monomorphism])) THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`;
                   `t':E ring`; `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`;
                   `f:B->D`; `g:C->E`] TENSOR_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism r
     (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
      tensor_module r (algebra_module (r,s') h',algebra_module (r,t') k'))
     (tensor_module_map r
       (algebra_module (r,s) (h:A->B),algebra_module (r,t) (k:A->C))
       (algebra_module (r,s') (h':A->D),algebra_module (r,t') (k':A->E))
       (f:B->D) (g:C->E))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN
     (STRIP_ASSUME_TAC o REWRITE_RULE[flat_algebra])) THEN
    MATCH_MP_TAC MODULE_MONOMORPHISM_TENSOR_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_MONOMORPHISM_INJECTIVE;
                 ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM;
                 ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(B#C->A)->bool`; `y:(B#C->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_SIMP_TAC[GSYM TENSOR_RING_MAP_TENSOR_MODULE_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Flatness is transitive and stable under base change. A flat module P over *)
(* a flat r-algebra s is flat over r (FLAT_MODULE_RESTRICT_SCALARS): for a   *)
(* monomorphism u: N' -> N of r-modules, the cancellation isomorphisms       *)
(* P (x)_s (s (x)_r N) ~= P (x)_r N (TENSOR_MODULE_BASE_CHANGE_CANCEL of     *)
(* Algebra/tensor.ml) turn P (x)_r u into P (x)_s (s (x)_r u), which is a    *)
(* monomorphism since s is flat over r and P over s. So flat algebras        *)
(* compose (FLAT_ALGEBRA_TRANS). The base change of a flat algebra is flat   *)
(* (FLAT_ALGEBRA_BASE_CHANGE, by FLAT_MODULE_BASE_CHANGE of Algebra/flat.ml; *)
(* on the right, FLAT_ALGEBRA_BASE_CHANGE_RIGHT), and so a tensor product of *)
(* flat algebras is flat (FLAT_ALGEBRA_TENSOR_RING).                         *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->B) (P:C group#(B->C->C)).
        flat_algebra (r,s) h /\ module s P /\ flat_module s P
        ==> flat_module r (restrict_scalars h P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [flat_algebra]) THEN
  SUBGOAL_THEN `module r (restrict_scalars (h:A->B) (P:C group#(B->C->C)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[restrict_scalars] THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N':A group#(A->A->A)`;
                 `N:A group#(A->A->A)`; `u:A->A`]
    (MODULE_VAR_RULE BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = base_change_map (r,s) (h:A->B) (N',N) (u:A->A)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_monomorphism s
     (tensor_module s (P:C group#(B->C->C),
                       base_change_module (r,s) (h:A->B)
                                          (N':A group#(A->A->A))),
      tensor_module s (P,base_change_module (r,s) h (N:A group#(A->A->A))))
     (tensor_module_map s (P,base_change_module (r,s) h N')
                          (P,base_change_module (r,s) h N) (\x. x) w)`
  MP_TAC THENL
   [MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N':A group#(A->A->A)`;
                   `N:A group#(A->A->A)`; `u:A->A`]
      FLAT_ALGEBRA_TENSOR_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; BASE_CHANGE_MODULE] THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[base_change_map] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
    `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
    `\x:C. x`; `w:((B#A->A)->bool)->(B#A->A)->bool`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  ABBREV_TAC
   `v = tensor_module_map s
         (P:C group#(B->C->C),base_change_module (r,s) (h:A->B)
                               (N':A group#(A->A->A)))
         (P,base_change_module (r,s) h (N:A group#(A->A->A)))
         (\x. x) (w:((B#A->A)->bool)->(B#A->A)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "vinj" o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N:A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`;
    `g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[LEFT_TENSOR_MODULE] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N':A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`;
    `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "g1h" o REWRITE_RULE[LEFT_TENSOR_MODULE] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `restrict_scalars (h:A->B) (P:C group#(B->C->C))`;
    `N':A group#(A->A->A)`; `restrict_scalars (h:A->B) (P:C group#(B->C->C))`;
    `N:A group#(A->A->A)`; `\x:C. x`; `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; RESTRICT_SCALARS;
                  MODULE_MONOMORPHISM_INJECTIVE] THEN
  ABBREV_TAC
   `q = tensor_module_map r
         (restrict_scalars (h:A->B) (P:C group#(B->C->C)),
          N':A group#(A->A->A))
         (restrict_scalars h P,N:A group#(A->A->A)) (\x. x) (u:A->A)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))
   ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `restrict_scalars (h:A->B) (P:C group#(B->C->C))`;
    `N':A group#(A->A->A)`;
    `FST(tensor_module s (P:C group#(B->C->C),
           base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))))`;
    `(g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) o
     (q:((C#A->A)->bool)->((C#A->A)->bool))`;
    `(v:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool)) o
     (g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool))`]
   GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[o_THM; RESTRICT_SCALARS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(tensor_module r (restrict_scalars (h:A->B)
              (P:C group#(B->C->C)),N:A group#(A->A->A)))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(tensor_module s (P:C group#(B->C->C),
              base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `N':A group#(A->A->A)`] PURE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME
     `module_homomorphism r (N':A group#(A->A->A),N:A group#(A->A->A))
                            (u:A->A)`)) THEN
    ASM_SIMP_TAC[BASE_CHANGE_MODULE; RING_1];
    DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z1:(C#A->A)->bool`; `z2:(C#A->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) z1 = g1 z2`
  (MP_TAC o AP_TERM
    `f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`) THENL
   [USE_THEN "vinj" MATCH_MP_TAC THEN
    USE_THEN "g1h" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[]]);;

let FLAT_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        flat_algebra (r,s) h /\ flat_algebra (s,t) k
        ==> flat_algebra (r,t) (k o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_algebra] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `algebra_module (s:B ring,t:C ring) (k:B->C)`]
    FLAT_MODULE_RESTRICT_SCALARS) THEN
  ASM_SIMP_TAC[flat_algebra; MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[restrict_scalars; algebra_module; o_THM]);;

let FLAT_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ flat_algebra (r,t) k
        ==> flat_algebra (s,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_algebra] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,t:C ring) (k:A->C))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `base_change_module (r:A ring,s:B ring) (h:A->B)
                        (algebra_module (r,t:C ring) (k:A->C))`;
    `algebra_module (s,tensor_ring (r:A ring,s:B ring,t:C ring)
                                   (h:A->B,k:A->C))
                    (tensor_ring_inl (r,s,t) (h,k))`]
   ISOMORPHIC_MODULE_FLATNESS) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
    EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING;
                 RING_HOMOMORPHISM_TENSOR_RING_INL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FLAT_MODULE_BASE_CHANGE THEN ASM_REWRITE_TAC[]);;

let FLAT_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        flat_algebra (r,s) h /\ flat_algebra (r,t) k
        ==> flat_algebra (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_ALGEBRA_TRANS THEN
  EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FLAT_ALGEBRA_BASE_CHANGE THEN
  ASM_MESON_TAC[flat_algebra]);;

let FLAT_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        flat_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> flat_algebra (w,tensor_ring (r,s,w) (h,u))
                         (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [flat_algebra]) THEN
  MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`]
   ISOMORPHIC_ALGEBRA_FLATNESS) THEN
  ASM_SIMP_TAC[FLAT_ALGEBRA_BASE_CHANGE;
               ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM]);;
