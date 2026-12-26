(* ========================================================================= *)
(* Integral elements of ring extensions, integral closure and integrally     *)
(* closed domains.                                                           *)
(*                                                                           *)
(*   integral_element (r,s) h x   <=> x is a root of a monic polynomial      *)
(*                                    over r, mapped into s by h             *)
(*   integral_extension (r,s) h   <=> h is a ring homomorphism and every     *)
(*                                    element of s is integral over r        *)
(*   integrally_closed r          <=> domain, integrally closed in its       *)
(*                                    fraction ring                          *)
(*                                                                           *)
(* The integral closure of r in s along h is the set                         *)
(* {x | integral_element (r,s) h x}.                                         *)
(*                                                                           *)
(* Main results: the determinant trick over any finite index set             *)
(* (INTEGRAL_ELEMENT_FINITE_MODULE, via ring_charpoly and                    *)
(* RING_DET_DEPENDENT_COLUMNS_MUL of ring_det.ml), the explicit form         *)
(* INTEGRAL_ELEMENT_EXPLICIT, closure under the ring operations              *)
(* (INTEGRAL_CLOSURE_SUBRING), images and preimages, transitivity            *)
(* (INTEGRAL_ELEMENT_TRANS, INTEGRAL_CLOSURE_IDEMPOT), integral over a field *)
(* = algebraic, the characterization INTEGRALLY_CLOSED_ALT (a domain is      *)
(* integrally closed iff every homogenized monic relation a^n + sum c_i a^i  *)
(* b^(n-i) = 0 with b nonzero forces b to divide a), hence UFDs, PIDs,       *)
(* fields and the integers are integrally closed, integral closures in       *)
(* fields are integrally closed (INTEGRALLY_CLOSED_INTEGRAL_CLOSURE) and     *)
(* INTEGRALLY_CLOSED_DIVIDES; integral elements of the prime subfield in     *)
(* characteristic 0 are integers (INTEGRAL_ELEMENT_PRIME_SUBFIELD).          *)
(* Localizations of integrally closed domains at multiplicative sets not     *)
(* containing 0 are integrally closed (INTEGRALLY_CLOSED_LOCALIZATION; a     *)
(* generic lemma: RING_LOCALIZATION_COMMON_DENOMINATOR). Route:              *)
(* module-finiteness is expressed with ring_span of fieldtheory.ml (spans of *)
(* finite sets over any ring) and the stabilizers of spans; adjoining one    *)
(* root of a monic relation (INTEGRAL_SPAN_ADJOIN) gives the closure         *)
(* properties and transitivity.                                              *)
(*                                                                           *)
(* Integrality over any ring r, h : r -> k into a field and g : k -> l a     *)
(* field extension: an element x of l integral over r along g o h is         *)
(* algebraic over k, and the coefficients of its minimal polynomial over k   *)
(* are integral over r (INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL, from            *)
(* INTEGRAL_ELEMENT_MONIC_DIVISOR: the coefficients of a monic divisor       *)
(* over k of a monic polynomial over r are integral over r); in a finite     *)
(* extension its trace and norm are integral over r                          *)
(* (ALGEBRA_TRACE_NORM_INTEGRAL). Over an intermediate ring the element      *)
(* stays integral (INTEGRAL_ELEMENT_INTERMEDIATE).                           *)
(*                                                                           *)
(* Integrally closed domains. If k is a field of fractions of r along h      *)
(* (field_of_fractions (r,k) h), r is integrally closed iff every element of *)
(* k integral over r lies in h(r) (INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS).    *)
(* Then, for r integrally closed:                                            *)
(*                                                                           *)
(*   x algebraic over k is integral over r iff the coefficients of its       *)
(*   minimal polynomial over k lie in h(r)                                   *)
(*   (INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL);                                 *)
(*   in a finite extension the trace and the norm of an integral element     *)
(*   lie in h(r) (INTEGRALLY_CLOSED_ALGEBRA_TRACE_NORM);                     *)
(*   an integral x has an integral inverse iff its norm is h(u) for a unit   *)
(*   u of r (INTEGRALLY_CLOSED_UNIT_NORM), that is, x is a unit of the       *)
(*   integral closure iff its norm is the image of a unit of r               *)
(*   (INTEGRAL_CLOSURE_UNIT_NORM).                                           *)
(*                                                                           *)
(* Routes for these: the coefficients of a monic divisor are integral since  *)
(* its roots in a splitting field are roots of the monic polynomial over r   *)
(* and the integral elements form a subring (POLY_SPLITS_IN_SUBRING_MONIC).  *)
(* The trace and norm are -[l:k(x)] c_(d-1) and ((-1)^d c_0)^[l:k(x)] for    *)
(* the minimal polynomial X^d + c_(d-1) X^(d-1) + ... + c_0                  *)
(* (ALGEBRA_TRACE_MINIMAL_POLYNOMIAL, ALGEBRA_NORM_MINIMAL_POLYNOMIAL of     *)
(* Library/fieldtheory.ml). For the unit criterion: if N(x) = h(u) then the  *)
(* constant coefficient c_0 = h(a_0) of the minimal polynomial is a unit,    *)
(* and x^d + ... + c_0 = c_0 + x s (RING_MONIC_RELATION_FACTOR of            *)
(* Library/ringtheory.ml) gives the integral inverse -h(a_0)^-1 s; the       *)
(* converse is N(x) N(y) = N(1) = 1.                                         *)
(*                                                                           *)
(* Integrality depends on the structure map only through its values on r     *)
(* (INTEGRAL_ELEMENT_EQ_MAP), and a ring isomorphic to an integrally closed  *)
(* domain is integrally closed (INTEGRALLY_CLOSED_ISOMORPHIC_RING).          *)
(*                                                                           *)
(* Supplements at the end of the file: an n-th root of the image of an       *)
(* element is integral (INTEGRAL_ELEMENT_ROOT_OF_IMAGE); integrality over    *)
(* the integral closure of r in k is integrality over r                      *)
(* (INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE).                                 *)
(*                                                                           *)
(* Further supplements at the end of the file: an element integral over an   *)
(* integral domain is algebraic over its field of fractions                  *)
(* (INTEGRAL_FRACTION_RING_ALGEBRAIC).                                       *)
(*                                                                           *)
(* Integral extensions. integral_extension (r,s) h holds if h is a ring      *)
(* homomorphism and every element of s is integral over r along h; the       *)
(* theorems of ANT/integral_primes.ml state the two conditions by this name. *)
(* Integral extensions compose (INTEGRAL_EXTENSION_TRANS) and pass to        *)
(* quotients and to localizations (INTEGRAL_EXTENSION_QUOTIENT_RING,         *)
(* INTEGRAL_EXTENSION_LOCALIZATION, both from                                *)
(* INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN: integrality is preserved by a     *)
(* commuting square of homomorphisms). For an injective integral extension   *)
(* the units of r are the elements that become units of s                    *)
(* (INTEGRAL_EXTENSION_UNIT), and if s is a domain then r is a field iff s   *)
(* is (INTEGRAL_EXTENSION_FIELD). The integral closure of a localization of  *)
(* r in the localization of s consists of the fractions of integral elements *)
(* (INTEGRAL_CLOSURE_LOCALIZATION).                                          *)
(*                                                                           *)
(* Monic polynomials over an integrally closed domain r: an element integral *)
(* over r of a domain containing r has a monic polynomial over r that        *)
(* divides every polynomial over r vanishing at it                           *)
(* (INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES); a monic factor over a     *)
(* field of fractions of r of a monic polynomial over r comes from a monic   *)
(* polynomial over r (INTEGRALLY_CLOSED_MONIC_FACTOR), and a monic           *)
(* polynomial over r whose image under a homomorphism into a field is        *)
(* irreducible is irreducible over every field of fractions of r             *)
(* (INTEGRALLY_CLOSED_IRREDUCIBLE_REDUCTION); fraction_ring r is one such    *)
(* field (FIELD_OF_FRACTIONS_FRACTION_RING of Library/ringtheory.ml). For k  *)
(* a field of fractions of r and any homomorphism from k to a ring l, an     *)
(* element of l integral over k has a multiple by a nonzero element of r     *)
(* that is integral over r (INTEGRAL_ELEMENT_DENOMINATOR, by scaling a monic *)
(* relation: INTEGRAL_ELEMENT_SCALE); in particular an element algebraic     *)
(* over a field of fractions of r has a multiple by a regular element of r   *)
(* that is integral over r (FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE).           *)
(*                                                                           *)
(* Uses: Library/ringtheory.ml (POLY_EXTEND_MONIC_UNIVARIATE,                *)
(* RING_MONIC_RELATION_FACTOR, MONIC_DIVIDES_MONOMORPHIC_IMAGE,              *)
(* FRACTION_FIELD_MAP), Library/fieldtheory.ml (ring_span,                   *)
(* algebraic_over, field_extension, subfield_generated, minimal              *)
(* polynomials), Library/ring_det.ml (ring_det, ring_charpoly,               *)
(* algebra_trace, algebra_norm).                                             *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/ring_det.ml";;

let integral_element = new_definition
 `integral_element (r:A ring,r':B ring) (h:A->B) (x:B) <=>
  x IN ring_carrier r' /\
  ?p. p IN ring_carrier(poly_ring r (:1)) /\
      monic r p /\
      poly_extend (r,r') h (\v:1. x) p = ring_0 r'`;;

let integral_extension = new_definition
 `integral_extension (r,s) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        !x. x IN ring_carrier s ==> integral_element (r,s) h x`;;

let integrally_closed = new_definition
 `integrally_closed (r:A ring) <=>
  integral_domain r /\
  !x. integral_element
       (r,fraction_ring r) (ring_fractionate r {a | ring_regular r a}) x
      ==> x IN IMAGE (ring_fractionate r {a | ring_regular r a})
                      (ring_carrier r)`;;

(* ------------------------------------------------------------------------- *)
(* Basic closure properties.                                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_IN_CARRIER = prove
 (`!r:A ring r':B ring h x.
        integral_element (r,r') h x ==> x IN ring_carrier r'`,
  SIMP_TAC[integral_element]);;

let INTEGRAL_ELEMENT_IMAGE = prove
 (`!r:A ring r':B ring h a.
        ring_homomorphism(r,r') h /\ a IN ring_carrier r
        ==> integral_element (r,r') h (h a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `poly_sub r (poly_var r one) (poly_const r (a:A))` THEN
  ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; MONIC_X_MINUS_A; POLY_EXTEND_SUB;
               POLY_EXTEND_VAR; POLY_EXTEND_CONST; RING_SUB_REFL]);;

let INTEGRAL_ELEMENT_0 = prove
 (`!r:A ring r':B ring h.
        ring_homomorphism(r,r') h
        ==> integral_element (r,r') h (ring_0 r')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[RING_0]);;

let INTEGRAL_ELEMENT_1 = prove
 (`!r:A ring r':B ring h.
        ring_homomorphism(r,r') h
        ==> integral_element (r,r') h (ring_1 r')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The monic relation of an integral element, with coefficients in r.        *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_RELATION = prove
 (`!r:A ring r':B ring h x.
        ring_homomorphism(r,r') h /\ integral_element (r,r') h x
        ==> ?n c. (!i. i < n ==> c i IN ring_carrier r) /\
                  ring_add r' (ring_pow r' x n)
                    (ring_sum r' {i | i < n}
                       (\i. ring_mul r' (h(c i)) (ring_pow r' x i))) =
                  ring_0 r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`poly_deg r (p:(1->num)->A)`; `\i. coeff i (p:(1->num)->A)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EXTEND_MONIC_UNIVARIATE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The determinant trick: an element stabilizing a finitely generated module *)
(* that contains 1 is a root of the characteristic polynomial of its action. *)
(* INTEGRAL_ELEMENT_MODULE is the case t = {i | i < k} with e 0 = 1.         *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_FINITE_MODULE = prove
 (`!r:A ring r':B ring h x (t:K->bool) (e:K->B).
        ring_homomorphism(r,r') h /\ FINITE t /\ x IN ring_carrier r' /\
        (!i. i IN t ==> e i IN ring_carrier r') /\
        (?c. (!i. i IN t ==> c i IN ring_carrier r) /\
             ring_1 r' = ring_sum r' t (\i. ring_mul r' (h(c i)) (e i))) /\
        (!j. j IN t
             ==> ?c. (!i. i IN t ==> c i IN ring_carrier r) /\
                     ring_mul r' x (e j) =
                     ring_sum r' t (\i. ring_mul r' (h(c i)) (e i)))
        ==> integral_element (r,r') h x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:K->K->A` THEN DISCH_THEN(LABEL_TAC "m") THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:K->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!i j. i IN t /\ j IN t ==> (m:K->K->A) i j IN ring_carrier r) /\
    (!i j. i IN t /\ j IN t ==> (h:A->B)(m i j) IN ring_carrier r') /\
    (!i. i IN t ==> h((c:K->A) i) IN ring_carrier r')`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[integral_element] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_charpoly r t (m:K->K->A)` THEN
  ASM_SIMP_TAC[RING_CHARPOLY; RING_CHARPOLY_MONIC; RING_CHARPOLY_EXTEND] THEN
  ABBREV_TAC
   `d = ring_det r' (t:K->bool)
          (\i j. ring_sub r' (if i = j then x else ring_0 r')
                             ((h:A->B)(m i j)))` THEN
  SUBGOAL_THEN `!i. i IN t ==> ring_mul r' ((e:K->B) i) d = ring_0 r'`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    MATCH_MP_TAC RING_DET_DEPENDENT_COLUMNS_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_0];
      X_GEN_TAC `j:K` THEN DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sub r' (ring_sum r' t (\k:K. if k = j then ring_mul r' x (e j)
                                      else ring_0 r'))
                  (ring_sum r' t (\k. ring_mul r' ((h:A->B)((m:K->K->A) j k))
                                                  ((e:K->B) k)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `k:K = j` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL_LZERO; RING_0] THEN
      ASM_MESON_TAC[];
      REMOVE_THEN "m" (MP_TAC o SPEC `j:K`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_SUB_REFL; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul r' (d:B) (ring_1 r')` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r' ((h:A->B)((c:K->A) i)) (ring_mul r' ((e:K->B) i) d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r d (ring_mul r a b) = ring_mul r a (ring_mul r b (d:B))`) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let INTEGRAL_ELEMENT_MODULE = prove
 (`!r:A ring r':B ring h z (e:num->B) (c:num->num->A) k.
        ring_homomorphism(r,r') h /\
        z IN ring_carrier r' /\
        0 < k /\
        e 0 = ring_1 r' /\
        (!j. j < k ==> e j IN ring_carrier r') /\
        (!i j. i < k /\ j < k ==> c i j IN ring_carrier r) /\
        (!j. j < k ==>
           ring_mul r' z (e j) =
           ring_sum r' {i | i < k}
             (\i. ring_mul r' (h(c j i)) (e i)))
        ==> integral_element (r,r') h z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`{i:num | i < k}`; `e:num->B`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `\i:num. if i = 0 then ring_1 r else ring_0 r:A` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r' {i:num | i < k}
        (\i. if i = 0 then ring_1 r' else ring_0 (r':B ring))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_1];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_MUL_LZERO;
                   RING_MUL_LID; RING_1]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(c:num->num->A) j` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Spans of finite sets (ring_span of fieldtheory.ml, over any ring) and     *)
(* their stabilizers. Adjoining a root of a monic relation whose             *)
(* coefficients stabilize the span of g: the products a z^j (a IN g,         *)
(* j < m) span a module containing 1, stable under z and under every         *)
(* stabilizer of the span of g.                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_SPAN_LMUL = prove
 (`!r:A ring r':B ring h s s' w.
        w IN ring_carrier r' /\
        (!y. y IN s /\ y IN ring_carrier r'
             ==> ring_mul r' w y IN ring_span (r,r') h s')
        ==> !y. y IN ring_span (r,r') h s
                ==> ring_mul r' w y IN ring_span (r,r') h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_span (r,r') h s
        ==> y IN ring_carrier r' /\
            ring_mul r' w y IN ring_span (r,r') (h:A->B) s'`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SPAN_0; RING_0] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_ADD_LDISTRIB; RING_SPAN_ADD];
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul r' w (ring_mul r' (h a) y) =
      ring_mul r' ((h:A->B) a) (ring_mul r' w y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r w (ring_mul r a y) =
        ring_mul r a (ring_mul r w (y:B))`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[]]]);;

let INTEGRAL_ELEMENT_SPAN = prove
 (`!r:A ring r':B ring h g x.
        ring_homomorphism(r,r') h /\ FINITE g /\ g SUBSET ring_carrier r' /\
        ring_1 r' IN ring_span (r,r') h g /\ x IN ring_carrier r' /\
        (!y. y IN ring_span (r,r') h g
             ==> ring_mul r' x y IN ring_span (r,r') h g)
        ==> integral_element (r,r') h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN g ==> ring_mul r' x y IN ring_span (r,r') (h:A->B) g`
  MP_TAC THENL
   [ASM_MESON_TAC[RING_SPAN_INC; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `ring_1 r' IN ring_span (r,r') (h:A->B) g` THEN
  ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:K`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`g:B->bool`; `\y:B. y`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]);;

let INTEGRAL_SPAN_ADJOIN = prove
 (`!r:A ring t:B ring k g z (d:num->B) m.
        ring_homomorphism(r,t) k /\ FINITE g /\ g SUBSET ring_carrier t /\
        ring_1 t IN ring_span (r,t) k g /\ z IN ring_carrier t /\
        (!j. j < m
             ==> d j IN ring_carrier t /\
                 !y. y IN ring_span (r,t) k g
                     ==> ring_mul t (d j) y IN ring_span (r,t) k g) /\
        ring_add t (ring_pow t z m)
          (ring_sum t {j | j < m} (\j. ring_mul t (d j) (ring_pow t z j))) =
        ring_0 t
        ==> ?g'. FINITE g' /\ g' SUBSET ring_carrier t /\
                 ring_1 t IN ring_span (r,t) k g' /\
                 (!y. y IN ring_span (r,t) k g'
                      ==> ring_mul t z y IN ring_span (r,t) k g') /\
                 (!w. w IN ring_carrier t /\
                      (!y. y IN ring_span (r,t) k g
                           ==> ring_mul t w y IN ring_span (r,t) k g)
                      ==> !y. y IN ring_span (r,t) k g'
                              ==> ring_mul t w y IN ring_span (r,t) k g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `g:B->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!y:B. y IN ring_carrier t ==> y IN ring_span (r,t) (k:A->B) g`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_add t (ring_pow t z 0)
          (ring_sum t {j | j < 0}
            (\j. ring_mul t ((d:num->B) j) (ring_pow t z j))) = ring_0 t` THEN
      REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_1] THEN
      MESON_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_SPAN_0];
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC `g' = {ring_mul t (a:B) (ring_pow t z j) |
                    a IN g /\ j IN {j:num | j < m}}` THEN
  SUBGOAL_THEN `!a:B. a IN g ==> a IN ring_carrier t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN g' <=>
        ?a j. a IN g /\ j < m /\ y = ring_mul t (a:B) (ring_pow t z j)`
  (LABEL_TAC "g'") THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u j. u IN ring_span (r,t) k g /\ j < m
          ==> ring_mul t u (ring_pow t z j) IN ring_span (r,t) (k:A->B) g'`
  (LABEL_TAC "aux") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul t u (ring_pow t z j) = ring_mul t (ring_pow t z j) (u:B)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `k:A->B`; `g:B->bool`;
                   `g':B->bool`; `ring_pow t (z:B) j`] INTEGRAL_SPAN_LMUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      USE_THEN "g'" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `j:num`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `g':B->bool` THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "g'" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    EXPAND_TAC "g'" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    REMOVE_THEN "aux" (MP_TAC o SPECL [`ring_1 t:B`; `0`]) THEN
    ASM_SIMP_TAC[LE_1; ring_pow; RING_MUL_LID; RING_1];
    ALL_TAC;
    X_GEN_TAC `w:B` THEN STRIP_TAC] THEN
  MATCH_MP_TAC INTEGRAL_SPAN_LMUL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "g'" (fun th -> REWRITE_TAC[th; LEFT_IMP_EXISTS_THM]) THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `j:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    USE_THEN "aux" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SPAN_INC]] THEN
  SUBGOAL_THEN
   `ring_mul t z (ring_mul t a (ring_pow t z j)) =
    ring_mul t a (ring_pow t (z:B) (SUC j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC(RING_RULE
     `ring_mul r z (ring_mul r a p) = ring_mul r a (ring_mul r z (p:B))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `SUC j < m` THENL
   [USE_THEN "aux" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SPAN_INC];
    SUBGOAL_THEN `SUC j = m` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]] THEN
  SUBGOAL_THEN
   `ring_pow t z m =
    ring_neg t (ring_sum t {j | j < m}
                  (\j. ring_mul t ((d:num->B) j) (ring_pow t z j)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RNEG_UNIQUE THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RNEG; RING_SUM; GSYM RING_SUM_LMUL;
               FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
  MATCH_MP_TAC RING_SPAN_NEG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul t a (ring_mul t ((d:num->B) i) (ring_pow t z i)) =
    ring_mul t (ring_mul t (d i) a) (ring_pow t z i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r a (ring_mul r d p) = ring_mul r (ring_mul r d a) (p:B)`) THEN
    ASM_SIMP_TAC[RING_POW];
    USE_THEN "aux" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SPAN_INC]]);;

let INTEGRAL_ELEMENT_FROM_RELATION = prove
 (`!r:A ring r':B ring h x n c.
        ring_homomorphism(r,r') h /\ x IN ring_carrier r' /\
        (!i. i < n ==> c i IN ring_carrier r) /\
        ring_add r' (ring_pow r' x n)
          (ring_sum r' {i | i < n}
             (\i. ring_mul r' (h(c i)) (ring_pow r' x i))) = ring_0 r'
        ==> integral_element (r,r') h x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `{ring_1 r':B}`; `x:B`;
                 `\i:num. (h:A->B)(c i)`; `n:num`] INTEGRAL_SPAN_ADJOIN) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; RING_SPAN_INC; IN_SING] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B)(c(i:num)) IN ring_carrier r'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `g:B->bool` THEN
    ASM_REWRITE_TAC[]]);;

let INTEGRAL_ELEMENT_OVER_SUBRING = prove
 (`!r s (h:A->B) t x.
        ring_homomorphism(r,s) h /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier(subring_generated s t) /\
        integral_element (r,s) h x
        ==> integral_element (subring_generated s t,s) I x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `(h:A->B) o (c:num->A)`] THEN
  ASM_REWRITE_TAC[I_THM; o_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ASM SET_TAC[]]);;

let INTEGRAL_SPAN_FINITE_SET = prove
 (`!r:A ring t:B ring k b.
        ring_homomorphism(r,t) k /\ FINITE b /\
        (!y. y IN b ==> integral_element (r,t) k y)
        ==> ?g. FINITE g /\ g SUBSET ring_carrier t /\
                ring_1 t IN ring_span (r,t) k g /\
                !y. y IN b
                    ==> !z. z IN ring_span (r,t) k g
                            ==> ring_mul t y z IN ring_span (r,t) k g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`b:B->bool`,`b:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `{ring_1 t:B}` THEN
    SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; RING_SPAN_INC; IN_SING;
             NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `k:A->B`; `a:B`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `k:A->B`; `g:B->bool`; `a:B`;
                 `\i:num. (k:A->B)(c i)`; `n:num`] INTEGRAL_SPAN_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:A->B)(c(i:num)) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g':B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]]);;

(* A sum of products f(u i) y_i with u i in an ideal p and y_i in the span  *)
(* of a finite set g is a combination of g with coefficients in p.          *)

let RING_SPAN_IDEAL_COMBINATION = prove
 (`!r s (f:A->B) p g (k:K->bool) u y.
        ring_homomorphism(r,s) f /\ ring_ideal r p /\
        FINITE g /\ g SUBSET ring_carrier s /\
        (!i. i IN k ==> u i IN p /\ y i IN ring_span (r,s) f g)
        ==> ?a. (!e. e IN g ==> a e IN p) /\
                ring_sum s k (\i. ring_mul s (f(u i)) (y i)) =
                ring_sum s g (\e. ring_mul s (f(a e)) e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN `!e:B. e IN g ==> e IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN p ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`s:B ring`;
    `\z. ?a. (!e. e IN g ==> a e IN p) /\
             z = ring_sum s g (\e. ring_mul s ((f:A->B)(a e)) e)`]
   RING_SUM_CLOSED)) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\e:B. ring_0 r:A` THEN ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a1:B->A` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `a2:B->A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\e:B. ring_add r ((a1:B->A) e) (a2 e)` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD] THEN
    SUBGOAL_THEN
     `!e:B. e IN g
            ==> (a1:B->A) e IN ring_carrier r /\ (a2:B->A) e IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B->A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\e:B. ring_mul r ((u:K->A) i) ((b:B->A) e)` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_RMUL] THEN
    SUBGOAL_THEN `(u:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC]]);;

let INTEGRAL_ELEMENT_EXPLICIT = prove
 (`!r:A ring r':B ring h x.
        ring_homomorphism(r,r') h
        ==> (integral_element (r,r') h x <=>
             x IN ring_carrier r' /\
             ?n c. 0 < n /\
                   (!i. i < n ==> c(i) IN ring_carrier r) /\
                   ring_add r' (ring_pow r' x n)
                               (ring_sum r' {i | i < n}
                                  (\i. ring_mul r' (h(c i))
                                                   (ring_pow r' x i)))
                   = ring_0 r')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->A`] THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `x:B`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->A`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`1`; `\i:num. ring_0 r:A`] THEN
  REWRITE_TAC[ARITH; RING_0] THEN
  UNDISCH_TAC
   `ring_add r' (ring_pow r' x n)
      (ring_sum r' {i | i < n}
         (\i. ring_mul r' ((h:A->B)(c i)) (ring_pow r' x i))) =
    ring_0 r'` THEN
  ASM_REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_1] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[RING_MUL_RID; RING_MUL_RZERO]
   `(!y. y IN ring_carrier r' ==> ring_mul r' y (ring_1 r') = y) /\
    (!y. y IN ring_carrier r' ==> ring_mul r' y (ring_0 r') = ring_0 r') /\
    ring_1 r' = ring_0 r' /\ a IN ring_carrier r'
    ==> a = ring_0 (r':B ring)`) THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD; RING_POW; RING_SUM]);;

(* A second explicit form, with the leading term inside the sum:             *)
(* sum_{i<=n} h(c i) x^i = 0 with c n = 1 (a characteristic polynomial gives *)
(* a relation in this shape). The form with the leading term apart, as in    *)
(* INTEGRAL_ELEMENT_RELATION, INTEGRAL_ELEMENT_FROM_RELATION and             *)
(* INTEGRAL_ELEMENT_EXPLICIT, is the normal one.                             *)
let INTEGRAL_ELEMENT_ALT = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h
        ==> (integral_element (r,s) h x <=>
             x IN ring_carrier s /\
             ?n c. (!i. c i IN ring_carrier r) /\ c n = ring_1 r /\
                   ring_sum s (0..n)
                    (\i. ring_mul s (h(c i)) (ring_pow s x i)) = ring_0 s)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]] THEN
  EQ_TAC THENL
   [ASM_REWRITE_TAC[integral_element] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`poly_deg r (p:(1->num)->A)`; `\i. coeff i (p:(1->num)->A)`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(\v:1. x):1->B`;
                     `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `c:num->A`] THEN
      ASM_REWRITE_TAC[] THEN SUBST1_TAC(SYM th)) THEN
    SUBGOAL_THEN `0..n = n INSERT {i:num | i < n}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                 RING_MUL; RING_POW; RING_1; RING_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Closure under the ring operations.                                        *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_ADD = prove
 (`!r:A ring r':B ring h x y.
        ring_homomorphism(r,r') h /\
        integral_element (r,r') h x /\ integral_element (r,r') h y
        ==> integral_element (r,r') h (ring_add r' x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `{x:B,y}`]
    INTEGRAL_SPAN_FINITE_SET) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier r' /\ y IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `g:B->bool` THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN
  MATCH_MP_TAC RING_SPAN_ADD THEN ASM_SIMP_TAC[]);;

let INTEGRAL_ELEMENT_MUL = prove
 (`!r:A ring r':B ring h x y.
        ring_homomorphism(r,r') h /\
        integral_element (r,r') h x /\ integral_element (r,r') h y
        ==> integral_element (r,r') h (ring_mul r' x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `{x:B,y}`]
    INTEGRAL_SPAN_FINITE_SET) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier r' /\ y IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `g:B->bool` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC]);;

let INTEGRAL_ELEMENT_NEG = prove
 (`!r:A ring r':B ring h x.
        ring_homomorphism(r,r') h /\
        integral_element (r,r') h x
        ==> integral_element (r,r') h (ring_neg r' x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_neg r' x = ring_mul r' ((h:A->B)(ring_neg r (ring_1 r))) (x:B)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_NEG th;
                                   MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE; RING_NEG; RING_1]]);;

let INTEGRAL_ELEMENT_SUB = prove
 (`!r:A ring r':B ring h x y.
        ring_homomorphism(r,r') h /\
        integral_element (r,r') h x /\ integral_element (r,r') h y
        ==> integral_element (r,r') h (ring_sub r' x y)`,
  SIMP_TAC[ring_sub; INTEGRAL_ELEMENT_ADD; INTEGRAL_ELEMENT_NEG]);;

let INTEGRAL_ELEMENT_POW = prove
 (`!r:A ring r':B ring h x n.
        ring_homomorphism(r,r') h /\
        integral_element (r,r') h x
        ==> integral_element (r,r') h (ring_pow r' x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; INTEGRAL_ELEMENT_1; INTEGRAL_ELEMENT_MUL]);;

let INTEGRAL_ELEMENT_SUM = prove
 (`!r s (h:A->B) (f:K->B) k.
        ring_homomorphism(r,s) h /\
        (!i. i IN k ==> integral_element (r,s) h (f i))
        ==> integral_element (r,s) h (ring_sum s k f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_ADD]);;

let INTEGRAL_ELEMENT_PRODUCT = prove
 (`!r s (h:A->B) (f:K->B) k.
        ring_homomorphism(r,s) h /\
        (!i. i IN k ==> integral_element (r,s) h (f i))
        ==> integral_element (r,s) h (ring_product s k f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_CLOSED THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_1; INTEGRAL_ELEMENT_MUL]);;

let INTEGRAL_CLOSURE_SUBRING = prove
 (`!r:A ring r':B ring h.
        ring_homomorphism(r,r') h
        ==> {x | integral_element (r,r') h x} subring_of r'`,
  SIMP_TAC[subring_of; SUBSET; IN_ELIM_THM;
           INTEGRAL_ELEMENT_IN_CARRIER; INTEGRAL_ELEMENT_0;
           INTEGRAL_ELEMENT_1; INTEGRAL_ELEMENT_NEG; INTEGRAL_ELEMENT_ADD;
           INTEGRAL_ELEMENT_MUL] THEN
  MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]);;

let INTEGRAL_CLOSURE_SUPSET_IMAGE = prove
 (`!r:A ring r':B ring h.
        ring_homomorphism(r,r') h
        ==> IMAGE h (ring_carrier r) SUBSET {x | integral_element (r,r') h x}`,
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
           INTEGRAL_ELEMENT_IMAGE]);;

let INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE = prove
 (`!r:A ring r':B ring r'':C ring h g x.
        ring_homomorphism(r,r') h /\ ring_homomorphism(r',r'') g /\
        integral_element (r,r') h x
        ==> integral_element (r,r'') (g o h) (g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:(1->num)->A`
     STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `r'':C ring`; `h:A->B`; `(:1)`;
                 `\v:1. (x:B)`; `g:B->C`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  SUBGOAL_THEN `(g:B->C) o (\v:1. x) = (\v. g x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

(* More generally, integrality is preserved by a commuting square: if        *)
(* f : r -> r' and g : s -> s' are ring homomorphisms and a map h' satisfies *)
(* h' o f = g o h on r, then g maps elements integral over r along h to      *)
(* elements integral over r' along h' (quotients, localizations).            *)
let INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN = prove
 (`!r s r' s' (h:A->B) (h':C->D) f g x.
        ring_homomorphism(r,s) h /\
        ring_homomorphism(r,r') f /\ ring_homomorphism(s,s') g /\
        (!a. a IN ring_carrier r ==> h'(f a) = g(h a)) /\
        integral_element (r,s) h x
        ==> integral_element (r',s') h' (g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC)))))) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `(f:A->C) o (p:(1->num)->A)` THEN
  SUBGOAL_THEN
   `(f:A->C) o (p:(1->num)->A) IN ring_carrier(poly_ring r' (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `trivial_ring(r':C ring)` THENL
     [MATCH_MP_TAC MONIC_IN_TRIVIAL_RING THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES];
      ASM_MESON_TAC[MONIC_HOMOMORPHIC_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (p:(1->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':D ring`; `h:A->B`; `(:1)`;
                 `\v:1. (x:B)`; `g:B->D`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  SUBST1_TAC(MATCH_MP RING_HOMOMORPHISM_0
   (ASSUME `ring_homomorphism(s,s') (g:B->D)`)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  REWRITE_TAC[poly_extend; o_THM] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum s' {m | ~((f:A->C) ((p:(1->num)->A) m) = ring_0 r')}
      (\m. ring_mul s' ((g:B->D) ((h:A->B) (p m)))
            (ring_product s' (monomial_vars m)
               (\i. ring_pow s' (g(x:B)) (m i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    X_GEN_TAC `m:1->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:B->D) ((h:A->B) ((p:(1->num)->A) m)) = ring_0 s'`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(h':C->D) (ring_0 r') = ring_0 s'` MP_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_0]; ASM_MESON_TAC[]];
      SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT]]]);;

let INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE = prove
 (`!r:A ring r':B ring r'':C ring h g x.
        ring_homomorphism(r,r') h /\ ring_monomorphism(r',r'') g /\
        x IN ring_carrier r' /\
        integral_element (r,r'') (g o h) (g x)
        ==> integral_element (r,r') h x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC))))) THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[POLY_EXTEND; RING_0] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `r'':C ring`; `h:A->B`; `(:1)`;
                 `\v:1. (x:B)`; `g:B->C`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  SUBGOAL_THEN `(g:B->C) o (\v:1. x) = (\v. g x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

(* Integrality inside a subring containing the image of h.                   *)
let INTEGRAL_ELEMENT_SUBRING_GENERATED = prove
 (`!r:A ring r':B ring h s x.
        ring_homomorphism(r,r') h /\
        s subring_of r' /\ IMAGE h (ring_carrier r) SUBSET s
        ==> (integral_element (r,subring_generated r' s) h x <=>
             integral_element (r,r') h x /\ x IN s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  ASM_CASES_TAC `(x:B) IN s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> poly_extend (r,subring_generated r' s) (h:A->B) (\v:1. x) p =
            poly_extend (r,r') h (\v. x) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transitivity: integral over an integral extension is integral.            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_TRANS = prove
 (`!r:A ring s:B ring t:C ring f g x.
        integral_extension (r,s) f /\ ring_homomorphism(s,t) g /\
        integral_element (s,t) g x
        ==> integral_element (r,t) (g o f) x`,
  REWRITE_TAC[integral_extension] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,t:C ring) ((g:B->C) o (f:A->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`; `x:C`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (f:A->B)`;
                 `IMAGE (\i. (g:B->C)(c i)) {i:num | i < n}`]
    INTEGRAL_SPAN_FINITE_SET) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g1:C->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (f:A->B)`; `g1:C->bool`;
                 `x:C`; `\i:num. (g:B->C)(c i)`; `n:num`]
    INTEGRAL_SPAN_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `g2:C->bool` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `g2:C->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]);;

(* The integral closure is integrally closed in the big ring.                *)
let INTEGRAL_CLOSURE_IDEMPOT = prove
 (`!r:A ring r':B ring h x.
        ring_homomorphism(r,r') h /\
        integral_element
          (subring_generated r' {x | integral_element (r,r') h x},r') I x
        ==> integral_element (r,r') h x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {x | integral_element (r:A ring,r':B ring) h x}` THEN
  SUBGOAL_THEN
   `(s:B->bool) subring_of r' /\ IMAGE (h:A->B) (ring_carrier r) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated r' (s:B->bool)`; `r':B ring`;
                 `h:A->B`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_TRANS) THEN
  ASM_SIMP_TAC[integral_extension; RING_HOMOMORPHISM_INTO_SUBRING_EQ; I_O_ID;
               INTEGRAL_ELEMENT_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]];
    EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]]);;

(* As an equation: the integral closure of r in s is its own integral        *)
(* closure in s.                                                             *)
let INTEGRAL_CLOSURE_IDEMPOT_EQ = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> {y | integral_element
             (subring_generated s ({x | integral_element (r,s) h x}),s) I y} =
            {x | integral_element (r,s) h x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  EQ_TAC THENL [ASM_MESON_TAC[INTEGRAL_CLOSURE_IDEMPOT]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated s {x | integral_element (r,s) (h:A->B) x}`;
    `s:B ring`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_IMAGE) THEN
  ASM_SIMP_TAC[I_THM; RING_HOMOMORPHISM_I; INTEGRAL_CLOSURE_SUBRING;
               RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; IN_ELIM_THM;
               CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* Fields, algebraic elements.                                               *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC = prove
 (`!k:A ring l:B ring h x.
        field_extension (k,l) h
        ==> (integral_element (k,l) h x <=> algebraic_over (k,l) h x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  EQ_TAC THENL
   [REWRITE_TAC[integral_element; algebraic_over] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:(1->num)->A` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING];
    DISCH_TAC THEN REWRITE_TAC[integral_element] THEN
    ASM_MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER; MINIMAL_POLYNOMIAL]]);;

let INTEGRAL_ELEMENT_IN_ADJOIN_INV = prove
 (`!(k:A ring) a x.
        field k /\ a subring_of k /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
        x IN ring_carrier(subring_generated k (ring_inv k x INSERT a))
        ==> integral_element (subring_generated k a,k) I x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a SUBSET ring_carrier k /\ ring_1 k IN a /\
    ring_carrier(subring_generated k a) = (a:A->bool) /\
    (!z. z IN a ==> ring_neg k z IN a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    UNDISCH_TAC `(a:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
    ALL_TAC] THEN
  ABBREV_TAC `y = ring_inv k (x:A)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul k (ring_pow k x i) (ring_pow k (y:A) i) = ring_1 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A->bool`; `a:A->bool`; `y:A`; `x:A`]
    IDEAL_GENERATED_ADJOIN_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `subring_generated k (a:A->bool)` RING_IDEAL_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x = ring_mul k x (ring_1 k:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k ((y:A) INSERT a)`;
                   `ideal_generated (subring_generated k ((y:A) INSERT a)) a`;
                   `x:A`; `ring_1 k:A`] IN_RING_IDEAL_LMUL) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    UNDISCH_TAC `(a:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN `!i. (c:num->A) i IN a /\ c i IN ring_carrier k` ASSUME_TAC
  THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k x (SUC n) =
    ring_sum k (0..n) (\i. ring_mul k ((c:num->A) i) (ring_pow k x (n - i)))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul k (ring_pow k x n)
       (ring_sum k (0..n)
         (\i. ring_mul k ((c:num->A) i) (ring_pow k (y:A) i)))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[check (fun th ->
        is_eq(concl th) && rand(concl th) = `x:A`) th]) THEN
      REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (x:A) n = ring_mul k (ring_pow k x (n - i)) (ring_pow k x i)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_RULE
     `ring_mul k b d = ring_1 k
      ==> ring_mul k (ring_mul k a b) (ring_mul k c d) = ring_mul k c (a:A)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k x (SUC n) =
    ring_sum k (0..n) (\j. ring_mul k ((c:num->A) (n - j)) (ring_pow k x j))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\i. ring_mul k ((c:num->A) i) (ring_pow k (x:A) (n - i))`; `0`; `n:num`]
      RING_SUM_REFLECT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[LT; SUB_0]] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (a:A->bool)`; `k:A ring`; `I:A->A`;
                 `x:A`] INTEGRAL_ELEMENT_EXPLICIT) THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[GSYM I_DEF; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `SUC n` THEN
  EXISTS_TAC `\j. ring_neg k ((c:num->A) (n - j))` THEN
  ASM_SIMP_TAC[LT_0; RING_NEG_IN_SUBRING_GENERATED; SUBRING_GENERATED_INC_GEN;
               RING_NEG] THEN
  REWRITE_TAC[NUMSEG_LT; NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0; RING_SUM; RING_POW] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral extensions: integral_extension (r,s) h says that h : r -> s is a *)
(* ring homomorphism and every element of s is integral over r along h.      *)
(* The theorems on lying over and going up in ANT/integral_primes.ml state   *)
(* these two conditions as integral_extension (r,s) h.                       *)
(* Integral extensions compose.                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_IMP_HOMOMORPHISM = prove
 (`!r s (h:A->B). integral_extension (r,s) h ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[integral_extension]);;

(* A surjective homomorphism is an integral extension; in particular every   *)
(* ring is integral over itself.                                             *)

let INTEGRAL_EXTENSION_EPIMORPHISM = prove
 (`!r s (h:A->B). ring_epimorphism(r,s) h ==> integral_extension (r,s) h`,
  REWRITE_TAC[ring_epimorphism; integral_extension] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; INTEGRAL_ELEMENT_IMAGE]);;

let INTEGRAL_EXTENSION_REFL = prove
 (`!r:A ring. integral_extension (r,r) I`,
  SIMP_TAC[INTEGRAL_EXTENSION_EPIMORPHISM; RING_EPIMORPHISM_I]);;

let INTEGRAL_EXTENSION_EQ_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h <=>
        ring_homomorphism(r,s) h /\ {x | integral_element (r,s) h x} =
          ring_carrier s`,
  REWRITE_TAC[integral_extension; GSYM SUBSET_ANTISYM_EQ; SUBSET;
              IN_ELIM_THM; INTEGRAL_ELEMENT_IN_CARRIER]);;

let INTEGRAL_EXTENSION_TRANS = prove
 (`!r s t (h:A->B) (g:B->C).
        integral_extension (r,s) h /\ integral_extension (s,t) g
        ==> integral_extension (r,t) (g o h)`,
  REWRITE_TAC[integral_extension] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[integral_extension]]);;

(* The integral closure of r in s is an integral extension of r, and for a   *)
(* field extension "integral" means "algebraic".                             *)

let INTEGRAL_EXTENSION_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> integral_extension
             (r,subring_generated s {x | integral_element (r,s) h x}) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_extension] THEN
  SUBGOAL_THEN
   `{x | integral_element (r,s) (h:A->B) x} subring_of s /\
    IMAGE h (ring_carrier r) SUBSET {x | integral_element (r,s) h x}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
               INTEGRAL_ELEMENT_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM]);;

let INTEGRAL_EXTENSION_EQ_ALGEBRAIC = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> (integral_extension (k,l) h <=> algebraic_extension (k,l) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[integral_extension; algebraic_extension] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrality passes to quotients and to localizations. If s is integral    *)
(* over r, then s/j is integral over r/i by any map g compatible with h,     *)
(* which is then a homomorphism; one exists when h maps i into j             *)
(* (QUOTIENT_RING_HOMOMORPHISM_EXISTS), for instance for the contraction i   *)
(* of j. For a multiplicative system m of r, the localization of s at h(m)   *)
(* is integral over the localization of r at m by any compatible             *)
(* homomorphism (RING_LOCALIZATION_HOMOMORPHISM_EXISTS).                     *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_QUOTIENT_RING = prove
 (`!r s (h:A->B) i j g.
        integral_extension (r,s) h /\ ring_ideal r i /\ ring_ideal s j /\
        (!a. a IN ring_carrier r
             ==> g(ring_coset r i a) = ring_coset s j (h a))
        ==> integral_extension (quotient_ring r i,quotient_ring s j) g`,
  REWRITE_TAC[integral_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_1;
                 CONJUNCT1(CONJUNCT2 QUOTIENT_RING)] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_NEG; QUOTIENT_RING_ADD; QUOTIENT_RING_MUL;
                 RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC `x:B->bool` THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `ring_coset r (i:A->bool)`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]);;

(* A fraction b/h(t) with b integral over r is integral over the             *)
(* localization of r at m, so the localization of an integral extension is   *)
(* one (for the converse see INTEGRAL_ELEMENT_FRACTIONATE below).            *)

let INTEGRAL_ELEMENT_LOCALIZATION = prove
 (`!r s (h:A->B) m g b t.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a)) /\
        integral_element (r,s) h b /\ t IN m
        ==> integral_element (ring_localization r m,
                              ring_localization s (IMAGE h m)) g
                             (ring_localequiv s (IMAGE h m) (b,h t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ (b:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS; INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; FUN_IN_IMAGE; ring_div] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
   (ASSUME `(t:A) IN ring_carrier r`))]) THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                 `ring_localization s (IMAGE (h:A->B) m)`;
                 `g:(A#A->bool)->(B#B->bool)`] RING_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_fractionate r m (t:A)`) THEN
  ASM_SIMP_TAC[RING_UNIT_FRACTIONATE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `ring_fractionate r (m:A->bool)`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[RING_INV; RING_FRACTIONATE_IN_CARRIER]]);;

let INTEGRAL_EXTENSION_LOCALIZATION = prove
 (`!r s (h:A->B) m g.
        integral_extension (r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a))
        ==> integral_extension (ring_localization r m,
                                ring_localization s (IMAGE h m)) g`,
  REWRITE_TAC[integral_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; FORALL_IN_GSPEC; IMP_CONJ;
               RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_LOCALIZATION THEN
  ASM_SIMP_TAC[]);;

(* The same for the homomorphism of the localizations that h induces,        *)
(* localization_map (r,s) h m (IMAGE h m).                                   *)

let INTEGRAL_EXTENSION_LOCALIZATION_MAP = prove
 (`!r s (h:A->B) m.
        integral_extension (r,s) h /\ ring_multsys r m
        ==> integral_extension
             (ring_localization r m,ring_localization s (IMAGE h m))
             (localization_map (r,s) h m (IMAGE h m))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_EXTENSION_LOCALIZATION THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LOCALIZATION_MAP;
               LOCALIZATION_MAP_FRACTIONATE; SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The homogeneous form H(a,b) = a^n + sum_{i<n} c_i a^i b^(n-i) of a monic  *)
(* relation (clearing denominators): scaling, images, the UFD argument,      *)
(* fractions x = a/b with x * f(b) = f(a).                                   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_HOMOGENEOUS_SCALE = prove
 (`!r:A ring p a b c n.
        p IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> ring_add r (ring_pow r (ring_mul r p a) n)
              (ring_sum r {i | i < n}
                 (\i. ring_mul r (c i)
                        (ring_mul r (ring_pow r (ring_mul r p a) i)
                                    (ring_pow r (ring_mul r p b) (n - i))))) =
            ring_mul r (ring_pow r p n)
              (ring_add r (ring_pow r a n)
                 (ring_sum r {i | i < n}
                    (\i. ring_mul r (c i)
                           (ring_mul r (ring_pow r a i)
                                       (ring_pow r b (n - i))))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_POW; RING_SUM; RING_MUL_POW] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow r p n = ring_mul r (ring_pow r p i) (ring_pow r (p:A) (n - i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r c (ring_mul r (ring_mul r p a) (ring_mul r q b)) =
    ring_mul r (ring_mul r p q) (ring_mul r c (ring_mul r a (b:A)))`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let INTEGRAL_HOMOGENEOUS_HOMOMORPHIC_IMAGE = prove
 (`!r:A ring t:B ring f a b c n.
        ring_homomorphism(r,t) f /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> f(ring_add r (ring_pow r a n)
                (ring_sum r {i | i < n}
                   (\i. ring_mul r (c i)
                          (ring_mul r (ring_pow r a i)
                                      (ring_pow r b (n - i)))))) =
            ring_add t (ring_pow t (f a) n)
              (ring_sum t {i | i < n}
                 (\i. ring_mul t (f(c i))
                        (ring_mul t (ring_pow t (f a) i)
                                    (ring_pow t (f b) (n - i)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_SUM]) THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
   W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
     lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_MUL]));;

let RING_REGULAR_MUL_EQ_0 = prove
 (`!r a x:A.
        ring_regular r a /\ x IN ring_carrier r
        ==> (ring_mul r a x = ring_0 r <=> x = ring_0 r)`,
  REWRITE_TAC[ring_regular; ring_zerodivisor] THEN
  MESON_TAC[RING_MUL_RZERO]);;

let INTEGRAL_HOMOGENEOUS_CLEAR = prove
 (`!t:B ring x u d n.
        x IN ring_carrier t /\ ring_regular t u /\
        (!i. i < n ==> d i IN ring_carrier t)
        ==> (ring_add t (ring_pow t (ring_mul t x u) n)
               (ring_sum t {i | i < n}
                  (\i. ring_mul t (d i)
                         (ring_mul t (ring_pow t (ring_mul t x u) i)
                                     (ring_pow t u (n - i))))) = ring_0 t <=>
             ring_add t (ring_pow t x n)
               (ring_sum t {i | i < n}
                  (\i. ring_mul t (d i) (ring_pow t x i))) = ring_0 t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier t` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_regular]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:B ring`; `u:B`; `x:B`; `ring_1 t:B`; `d:num->B`; `n:num`]
    INTEGRAL_HOMOGENEOUS_SCALE) THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_1; RING_POW_ONE] THEN
  SUBGOAL_THEN `ring_mul t u x = ring_mul t x (u:B)` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_MUL_SYM]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum t {i | i < n}
      (\i. ring_mul t ((d:num->B) i)
             (ring_mul t (ring_pow t x i) (ring_1 t))) =
    ring_sum t {i | i < n} (\i. ring_mul t (d i) (ring_pow t x i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_regular t (ring_pow t (u:B) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_REGULAR_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_REGULAR_MUL_EQ_0; RING_ADD; RING_POW; RING_SUM]);;

(* The UFD argument: H(a,b) = 0 forces b to divide a.                        *)
let INTEGRAL_UFD_HOMOGENEOUS_DIVIDES = prove
 (`!r:A ring a b c n.
        UFD r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r) /\
        ring_add r (ring_pow r a n)
          (ring_sum r {i | i < n}
             (\i. ring_mul r (c i)
                    (ring_mul r (ring_pow r a i) (ring_pow r b (n - i))))) =
        ring_0 r
        ==> ring_divides r b a`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `UFD (r:A ring)
    ==> !b. b IN ring_carrier r
            ==> !a c n. a IN ring_carrier r /\
                        (!i. i < n ==> c i IN ring_carrier r) /\
                        ring_add r (ring_pow r a n)
                          (ring_sum r {i | i < n}
                             (\i. ring_mul r (c i)
                                    (ring_mul r (ring_pow r a i)
                                                (ring_pow r b (n - i))))) =
                        ring_0 r
                        ==> ring_divides r b a`
   (fun th -> MESON_TAC[th]) THEN
  DISCH_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP UFD_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC UFD_PRIME_FACTOR_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `c:num->A`; `n:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[RING_DIVIDES_ZERO] THEN
    UNDISCH_TAC
     `ring_add r (ring_pow r a n)
        (ring_sum r {i | i < n}
          (\i. ring_mul r ((c:num->A) i)
                 (ring_mul r (ring_pow r a i)
                             (ring_pow r (ring_0 r) (n - i))))) =
      ring_0 r` THEN
    SUBGOAL_THEN
     `ring_sum r {i | i < n}
        (\i. ring_mul r ((c:num->A) i)
               (ring_mul r (ring_pow r a i)
                           (ring_pow r (ring_0 r) (n - i)))) = ring_0 r`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_POW_ZERO; ARITH_RULE
       `i < n ==> ~(n - i = 0)`; RING_MUL_RZERO; RING_POW];
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]];
    MESON_TAC[RING_UNIT_DIVIDES_ANY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A`; `b:A`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `c:num->A`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r p (a:A)` MP_TAC THENL
   [MATCH_MP_TAC RING_PRIME_DIVIDES_POW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow r a n =
      ring_neg r (ring_sum r {i | i < n}
       (\i. ring_mul r ((c:num->A) i)
             (ring_mul r (ring_pow r a i)
                         (ring_pow r (ring_mul r p b) (n - i)))))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RNEG_UNIQUE THEN
      ASM_SIMP_TAC[RING_POW; RING_SUM];
      MATCH_MP_TAC RING_DIVIDES_NEG] THEN
    MATCH_MP_TAC RING_SUM_CLOSED THEN
    SIMP_TAC[RING_DIVIDES_0; RING_DIVIDES_ADD] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC RING_DIVIDES_LMUL THEN
           ASM_SIMP_TAC[RING_POW; RING_MUL]) THEN
    SUBGOAL_THEN `n - i = SUC(n - i - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
    GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
    THEN FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL2 THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:num->A`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a':A`; `b:A`; `c:num->A`; `n:num`]
    INTEGRAL_HOMOGENEOUS_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; RING_ADD; RING_SUM;
               INTEGRAL_DOMAIN_POW_EQ_0]);;

(* The homogeneous form vanishes iff the dehomogenized relation holds, for   *)
(* x with x * f(b) = f(a) and f(b) regular.                                  *)
let INTEGRAL_HOMOGENEOUS_RELATION = prove
 (`!r:A ring t:B ring f a b x c n.
        ring_homomorphism(r,t) f /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier t /\
        ring_regular t (f b) /\ ring_mul t x (f b) = f a /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> (f(ring_add r (ring_pow r a n)
                (ring_sum r {i | i < n}
                   (\i. ring_mul r (c i)
                          (ring_mul r (ring_pow r a i)
                                      (ring_pow r b (n - i)))))) = ring_0 t <=>
             ring_add t (ring_pow t x n)
               (ring_sum t {i | i < n}
                  (\i. ring_mul t (f(c i)) (ring_pow t x i))) = ring_0 t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `f:A->B`; `a:A`; `b:A`; `c:num->A`;
                 `n:num`] INTEGRAL_HOMOGENEOUS_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_HOMOGENEOUS_CLEAR THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* For a monomorphism f and x with x * f(b) = f(a), f(b) regular: x is in   *)
(* the image of f iff b divides a.                                           *)
let INTEGRAL_MONOMORPHISM_IN_IMAGE = prove
 (`!r:A ring t:B ring f a b x.
        ring_monomorphism(r,t) f /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier t /\
        ring_regular t (f b) /\ ring_mul t x (f b) = f a
        ==> (x IN IMAGE f (ring_carrier r) <=> ring_divides r b a)`,
  REWRITE_TAC[ring_monomorphism] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. d IN ring_carrier r ==> (f:A->B) d IN ring_carrier t`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier r
        ==> (f:A->B)(ring_mul r b d) = ring_mul t (f b) (f d)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; ring_divides] THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_mul t x ((f:A->B) b) = f a` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `ring_mul t ((f:A->B) b) (ring_sub t x (f d)) = ring_0 t`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_LDISTRIB] THEN
      SUBGOAL_THEN `ring_mul t ((f:A->B) b) x = f a` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:A` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[RING_REGULAR_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]]]);;

(* Elements of the fraction ring as fractions a/b.                           *)
let INTEGRAL_FRACTION_RING_DENOMINATOR = prove
 (`!r (x:(A#A)->bool).
        x IN ring_carrier(fraction_ring r)
        ==> ?a b. a IN ring_carrier r /\ ring_regular r b /\
                  ring_regular (fraction_ring r)
                    (ring_fractionate r {a | ring_regular r a} b) /\
                  ring_mul (fraction_ring r) x
                    (ring_fractionate r {a | ring_regular r a} b) =
                  ring_fractionate r {a | ring_regular r a} a`,
  REWRITE_TAC[fraction_ring] THEN
  SIMP_TAC[RING_LOCALIZATION_CARRIER; RING_MULTSYS_REGULAR] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `x:(A#A)->bool`; `a:A`; `b:A`] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IMP_REGULAR THEN
    MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
    ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM];
    MATCH_MP_TAC LOCALEQUIV_MUL_LCANCEL THEN
    ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM]]);;

(* Integrality in the fraction ring, cleared of denominators.                *)
let INTEGRAL_FRACTION_RING_RELATION = prove
 (`!r (x:(A#A)->bool).
        integral_element
          (r,fraction_ring r) (ring_fractionate r {a | ring_regular r a}) x
        ==> ?a b c n. a IN ring_carrier r /\ ring_regular r b /\
                      ring_regular (fraction_ring r)
                        (ring_fractionate r {a | ring_regular r a} b) /\
                      ring_mul (fraction_ring r) x
                        (ring_fractionate r {a | ring_regular r a} b) =
                      ring_fractionate r {a | ring_regular r a} a /\
                      (!i. i < n ==> c i IN ring_carrier r) /\
                      ring_add r (ring_pow r a n)
                        (ring_sum r {i | i < n}
                          (\i. ring_mul r (c i)
                                 (ring_mul r (ring_pow r a i)
                                             (ring_pow r b (n - i))))) =
                      ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:(A#A)->bool`]
    INTEGRAL_FRACTION_RING_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:((A#A)->bool) ring`;
                 `ring_fractionate r {a:A | ring_regular r a}`;
                 `x:(A#A)->bool`] INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:num->A`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_REGULAR_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:((A#A)->bool) ring`;
                 `ring_fractionate r {a:A | ring_regular r a}`;
                 `a:A`; `b:A`; `x:(A#A)->bool`; `c:num->A`; `n:num`]
    INTEGRAL_HOMOGENEOUS_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]);;

(* Integrally closed domains: the homogenized monic relations force          *)
(* divisibility.                                                             *)
let INTEGRALLY_CLOSED_ALT = prove
 (`!r:A ring.
        integrally_closed r <=>
        integral_domain r /\
        !a b c n.
          a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r) /\
          (!i. i < n ==> c i IN ring_carrier r) /\
          ring_add r (ring_pow r a n)
            (ring_sum r {i | i < n}
               (\i. ring_mul r (c i)
                      (ring_mul r (ring_pow r a i) (ring_pow r b (n - i))))) =
          ring_0 r
          ==> ring_divides r b a`,
  GEN_TAC THEN REWRITE_TAC[integrally_closed] THEN
  ASM_CASES_TAC `integral_domain(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:num->A`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_regular r (b:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
    ABBREV_TAC `x = ring_localequiv r {a:A | ring_regular r a} (a,b)` THEN
    SUBGOAL_THEN
     `x IN ring_carrier(fraction_ring r) /\
      ring_regular (fraction_ring r)
        (ring_fractionate r {a:A | ring_regular r a} b) /\
      ring_mul (fraction_ring r) x
        (ring_fractionate r {a:A | ring_regular r a} b) =
      ring_fractionate r {a | ring_regular r a} a`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[fraction_ring] THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_MULTSYS_REGULAR;
                   IN_ELIM_THM; LOCALEQUIV_MUL_LCANCEL] THEN
      MATCH_MP_TAC RING_UNIT_IMP_REGULAR THEN
      MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
      ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:((A#A)->bool) ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `a:A`; `b:A`; `x:(A#A)->bool`]
      INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->A`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:((A#A)->bool) ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `a:A`; `b:A`; `x:(A#A)->bool`;
                   `c:num->A`; `n:num`] INTEGRAL_HOMOGENEOUS_RELATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    X_GEN_TAC `x:(A#A)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_FRACTION_RING_RELATION) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:num->A`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_REGULAR_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:((A#A)->bool) ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `a:A`; `b:A`; `x:(A#A)->bool`]
      INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num->A`; `n:num`] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_REGULAR]]);;

(* ------------------------------------------------------------------------- *)
(* Divisors, units and fields. In a domain s, a nonzero element y integral   *)
(* over r divides a nonzero element of the image of r: peel off the constant *)
(* terms of a monic relation until one is nonzero (induction on the degree,  *)
(* with RING_MONIC_RELATION_FACTOR).                                         *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_DIVIDES_IMAGE = prove
 (`!r s (h:A->B) y.
        integral_domain s /\ ring_homomorphism(r,s) h /\
        integral_element (r,s) h y /\ ~(y = ring_0 s)
        ==> ?a. a IN ring_carrier r /\ ~(h a = ring_0 s) /\
                ring_divides s y (h a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `y:B`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
    SIMP_TAC[RING_ADD_RZERO; RING_1] THEN ASM_MESON_TAC[integral_domain];
    X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `y:B`; `\i:num. (h:A->B)(c i)`; `SUC n`]
    RING_MONIC_RELATION_FACTOR) THEN
  ASM_SIMP_TAC[NOT_SUC; SUC_SUB1] THEN
  ABBREV_TAC
   `w = ring_add s (ring_pow s y n)
          (ring_sum s {i | i < n}
             (\i. ring_mul s ((h:A->B)(c(i + 1))) (ring_pow s y i)))` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  ASM_CASES_TAC `(h:A->B)(c 0) = ring_0 s` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `\i. (c:num->A)(i + 1)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      UNDISCH_TAC
       `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]];
    EXISTS_TAC `(c:num->A) 0` THEN ASM_SIMP_TAC[LT_0; ring_divides] THEN
    EXISTS_TAC `ring_neg s w:B` THEN ASM_SIMP_TAC[RING_NEG] THEN
    UNDISCH_TAC `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (s:B ring) a (ring_mul s y w) = ring_0 s
      ==> a = ring_mul s y (ring_neg s w)`) THEN
    ASM_SIMP_TAC[LT_0]]);;

(* If h is injective and the inverse in s of h a is integral over r, then a  *)
(* is a unit of r: a monic relation for 1/(h a) of degree n times (h a)^n is *)
(* the image of 1 + sum_{i<n} c_i a^(n-i) (INTEGRAL_HOMOGENEOUS_RELATION),   *)
(* so a divides 1. So for an injective integral extension the units of r are *)
(* the elements that become units of s.                                      *)
let INTEGRAL_ELEMENT_INV_UNIT = prove
 (`!r s (h:A->B) a.
        ring_monomorphism(r,s) h /\ a IN ring_carrier r /\
        ring_unit s (h a) /\ integral_element (r,s) h (ring_inv s (h a))
        ==> ring_unit r a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `ring_inv s ((h:A->B) a)`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `ring_1 r:A`; `a:A`;
                 `ring_inv s ((h:A->B) a)`; `c:num->A`; `n:num`]
    INTEGRAL_HOMOGENEOUS_RELATION) THEN
  ASM_SIMP_TAC[RING_1; RING_INV; RING_UNIT_IMP_REGULAR; RING_MUL_LINV;
               RING_UNIT_IN_CARRIER; RING_POW_ONE; RING_MUL_LID; RING_POW] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r)
      (ring_sum r {i | i < n}
         (\i. ring_mul r ((c:num->A) i) (ring_pow r a (n - i)))) =
    ring_0 r`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_DIVIDES_ONE] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD_LCANCEL THEN
  EXISTS_TAC `ring_sum r {i | i < n}
                (\i. ring_mul r ((c:num->A) i) (ring_pow r a (n - i)))` THEN
  REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_ADD_SYM; RING_SUM; RING_1; RING_DIVIDES_0];
    MATCH_MP_TAC RING_DIVIDES_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_DIVIDES_LMUL THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `1`; `n - i:num`]
      RING_DIVIDES_POW_LE) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let INTEGRAL_EXTENSION_UNIT = prove
 (`!r s (h:A->B) a.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        a IN ring_carrier r
        ==> (ring_unit s (h a) <=> ring_unit r a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a:A`]
      INTEGRAL_ELEMENT_INV_UNIT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[integral_extension; ring_unit]) THEN
    ASM_MESON_TAC[RING_INV];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_MESON_TAC[integral_extension]]);;

(* If s is an integral domain containing r (h injective) and integral over   *)
(* it, then r is a field iff s is.                                           *)
let INTEGRAL_EXTENSION_FIELD = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        integral_domain s
        ==> (field r <=> field s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN EQ_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[integral_domain];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `y:B`]
      INTEGRAL_ELEMENT_DIVIDES_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[integral_extension]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_UNIT_DIVISOR; RING_UNIT_HOMOMORPHIC_IMAGE;
                  RING_HOMOMORPHISM_0];
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ASM_MESON_TAC[INTEGRAL_EXTENSION_UNIT; RING_MONOMORPHISM_EQ_0;
                  RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Integrally closed domains.                                                *)
(* ------------------------------------------------------------------------- *)

let UFD_IMP_INTEGRALLY_CLOSED = prove
 (`!r:A ring. UFD r ==> integrally_closed r`,
  SIMP_TAC[INTEGRALLY_CLOSED_ALT; UFD_IMP_INTEGRAL_DOMAIN] THEN
  MESON_TAC[INTEGRAL_UFD_HOMOGENEOUS_DIVIDES]);;

let PID_IMP_INTEGRALLY_CLOSED = prove
 (`!r:A ring. PID r ==> integrally_closed r`,
  SIMP_TAC[PID_IMP_UFD; UFD_IMP_INTEGRALLY_CLOSED]);;

let FIELD_IMP_INTEGRALLY_CLOSED = prove
 (`!r:A ring. field r ==> integrally_closed r`,
  SIMP_TAC[FIELD_IMP_PID; PID_IMP_INTEGRALLY_CLOSED]);;

let INTEGRALLY_CLOSED_INTEGER_RING = prove
 (`integrally_closed integer_ring`,
  SIMP_TAC[UFD_INTEGER_RING; UFD_IMP_INTEGRALLY_CLOSED]);;

(* In a field of characteristic 0, the integral elements (over Z) of the     *)
(* prime subfield are the integers.                                          *)
let INTEGRAL_ELEMENT_PRIME_SUBFIELD = prove
 (`!k:A ring x.
        field k /\ ring_char k = 0 /\
        x IN ring_carrier(subfield_generated k {}) /\
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> ?n. x = ring_of_int k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`; `x:A`]
    SUBFIELD_GENERATED_QUOTIENTS) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_CARRIER_SUBRING_GENERATED_EMPTY] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':A`; `b':A`; `a:int`; `b:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_monomorphism(integer_ring,k) (ring_of_int k:int->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_regular k (ring_of_int k (b:int):A) /\
    ring_mul k x (ring_of_int k b) = ring_of_int k a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; RING_OF_INT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_unit k (ring_of_int k (b:int):A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_INT]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_INV; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int k:int->A`;
                 `a:int`; `b:int`; `x:A`] INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
  ASM_REWRITE_TAC[CONJUNCT1 INTEGER_RING; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]] THEN
  MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int k:int->A`; `x:A`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->int`] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_UFD_HOMOGENEOUS_DIVIDES THEN
  MAP_EVERY EXISTS_TAC [`c:num->int`; `n:num`] THEN
  REWRITE_TAC[UFD_INTEGER_RING; CONJUNCT1 INTEGER_RING; IN_UNIV] THEN
  UNDISCH_TAC `ring_monomorphism(integer_ring,k) (ring_of_int k:int->A)` THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CONJUNCT1 INTEGER_RING; IN_UNIV] THEN
  MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int k:int->A`;
                 `a:int`; `b:int`; `x:A`; `c:num->int`; `n:num`]
    INTEGRAL_HOMOGENEOUS_RELATION) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  CONJUNCT1 INTEGER_RING; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* Integral closures in fields are integrally closed.                        *)
let INTEGRALLY_CLOSED_INTEGRAL_CLOSURE = prove
 (`!r:A ring l:B ring h.
        field l /\ ring_homomorphism(r,l) h
        ==> integrally_closed
              (subring_generated l {x | integral_element (r,l) h x})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. integral_element
          (subring_generated l {x | integral_element (r,l) h x},l) I x
        ==> x IN {x | integral_element (r:A ring,l:B ring) h x}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[INTEGRAL_CLOSURE_IDEMPOT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:A->B`]
    INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`{x | integral_element (r:A ring,l:B ring) h x}`,`s:B->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `R = subring_generated l (s:B->bool)` THEN
  SUBGOAL_THEN
   `ring_carrier R = (s:B->bool) /\ ring_0 R = ring_0 l /\
    ring_mul R = ring_mul l /\ ring_homomorphism (R,l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    SIMP_TAC[ASSUME `(s:B->bool) subring_of l`;
             CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN CONJ_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:num->B`; `n:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `y = ring_mul l a (ring_inv l (b:B))` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l /\ ring_mul l y b = a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    SUBGOAL_THEN `ring_unit l (b:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `y:B` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->B`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `l:B ring`; `I:B->B`; `a:B`; `b:B`; `y:B`;
                   `c:num->B`; `n:num`] INTEGRAL_HOMOGENEOUS_RELATION) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_MESON_TAC[RING_MUL_SYM]]);;

(* The divisibility criterion in the form used for Dedekind domains.         *)
let INTEGRALLY_CLOSED_DIVIDES = prove
 (`!r (a:A) b n c.
        integrally_closed r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r) /\
        (!i. i < n ==> c(i) IN ring_carrier r) /\
        ring_pow r a n =
          ring_sum r {i | i < n}
            (\i. ring_mul r (c i)
                   (ring_mul r (ring_pow r a i) (ring_pow r b (n - i))))
        ==> ring_divides r b a`,
  REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i. ring_neg r ((c:num->A) i)`; `n:num`] THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  MATCH_MP_TAC(MESON[RING_ADD_RNEG; RING_SUM]
   `ring_sum r s g = ring_neg r (ring_sum r s f)
    ==> ring_add r (ring_sum r (s:num->bool) f) (ring_sum r s g) =
        ring_0 (r:A ring)`) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL_LNEG; RING_MUL; RING_POW]);;

let INTEGRAL_ELEMENT_FRACTION_IN_IMAGE = prove
 (`!(r:A ring) (w:W ring) u y.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
               ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        integral_element (r,w) u y
        ==> y IN IMAGE u (ring_carrier r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))
     MP_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_EXPLICIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ring_regular w ((u:A->W) q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_REGULAR; RING_HOMOMORPHISM_IN_CARRIER] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `p:A`; `q:A`; `y:W`]
    INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[RING_MUL_SYM] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
    ASM_MESON_TAC[RING_MUL_SYM; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC INTEGRAL_UFD_HOMOGENEOUS_DIVIDES THEN
  MAP_EVERY EXISTS_TAC [`c:num->A`; `n:num`] THEN
  ASM_SIMP_TAC[PID_IMP_UFD] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `p:A`; `q:A`; `y:W`;
                 `c:num->A`; `n:num`] INTEGRAL_HOMOGENEOUS_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_MUL_SYM; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; lhs w]
      RING_MONOMORPHISM_EQ_0)) THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM]]);;

let INTEGRALLY_CLOSED_INTEGRAL_IMAGE = prove
 (`!(r:A ring) (l:C ring) h y.
        integrally_closed r /\ ring_monomorphism(fraction_ring r,l) h /\
        y IN IMAGE h (ring_carrier(fraction_ring r)) /\
        integral_element (r,l) (h o ring_fractionate r {a | ring_regular r a})
                         y
        ==> y IN IMAGE (h o ring_fractionate r {a | ring_regular r a})
                       (ring_carrier r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:A#A->bool` STRIP_ASSUME_TAC)
    MP_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `l:C ring`;
                 `ring_fractionate (r:A ring) {a | ring_regular r a}`;
                 `h:(A#A->bool)->C`; `q:A#A->bool`]
    INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_FRACTIONATE;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `integrally_closed(r:A ring)` THEN
  REWRITE_TAC[integrally_closed] THEN
  DISCH_THEN(MP_TAC o SPEC `q:A#A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_IMAGE; o_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral closure and localization.                                        *)
(* ------------------------------------------------------------------------- *)

(* Finitely many elements of a localization have a common denominator (a     *)
(* generic fact about ring_localization; natural home ringtheory.ml).        *)

let RING_LOCALIZATION_COMMON_DENOMINATOR = prove
 (`!r s t:(A#A->bool)->bool.
        ring_multsys r s /\ FINITE t /\
        t SUBSET ring_carrier(ring_localization r s)
        ==> ?d. d IN s /\
                !x. x IN t
                    ==> ?a. a IN ring_carrier r /\
                            ring_mul (ring_localization r s)
                              (ring_fractionate r s d) x =
                            ring_fractionate r s a`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_multsys; SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:A#A->bool`; `t:(A#A->bool)->bool`] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `y IN ring_carrier(ring_localization r (s:A->bool))` THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul r d b:A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_MUL th; GSYM RING_MUL_ASSOC;
    RING_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER;
    LOCALEQUIV_MUL_RCANCEL]) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_mul r d a:A` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  X_GEN_TAC `x:A#A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A#A->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r b c:A` THEN
  SUBGOAL_THEN `x IN ring_carrier(ring_localization r (s:A->bool))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
    `ring_fractionate r s (d:A)`; `ring_fractionate r s (b:A)`]
    RING_MUL_SYM) THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_MUL th; GSYM RING_MUL_ASSOC;
    RING_FRACTIONATE_IN_CARRIER]));;

(* Localizations of integrally closed domains at multiplicative sets not     *)
(* containing 0 are integrally closed. Route: INTEGRALLY_CLOSED_ALT on both  *)
(* sides. Given H(x,y) = 0 in the localization (f = ring_fractionate), take  *)
(* a common denominator d of x, y and the coefficients c_i: f d x = f a,     *)
(* f d y = f b and f d c_i = f e_i. By the local lemma the image of the      *)
(* homogeneous form H(da,b) with coefficients d^(n-1-i) e_i is               *)
(* f(d)^n f(d)^n H(x,y) = 0; f is injective, so b divides da, and as f d is  *)
(* a unit, y divides x.                                                      *)

let INTEGRALLY_CLOSED_LOCALIZATION = prove
 (`!r s:A->bool.
        integrally_closed r /\ ring_multsys r s /\ ~(ring_0 r IN s)
        ==> integrally_closed (ring_localization r s)`,
  let lemma = prove
   (`!r t (f:A->B) d a b e x y c n.
        ring_homomorphism(r,t) f /\
        d IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier t /\ y IN ring_carrier t /\
        ring_mul t (f d) x = f a /\ ring_mul t (f d) y = f b /\
        (!i. i < n ==> e i IN ring_carrier r /\ c i IN ring_carrier t /\
                       ring_mul t (f d) (c i) = f(e i))
        ==> f(ring_add r (ring_pow r (ring_mul r d a) n)
                (ring_sum r {i | i < n}
                   (\i. ring_mul r (ring_mul r (ring_pow r d (n - SUC i)) (e i))
                          (ring_mul r (ring_pow r (ring_mul r d a) i)
                                      (ring_pow r b (n - i)))))) =
            ring_mul t (ring_pow t (f d) n)
              (ring_mul t (ring_pow t (f d) n)
                (ring_add t (ring_pow t x n)
                  (ring_sum t {i | i < n}
                    (\i. ring_mul t (c i)
                           (ring_mul t (ring_pow t x i)
                                       (ring_pow t y (n - i)))))))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_AND_THM;
                TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->B) d IN ring_carrier t` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `t:B ring`; `f:A->B`; `ring_mul r d a:A`; `b:A`;
      `\i. ring_mul r (ring_pow r d (n - SUC i)) ((e:num->A) i)`; `n:num`]
     INTEGRAL_HOMOGENEOUS_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    UNDISCH_THEN `ring_mul t ((f:A->B) d) x = f a` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `ring_mul t ((f:A->B) d) y = f b` (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`t:B ring`; `(f:A->B) d`; `x:B`; `y:B`; `c:num->B`; `n:num`]
      INTEGRAL_HOMOGENEOUS_SCALE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`t:B ring`; `(f:A->B) d`; `ring_mul t ((f:A->B) d) x`;
                   `ring_mul t ((f:A->B) d) y`; `c:num->B`; `n:num`]
      INTEGRAL_HOMOGENEOUS_SCALE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `n - i = SUC(n - SUC i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
       MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
    UNDISCH_THEN `!i:num. i < n ==> ring_mul t ((f:A->B) d) (c i) = f(e i)`
     (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(c:num->B) i IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; ring_pow; RING_MUL; RING_POW] THEN
    RING_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "div"))
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_LOCALIZATION] THEN
  SUBGOAL_THEN
   `ring_monomorphism (r,ring_localization r s)
                      (ring_fractionate r (s:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_FRACTIONATE_GEN; SUBSET; IN_ELIM_THM;
                 INTEGRAL_DOMAIN_REGULAR] THEN
    ASM_MESON_TAC[RING_MULTSYS];
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)] THEN
  MAP_EVERY X_GEN_TAC
   [`x:A#A->bool`; `y:A#A->bool`; `c:num->A#A->bool`; `n:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
    `(x:A#A->bool) INSERT y INSERT IMAGE (c:num->A#A->bool) {i | i < n}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT; INSERT_SUBSET;
               SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FORALL_IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (ring_localization r s) (ring_fractionate r s (d:A)) /\
    ring_fractionate r s d IN ring_carrier (ring_localization r s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_FRACTIONATE; RING_FRACTIONATE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_associates (ring_localization r s) y (ring_fractionate r s b) /\
    ring_associates (ring_localization r s) x
      (ring_fractionate r s (ring_mul r d a:A))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    UNDISCH_THEN `ring_mul (ring_localization r s) (ring_fractionate r s d) x =
                  ring_fractionate r s (a:A)` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `ring_mul (ring_localization r s) (ring_fractionate r s d) y =
                  ring_fractionate r s (b:A)` (SUBST1_TAC o SYM) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_ASSOCIATES_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_ASSOCIATES_TRANS THEN
      EXISTS_TAC `ring_mul (ring_localization r s)
                    (ring_fractionate r s (d:A)) x` THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_ASSOCIATES_LMUL THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  REMOVE_THEN "div" (MP_TAC o SPECL
   [`ring_mul r d a:A`; `b:A`;
    `\i. ring_mul r (ring_pow r d (n - SUC i)) ((e:num->A) i)`; `n:num`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(MATCH_MP RING_ASSOCIATES_EQ_0 (ASSUME
       `ring_associates (ring_localization r s) y
                        (ring_fractionate r s (b:A))`)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
      ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM; RING_MUL] THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
        `ring_fractionate r (s:A->bool)`; `d:A`; `a:A`; `b:A`; `e:num->A`;
        `x:A#A->bool`; `y:A#A->bool`; `c:num->A#A->bool`; `n:num`]
        lemma) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
      `ring_fractionate r (s:A->bool)`; `b:A`; `ring_mul r d a:A`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC RING_ASSOCIATES_DIVIDES THEN
    ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN ASM_REWRITE_TAC[]]);;

(* Scaling a monic relation: if h(e) kills a monic relation of x and brings  *)
(* its coefficients c_i into the image of r (h(e) c_i = h(a_i)), then h(e) x *)
(* is integral over r. It is a root of X^n + sum_{i<n} h(a_i e^(n-1-i)) X^i, *)
(* whose value at h(e) x is h(e)^n times the relation.                       *)

let INTEGRAL_ELEMENT_SCALE = prove
 (`!r t (h:A->B) e a c n x.
        ring_homomorphism(r,t) h /\ e IN ring_carrier r /\
        x IN ring_carrier t /\
        (!i. i < n ==> a i IN ring_carrier r /\ c i IN ring_carrier t /\
                       ring_mul t (h e) (c i) = h(a i)) /\
        ring_mul t (h e)
          (ring_add t (ring_pow t x n)
             (ring_sum t {i | i < n}
                (\i. ring_mul t (c i) (ring_pow t x i)))) = ring_0 t
        ==> integral_element (r,t) h (ring_mul t (h e) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coeff")
     MP_TAC)))) THEN
  SUBGOAL_THEN `(h:A->B) e IN ring_carrier t` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `n:num` num_CASES)
  THENL
   [ASM_SIMP_TAC[ring_pow; LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_ADD_RZERO;
                 RING_1; RING_MUL_RID; RING_MUL_LZERO; INTEGRAL_ELEMENT_0];
    DISCH_THEN(LABEL_TAC "rel")] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`SUC k`; `\i. ring_mul r ((a:num->A) i) (ring_pow r e (k - i))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul t (ring_pow t ((h:A->B) e) (SUC k))
      (ring_add t (ring_pow t x (SUC k))
        (ring_sum t {i | i < SUC k}
           (\i. ring_mul t (c i) (ring_pow t x i))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [CONJUNCT2 ring_pow] THEN
    REMOVE_THEN "rel" MP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (t:B ring) x p = ring_0 t
      ==> ring_mul t (ring_mul t x y) p = ring_0 t`) THEN
    ASM_SIMP_TAC[RING_POW; RING_ADD; RING_SUM]] THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_POW; RING_SUM; RING_MUL_POW] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW;
               RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                     MATCH_MP RING_HOMOMORPHISM_POW th;
                                     RING_POW]) THEN
  USE_THEN "coeff" (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (SUBST1_TAC o SYM)) o C MATCH_MP (ASSUME `i < SUC k`)) THEN
  SUBGOAL_THEN
   `ring_pow t ((h:A->B) e) k =
    ring_mul t (ring_pow t (h e) (k - i)) (ring_pow t (h e) i)`
   (fun th -> REWRITE_TAC[ring_pow; th])
  THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (t:B ring) (ring_mul t (ring_mul t e c) q) (ring_mul t p y) =
    ring_mul t (ring_mul t e (ring_mul t q p)) (ring_mul t c y)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* Clearing denominators in a field of fractions: for k a field of fractions *)
(* of r along h and x in l integral over k along g, some nonzero d in r      *)
(* makes g(h(d)) x integral over r. Bring the coefficients of a monic        *)
(* relation of x over k to a common denominator d                            *)
(* (FRACTION_FIELD_COMMON_DENOMINATOR) and scale by g(h(d))                  *)
(* (INTEGRAL_ELEMENT_SCALE along g o h).                                     *)

let INTEGRAL_ELEMENT_DENOMINATOR = prove
 (`!r k l (h:A->B) (g:B->C) x.
        field_of_fractions (r,k) h /\ ring_homomorphism(k,l) g /\
        integral_element (k,l) g x
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                integral_element (r,l) (g o h) (ring_mul l (g(h d)) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`; `x:C`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `c:num->B`;
                 `{i:num | i < n}`] FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num->A` (LABEL_TAC "den")))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:B->C)((h:A->B) d) = (g o h) d` SUBST1_TAC THENL
   [REWRITE_TAC[o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SCALE THEN
  MAP_EVERY EXISTS_TAC
   [`a:num->A`; `\i:num. (g:B->C)((c:num->B) i)`; `n:num`] THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "den" (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM) o
      C MATCH_MP (ASSUME `i < n:num`)) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* Clearing denominators: if b/1 in the localization of s at h(m) is         *)
(* integral over the localization of r at m, then h(t) b is integral over r  *)
(* for some t in m. Bring the coefficients of a monic relation to a common   *)
(* denominator d and scale by h(d) (INTEGRAL_ELEMENT_SCALE in the            *)
(* localization of s); the relation of h(d) b over r that results holds in s *)
(* up to a factor h(t1) with t1 in m, so scale again, by h(t1).              *)

let INTEGRAL_ELEMENT_FRACTIONATE = prove
 (`!r s (h:A->B) m g b.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a)) /\
        b IN ring_carrier s /\
        integral_element (ring_localization r m,
                          ring_localization s (IMAGE h m)) g
                         (ring_fractionate s (IMAGE h m) b)
        ==> ?t. t IN m /\ integral_element (r,s) h (ring_mul s (h t) b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "comm")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,ring_localization s (IMAGE (h:A->B) m))
                     (ring_fractionate s (IMAGE h m)) /\
    !p. p IN ring_carrier s
        ==> (ring_fractionate s (IMAGE (h:A->B) m) p =
             ring_0(ring_localization s (IMAGE h m)) <=>
             ?t. t IN m /\ ring_mul s (h t) p = ring_0 s)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_FRACTIONATE_EQ_0_GEN;
                 EXISTS_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_localization s (IMAGE (h:A->B) m)` THEN
  ABBREV_TAC `j = ring_fractionate s (IMAGE (h:A->B) m)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l) ((j:B->B#B->bool) o (h:A->B)) /\
    (!x. x IN ring_carrier r ==> h x IN ring_carrier s) /\
    (!y. y IN ring_carrier s ==> j y IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`; `l:(B#B->bool)ring`;
                 `g:(A#A->bool)->(B#B->bool)`; `(j:B->B#B->bool) b`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `e:num->(A#A->bool)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                 `IMAGE (e:num->(A#A->bool)) {i | i < n}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "den")) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:(B#B->bool)ring`; `(j:B->B#B->bool) o (h:A->B)`; `d:A`;
    `a:num->A`; `\i:num. (g:(A#A->bool)->(B#B->bool)) (e i)`; `n:num`;
    `(j:B->B#B->bool) b`] INTEGRAL_ELEMENT_SCALE) THEN
  ASM_SIMP_TAC[o_THM; RING_MUL_RZERO] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "den" (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "deni") o
      C MATCH_MP (ASSUME `i < n:num`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REMOVE_THEN "comm" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    REMOVE_THEN "deni" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(ring_localization r m,l)
                       (g:(A#A->bool)->(B#B->bool))`)) THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(s,l) (j:B->B#B->bool)`))] THEN
  ABBREV_TAC `y = ring_mul s ((h:A->B) d) b` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:(B#B->bool)ring`;
                 `(j:B->B#B->bool) o (h:A->B)`; `(j:B->B#B->bool) y`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `c:num->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `l:(B#B->bool)ring`; `j:B->B#B->bool`; `y:B`;
                 `ring_1 s:B`; `(j:B->B#B->bool) y`;
                 `\i. (h:A->B)((c:num->A) i)`; `k:num`]
    INTEGRAL_HOMOGENEOUS_RELATION) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE; RING_MUL_RID; RING_POW; RING_REGULAR_1;
               RING_ADD; RING_SUM; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
                `ring_homomorphism(s,l) (j:B->B#B->bool)`)] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t1:A) IN ring_carrier r /\ ring_mul r t1 d IN m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul r t1 d:A` THEN ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
   (ASSUME `ring_homomorphism(r,s) (h:A->B)`)) THEN
  SUBGOAL_THEN
   `ring_mul s ((h:A->B)(ring_mul r t1 d)) b = ring_mul s (h t1) y`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_SCALE THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. ring_mul r t1 ((c:num->A) i)`; `\i:num. (h:A->B)((c:num->A) i)`;
    `k:num`] THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* The integral closure of the localization of r at m in the localization of *)
(* s at h(m) consists of the fractions b/h(t) with b in the integral closure *)
(* of r in s and t in m.                                                     *)

let INTEGRAL_CLOSURE_LOCALIZATION = prove
 (`!r s (h:A->B) m g.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a))
        ==> {x | integral_element (ring_localization r m,
                              ring_localization s (IMAGE h m)) g x} =
            {ring_localequiv s (IMAGE h m) (b,h t) | b,t |
             b IN {x | integral_element (r,s) h x} /\ t IN m}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_multsys s (IMAGE (h:A->B) m) /\
    !x. x IN ring_carrier r ==> h x IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_LOCALIZATION THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B#B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM;
               IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `u:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC))
   SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(t0:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`;
                 `g:(A#A->bool)->(B#B->bool)`; `b:B`]
    INTEGRAL_ELEMENT_FRACTIONATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_fractionate s (IMAGE (h:A->B) m) b =
      ring_mul (ring_localization s (IMAGE h m))
       (ring_localequiv s (IMAGE h m) (b,h t0))
       ((g:(A#A->bool)->(B#B->bool)) (ring_fractionate r m t0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LOCALEQUIV_MUL_LCANCEL THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ ring_mul r t t0 IN m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul s ((h:A->B) t) b`; `ring_mul r t t0:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:B ring`; `IMAGE (h:A->B) m`; `b:B`; `(h:A->B) t0`;
                 `ring_mul s ((h:A->B) t) b`; `(h:A->B)(ring_mul r t t0)`]
    RING_LOCALEQUIV_EQUIV) THEN
  ASM_SIMP_TAC[RING_MUL; FUN_IN_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV; RING_MUL; FUN_IN_IMAGE] THEN
  EXISTS_TAC `(h:A->B) t0` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; MATCH_MP RING_HOMOMORPHISM_MUL
   (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (s:B ring) u
     (ring_sub s (ring_mul s b (ring_mul s x y))
                 (ring_mul s (ring_mul s x b) y)) =
    ring_0 s`) THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Integral elements over any ring: intermediate rings, monic divisors,      *)
(* minimal polynomials, traces and norms.                                    *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_INTERMEDIATE = prove
 (`!r:A ring s:B ring t:C ring f g x.
        ring_homomorphism(r,s) f /\ ring_homomorphism(s,t) g /\
        integral_element (r,t) (g o f) x
        ==> integral_element (s,t) g x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) ((g:B->C) o (f:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (f:A->B)`; `x:C`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `(f:A->B) o (c:num->A)`] THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]);;

(* So if t is integral over r, it is integral over an intermediate ring s.   *)

let INTEGRAL_EXTENSION_INTERMEDIATE = prove
 (`!r s t (f:A->B) (g:B->C).
        ring_homomorphism(r,s) f /\ ring_homomorphism(s,t) g /\
        integral_extension (r,t) (g o f)
        ==> integral_extension (s,t) g`,
  REWRITE_TAC[integral_extension] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_INTERMEDIATE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->B`] THEN ASM_SIMP_TAC[]);;

let INTEGRAL_ELEMENT_MONIC_DIVISOR = prove
 (`!r:A ring k:B ring h p q.
        ring_homomorphism(r,k) h /\ field k /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        q IN ring_carrier(poly_ring r (:1)) /\ monic r q /\
        ring_divides (poly_ring k (:1)) p (h o q)
        ==> !i. integral_element (r,k) h (coeff i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`k:B ring`; `p:(1->num)->B`]
    SPLITTING_EXTENSION_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[MONIC_IMP_NONZERO; RING_POLYNOMIAL;
                  FIELD_IMP_NONTRIVIAL_RING];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(B#num)ring`; `e:B->B#num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_EXTENSION_SPLITS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[poly_splits_over; field_extension] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) ((e:B->B#num) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ABBREV_TAC
   `S = {x | integral_element (r,l) ((e:B->B#num) o (h:A->B)) x}` THEN
  SUBGOAL_THEN `(S:B#num->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic l ((e:B->B#num) o (p:(1->num)->B))` ASSUME_TAC THENL
   [REWRITE_TAC[monic; COEFF_COMPOSE] THEN
    SUBGOAL_THEN `poly_deg l ((e:B->B#num) o (p:(1->num)->B)) = poly_deg k p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN
      ASM_MESON_TAC[RING_POLYNOMIAL];
      ALL_TAC] THEN
    UNDISCH_TAC `monic k (p:(1->num)->B)` THEN REWRITE_TAC[monic] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier(poly_ring l (:1)) /\
        ((e:B->B#num) o (h:A->B)) o (q:(1->num)->A) =
        poly_mul l ((e:B->B#num) o (p:(1->num)->B)) s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM o_ASSOC] THEN
    MP_TAC(ISPECL [`poly_ring (k:B ring) (:1)`;
                   `poly_ring (l:(B#num)ring) (:1)`;
                   `\p:(1->num)->B. (e:B->B#num) o p`;
                   `p:(1->num)->B`;
                   `(h:A->B) o (q:(1->num)->A)`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
    REWRITE_TAC[ring_divides; POLY_RING_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\
        poly_eval l ((e:B->B#num) o (p:(1->num)->B)) z = ring_0 l
        ==> z IN S`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B#num` THEN STRIP_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; integral_element] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:(1->num)->A` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
    SUBGOAL_THEN
     `(e:B->B#num) o (p:(1->num)->B) IN ring_carrier(poly_ring l (:1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_MUL o lhand o snd) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(B#num)ring`; `S:B#num->bool`;
                 `(e:B->B#num) o (p:(1->num)->B)`]
    POLY_SPLITS_IN_SUBRING_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP POLY_SPLITS_IN_CARRIER) THEN
  DISCH_THEN(MP_TAC o SPEC `(\v:1. i:num)` o
    MATCH_MP POLY_MONOMIAL_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_THM] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:(B#num)ring`;
                 `h:A->B`; `e:B->B#num`;
                 `coeff i (p:(1->num)->B)`]
    INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COEFF] THEN
  ASM_MESON_TAC[POLY_MONOMIAL_IN_CARRIER]);;

let INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL = prove
 (`!r:A ring k:B ring l:C ring h g x.
        ring_homomorphism(r,k) h /\ field_extension(k,l) g /\
        integral_element (r,l) (g o h) x
        ==> algebraic_over (k,l) g x /\
            !i. integral_element (r,k) h
                  (coeff i (minimal_polynomial (k,l) g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(h:A->B) o (q:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic k ((h:A->B) o (q:(1->num)->A))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `q:(1->num)->A`]
      MONIC_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k,l) (g:B->C) (\v:1. x) ((h:A->B) o (q:(1->num)->A)) =
    ring_0 l`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; o_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (g:B->C) x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_over] THEN
    EXISTS_TAC `(h:A->B) o (q:(1->num)->A)` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MONIC_DIVISOR THEN
  EXISTS_TAC `q:(1->num)->A` THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_DIVIDES; MINIMAL_POLYNOMIAL_IN_CARRIER;
               MINIMAL_POLYNOMIAL_MONIC]);;

let ALGEBRA_TRACE_NORM_INTEGRAL = prove
 (`!r:A ring k:B ring l:C ring h g x.
        ring_homomorphism(r,k) h /\ finite_extension(k,l) g /\
        integral_element (r,l) (g o h) x
        ==> integral_element (r,k) h (algebra_trace (k,l) g x) /\
            integral_element (r,k) h (algebra_norm (k,l) g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                 `x:C`] INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_MINIMAL_POLYNOMIAL;
               ALGEBRA_NORM_MINIMAL_POLYNOMIAL] THEN
  ABBREV_TAC `S = {y | integral_element (r,k) (h:A->B) y}` THEN
  SUBGOAL_THEN `(S:B->bool) subring_of k` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. coeff i (minimal_polynomial (k,l) (g:B->C) x) IN (S:B->bool)`
  MP_TAC THENL [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. integral_element (r,k) (h:A->B) y <=> y IN S`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
  REPEAT(FIRST[CONJ_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC;
                MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_MUL;
                MATCH_MP_TAC IN_SUBRING_NEG; MATCH_MP_TAC IN_SUBRING_NUM;
                MATCH_MP_TAC IN_SUBRING_1]));;

(* ------------------------------------------------------------------------- *)
(* Integrally closed domains with a field of fractions: the minimal          *)
(* polynomial criterion, traces, norms and units.                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS = prove
 (`!r:A ring k:B ring h.
        field_of_fractions (r,k) h
        ==> (integrally_closed r <=>
             !x. integral_element (r,k) h x
                 ==> x IN IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)
   (ASSUME `ring_monomorphism(r,k) (h:A->B)`)) THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r /\ ~(b = ring_0 r)
         ==> ring_regular k ((h:A->B) b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
      check (fun th -> is_forall(concl th) &&
             fst(dest_var(fst(dest_forall(concl th)))) = "x")) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul k x ((h:A->B) b) = h a` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul k ((h:A->B) b) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `x:B`]
      INTEGRAL_ELEMENT_EXPLICIT) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`; `b:A`; `x:B`]
      INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num->A`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`; `b:A`; `x:B`;
                   `c:num->A`; `n:num`] INTEGRAL_HOMOGENEOUS_RELATION) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM];
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:num->A`; `n:num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~((h:A->B) b = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?x:B. x IN ring_carrier k /\ ring_mul k x (h b) = h(a:A)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_mul k ((h:A->B) a) (ring_inv k (h b))` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`; `b:A`; `x:B`]
      INTEGRAL_MONOMORPHISM_IN_IMAGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `c:num->A`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`; `b:A`; `x:B`;
                   `c:num->A`; `n:num`] INTEGRAL_HOMOGENEOUS_RELATION) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]]);;

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL = prove
 (`!r:A ring k:B ring l:C ring h g x.
        integrally_closed r /\ field_of_fractions (r,k) h /\
        field_extension(k,l) g /\ algebraic_over (k,l) g x
        ==> (integral_element (r,l) (g o h) x <=>
             !i. coeff i (minimal_polynomial (k,l) g x) IN
                 IMAGE h (ring_carrier r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
      INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                   `x:C`] INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->A`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k,l) (g:B->C)`)) THEN
  MP_TAC(ISPECL [`g:B->C`; `k:B ring`; `l:C ring`; `x:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = minimal_polynomial (k,l) (g:B->C) x` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`poly_deg k (p:(1->num)->B)`; `a:num->A`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
    check (fun th -> rand(concl th) = `ring_0 l:C`)) THEN
  ASM_SIMP_TAC[POLY_EXTEND_MONIC_UNIVARIATE; o_THM]);;

let INTEGRALLY_CLOSED_ALGEBRA_TRACE_NORM = prove
 (`!r:A ring k:B ring l:C ring h g x.
        integrally_closed r /\ field_of_fractions (r,k) h /\
        finite_extension(k,l) g /\ integral_element (r,l) (g o h) x
        ==> algebra_trace (k,l) g x IN IMAGE h (ring_carrier r) /\
            algebra_norm (k,l) g x IN IMAGE h (ring_carrier r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
    INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                 `x:C`] ALGEBRA_TRACE_NORM_INTEGRAL) THEN
  ASM_SIMP_TAC[]);;

let INTEGRALLY_CLOSED_UNIT_NORM = prove
 (`!r:A ring k:B ring l:C ring h g x.
        integrally_closed r /\ field_of_fractions (r,k) h /\
        finite_extension(k,l) g /\ integral_element (r,l) (g o h) x
        ==> ((?y. integral_element (r,l) (g o h) y /\
                  ring_mul l x y = ring_1 l) <=>
             ?u. ring_unit r u /\ algebra_norm (k,l) g x = h u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension(k,l) (g:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k,l) (g:B->C)`)) THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) ((g:B->C) o (h:A->B))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER o
      check (fun th ->
        concl th = `integral_element (r,l) ((g:B->C) o (h:A->B)) y`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                   `x:C`] INTEGRALLY_CLOSED_ALGEBRA_TRACE_NORM) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                   `y:C`] INTEGRALLY_CLOSED_ALGEBRA_TRACE_NORM) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[ring_unit] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> concl th = `ring_monomorphism(r,k) (h:A->B)`)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    TRANS_TAC EQ_TRANS `algebra_norm (k,l) (g:B->C) (ring_mul l x y)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRA_NORM_MUL] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> concl th = `ring_homomorphism(r,k) (h:A->B)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ALGEBRA_NORM_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                 `x:C`] INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`;
                 `x:C`] INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[IN_IMAGE; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (ASSUME_TAC o GSYM)) THEN
  MP_TAC(ISPECL [`g:B->C`; `k:B ring`; `l:C ring`; `x:C`]
    MINIMAL_POLYNOMIAL) THEN
  MP_TAC(ISPECL [`g:B->C`; `k:B ring`; `l:C ring`; `x:C`]
    ALGEBRA_NORM_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = minimal_polynomial (k,l) (g:B->C) x` THEN
  ABBREV_TAC
   `m = extension_degree
         (subfield_generated l (x INSERT IMAGE (g:B->C) (ring_carrier k)),l)
         I` THEN
  ABBREV_TAC `d = poly_deg k (p:(1->num)->B)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC IRREDUCIBLE_IMP_POLY_DEG_NZ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(ISPECL [`g:B->C`; `k:B ring`; `l:C ring`;
                   `x INSERT IMAGE (g:B->C) (ring_carrier k)`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (a:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (ring_neg r (ring_1 r)) d IN ring_carrier r /\
    ring_unit r (ring_pow r (ring_neg r (ring_1 r)) d) /\
    (h:A->B)(ring_pow r (ring_neg r (ring_1 r)) d) =
    ring_pow k (ring_neg k (ring_1 k)) d`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_UNIT_POW; RING_UNIT_NEG;
             RING_UNIT_1] THEN
    FIRST_ASSUM((fun th -> SIMP_TAC(RING_NEG :: RING_1 :: map (C MATCH_MP th)
     [RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_1])) o
     check (fun th -> concl th = `ring_homomorphism(r,k) (h:A->B)`));
    ALL_TAC] THEN
  ABBREV_TAC `e = ring_pow (r:A ring) (ring_neg r (ring_1 r)) d` THEN
  SUBGOAL_THEN `ring_unit r ((a:num->A) 0)` MP_TAC THENL
   [SUBGOAL_THEN `u = ring_pow r (ring_mul r e ((a:num->A) 0)) m`
    SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism] o
        check (fun th -> concl th = `ring_monomorphism(r,k) (h:A->B)`)) THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; RING_UNIT_IN_CARRIER] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC(RING_MUL :: map (C MATCH_MP th)
       [RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_MUL])) o
       check (fun th -> concl th = `ring_homomorphism(r,k) (h:A->B)`));
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_unit r (ring_pow r (ring_mul r e ((a:num->A) 0)) m)` THEN
    ASM_SIMP_TAC[RING_UNIT_POW_EQ; RING_UNIT_MUL_EQ; RING_MUL];
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `ring_add l (ring_pow l x d)
      (ring_sum l {i | i < d}
        (\i. ring_mul l ((g:B->C) (coeff i p)) (ring_pow l x i))) =
    ring_0 l`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhand(concl th) = `poly_extend (k,l) (g:B->C) (\v:1. x) p`)) THEN
    EXPAND_TAC "d" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC POLY_EXTEND_MONIC_UNIVARIATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:C ring`; `x:C`; `\i. (g:B->C) (coeff i (p:(1->num)->B))`;
                 `d:num`] RING_MONIC_RELATION_FACTOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `s = ring_add l (ring_pow l x (d - 1))
          (ring_sum l {i | i < d - 1}
            (\i. ring_mul l ((g:B->C) (coeff (i + 1) p))
                            (ring_pow l x i)))` THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_mul l (ring_neg l ((g:B->C) ((h:A->B) a0))) s` THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r ==> (g:B->C) ((h:A->B) c) IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `t = {y | integral_element (r,l) ((g:B->C) o (h:A->B)) y}` THEN
    SUBGOAL_THEN `(t:C->bool) subring_of l` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier r ==> (g:B->C) ((h:A->B) c) IN t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`; `c:A`]
        INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:C) IN t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:C) IN t` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
      ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      FIRST_ASSUM((fun th ->
          REWRITE_TAC[GSYM(CONJUNCT1(SPEC `i + 1:num` th))]) o
        check (fun th -> is_forall(concl th) &&
               is_conj(snd(dest_forall(concl th))))) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_neg l ((g:B->C) ((h:A->B) a0))) s IN t`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_NEG THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((g:B->C) ((h:A->B) a0)) (g (h ((a:num->A) 0))) = ring_1 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a0:A`; `(a:num->A) 0`]) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_mul r a0 ((a:num->A) 0) = ring_1 r` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:C) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    SIMP_TAC[RING_ADD; RING_POW; RING_SUM; ASSUME `(x:C) IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:B->C) (coeff 0 p) = g ((h:A->B) ((a:num->A) 0))`
  SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_add l ((g:B->C) ((h:A->B) ((a:num->A) 0))) (ring_mul l x s) =
    ring_0 l` THEN
  UNDISCH_TAC
   `ring_mul l ((g:B->C) ((h:A->B) a0)) (g (h ((a:num->A) 0))) = ring_1 l` THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (l:C ring) b c = ring_1 l
    ==> ring_add l c (ring_mul l x s) = ring_0 l
        ==> ring_mul l x (ring_mul l (ring_neg l b) s) = ring_1 l`) THEN
  ASM_SIMP_TAC[]);;

let INTEGRAL_CLOSURE_UNIT_NORM = prove
 (`!r:A ring k:B ring l:C ring h g x.
        integrally_closed r /\ field_of_fractions (r,k) h /\
        finite_extension(k,l) g
        ==> (ring_unit
              (subring_generated l {y | integral_element (r,l) (g o h) y})
              x <=>
             integral_element (r,l) (g o h) x /\
             ?u. ring_unit r u /\ algebra_norm (k,l) g x = h u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | integral_element (r,l) ((g:B->C) o (h:A->B)) y} subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_MESON_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               IN_ELIM_THM] THEN
  ASM_CASES_TAC `integral_element (r,l) ((g:B->C) o (h:A->B)) x` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRALLY_CLOSED_UNIT_NORM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Monic factors and the reduction criterion for integrally closed domains.  *)
(* Let r be integrally closed with a field of fractions K along j, for       *)
(* instance K = fraction_ring r (FIELD_OF_FRACTIONS_FRACTION_RING). If a     *)
(* monic a IN K[x] divides j o f for a monic f over r, the coefficients of a *)
(* are integral over r (INTEGRAL_ELEMENT_MONIC_DIVISOR), hence in j(r), and  *)
(* a = j o b for a monic b over r (POLY_RING_MONOMORPHIC_PREIMAGE): the      *)
(* lemma of Gauss for monic polynomials, INTEGRALLY_CLOSED_MONIC_FACTOR. If  *)
(* moreover h o f is irreducible over a field k for some h : r -> k, then    *)
(* j o f is irreducible (INTEGRALLY_CLOSED_IRREDUCIBLE_REDUCTION): the       *)
(* monic associate of a divisor of j o f is j o d0 for a monic d0 over r,    *)
(* and d0 divides f (MONIC_DIVIDES_MONOMORPHIC_IMAGE), so h o d0 divides the *)
(* irreducible h o f. Either d0 has degree 0 and the divisor is a unit, or   *)
(* d0 = f and j o f divides the divisor.                                     *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MONIC_FACTOR = prove
 (`!(r:A ring) (k:B ring) j f a.
        integrally_closed r /\ field_of_fractions (r,k) j /\
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\ monic k a /\
        ring_divides (poly_ring k (:1)) a (j o f)
        ==> ?b. b IN ring_carrier(poly_ring r (:1)) /\ monic r b /\ j o b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP RING_DIVIDES_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`j:A->B`; `r:A ring`; `k:B ring`; `(:1)`; `a:(1->num)->B`]
    POLY_RING_MONOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[POWSER_1_APPLY_COEFF] THEN
    ASM_MESON_TAC[INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS;
                  INTEGRAL_ELEMENT_MONIC_DIVISOR];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(1->num)->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `monic k ((j:A->B) o (b:(1->num)->A))` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
    ASM_SIMP_TAC[monic; COEFF_COMPOSE; POLY_DEG_MONOMORPHIC_IMAGE] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_INJECTIVE_EQ; RING_HOMOMORPHISM_1;
                  COEFF_IN_CARRIER_ALT; RING_1]]);;

let INTEGRALLY_CLOSED_IRREDUCIBLE_REDUCTION = prove
 (`!(r:A ring) (l:C ring) j (k:B ring) h f.
        integrally_closed r /\ field_of_fractions (r,l) j /\
        field k /\ ring_homomorphism(r,k) h /\
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        ring_irreducible (poly_ring k (:1)) (h o f)
        ==> ring_irreducible (poly_ring l (:1)) (j o f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `integral_domain(l:C ring) /\ integral_domain(k:B ring) /\
    ~trivial_ring l /\ ~trivial_ring k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1)) /\ monic r p
        ==> (j:A->C) o p IN ring_carrier(poly_ring l (:1)) /\
            monic l (j o p) /\ poly_deg l (j o p) = poly_deg r p /\
            (h:A->B) o p IN ring_carrier(poly_ring k (:1)) /\
            monic k (h o p) /\ poly_deg k (h o p) = poly_deg r p`
  (LABEL_TAC "im") THENL
   [ASM_MESON_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
                  MONIC_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  USE_THEN "im" (MP_TAC o SPEC `f:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ring_irreducible (poly_ring k (:1)) ((h:A->B) o f)` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_IRREDUCIBLE; INTEGRAL_DOMAIN_POLY_RING;
               MONIC_UNIT_EQ_DEG_0;
               CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "irr"))) THEN
  SUBGOAL_THEN `~((j:A->C) o (f:(1->num)->A) = poly_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONIC_POLY_0]; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `d:(1->num)->C` THEN
  ASM_CASES_TAC `d:(1->num)->C = poly_0 l` THEN
  ASM_REWRITE_TAC[REWRITE_RULE[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)]
   (ISPEC `poly_ring (l:C ring) (:1)` RING_DIVIDES_ZERO)] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `d:(1->num)->C`] FIELD_MONIC_ASSOCIATE) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; ring_associates] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `d':(1->num)->C` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `j:A->C`; `f:(1->num)->A`;
                 `d':(1->num)->C`] INTEGRALLY_CLOSED_MONIC_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RING_DIVIDES_TRANS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
  USE_THEN "im" (MP_TAC o SPEC `d0:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_divides (poly_ring r (:1)) (d0:(1->num)->A) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `j:A->C`; `d0:(1->num)->A`;
                   `f:(1->num)->A`] MONIC_DIVIDES_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_DIVIDES_TRANS];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPEC `(h:A->B) o (d0:(1->num)->A)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (r:A ring) (:1)`; `poly_ring (k:B ring) (:1)`;
      `\p:(1->num)->A. (h:A->B) o p`; `d0:(1->num)->A`; `f:(1->num)->A`]
     RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS];
    ASM_SIMP_TAC[MONIC_UNIT_EQ_DEG_0]] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC RING_UNIT_DIVISOR THEN
    EXISTS_TAC `(j:A->C) o (d0:(1->num)->A)` THEN
    ASM_SIMP_TAC[MONIC_UNIT_EQ_DEG_0] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN
    SUBGOAL_THEN `d0:(1->num)->A = f` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC MONIC_DIVIDES_EQ THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) o (f:(1->num)->A)`;
                     `(h:A->B) o (d0:(1->num)->A)`]
        POLY_DEG_DIVIDES_LE_MONIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[MONIC_POLY_0];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial over an integrally closed domain: for r integrally *)
(* closed, s a domain containing r and x in s integral over r, the minimal   *)
(* polynomial of x over the fraction field of r has its coefficients in r,   *)
(* so it is a monic polynomial over r that divides in r[t] every polynomial  *)
(* over r vanishing at x. First for a field of fractions j:r->k and a field  *)
(* extension g:k->l (INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_EXISTS): the       *)
(* minimal polynomial of x over k divides the image j o q of a monic         *)
(* relation q of x, so it is j o f for a monic f over r                      *)
(* (INTEGRALLY_CLOSED_MONIC_FACTOR); it divides j o p exactly for the p over *)
(* r vanishing at x, and then f divides p (MONIC_DIVIDES_MONOMORPHIC_IMAGE). *)
(* For a domain s the fraction field of r maps into that of s                *)
(* (FRACTION_FIELD_MAP), which gives                                         *)
(* INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES.                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_EXISTS = prove
 (`!r k l (j:A->B) (g:B->C) x.
        integrally_closed r /\ field_of_fractions (r,k) j /\
        field_extension(k,l) g /\ integral_element (r,l) (g o j) x
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                j o f = minimal_polynomial (k,l) g x /\
                !p. p IN ring_carrier(poly_ring r (:1))
                    ==> (ring_divides (poly_ring r (:1)) f p <=>
                         poly_extend (r,l) (g o j) (\v. x) p = ring_0 l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_over (k,l) (g:B->C) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `k:B ring`; `l:C ring`;
                   `(g:B->C) o (j:A->B)`; `g:B->C`; `j:A->B`; `\y:C. y`;
                   `x:C`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> (ring_divides (poly_ring k (:1))
               (minimal_polynomial (k,l) g x) ((j:A->B) o p) <=>
             poly_extend (r,l) ((g:B->C) o j) (\v. x) p = ring_0 l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `j:A->B`; `g:B->C`;
                   `\v:1. x:C`; `p:(1->num)->A`]
      POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_DIVIDES THEN
    ASM_MESON_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->C`; `k:B ring`; `l:C ring`; `x:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [integral_element]) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `j:A->B`; `q:(1->num)->A`;
                 `minimal_polynomial (k,l) (g:B->C) x`]
    INTEGRALLY_CLOSED_MONIC_FACTOR) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:(1->num)->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `j:A->B`; `f:(1->num)->A`;
                 `p:(1->num)->A`] MONIC_DIVIDES_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[]);;

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES = prove
 (`!r s (h:A->B) x.
        integrally_closed r /\ integral_domain s /\
        ring_monomorphism(r,s) h /\ integral_element (r,s) h x
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                poly_extend (r,s) h (\v. x) f = ring_0 s /\
                !g. g IN ring_carrier(poly_ring r (:1)) /\
                    poly_extend (r,s) h (\v. x) g = ring_0 s
                    ==> ring_divides (poly_ring r (:1)) f g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `i = ring_fractionate s {b:B | ring_regular s b}` THEN
  SUBGOAL_THEN
   `field_of_fractions (r,fraction_ring r) (j:A->A#A->bool) /\
    field(fraction_ring s) /\
    ring_monomorphism(s,fraction_ring s) (i:B->B#B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["j"; "i"] THEN
    ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; FRACTION_FIELD;
                    RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?G. field_extension(fraction_ring r,fraction_ring s) G /\
        !a. a IN ring_carrier r
            ==> G((j:A->A#A->bool) a) = (i:B->B#B->bool) ((h:A->B) a)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `fraction_ring r:(A#A->bool)ring`; `j:A->A#A->bool`;
      `fraction_ring s:(B#B->bool)ring`; `(i:B->B#B->bool) o (h:A->B)`]
     FRACTION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[o_THM; field_extension] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_COMPOSE; FRACTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> (poly_extend (r,fraction_ring s) (G o (j:A->A#A->bool))
                         (\v:1. (i:B->B#B->bool) x) p =
             ring_0(fraction_ring s) <=>
             poly_extend (r,s) (h:A->B) (\v. x) p = ring_0 s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `fraction_ring s:(B#B->bool)ring`;
                   `i:B->B#B->bool`;
                   `poly_extend (r,s) (h:A->B) (\v:1. x) (p:(1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `fraction_ring s:(B#B->bool)ring`;
                   `h:A->B`; `(:1)`; `\v:1. (x:B)`; `i:B->B#B->bool`;
                   `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
    EXISTS_TAC `(:1)` THEN ASM_SIMP_TAC[o_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
    `fraction_ring s:(B#B->bool)ring`; `j:A->A#A->bool`;
    `G:(A#A->bool)->(B#B->bool)`; `(i:B->B#B->bool) x`]
   INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`; `\a:A. a`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; o_THM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MONO_EXISTS THEN
    ASM_MESON_TAC[RING_DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality depends on the structure map only through its values on the   *)
(* ring, and integral closedness is invariant under ring isomorphisms.       *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EQ_MAP = prove
 (`!(r:A ring) (s:B ring) f g x.
        (!a. a IN ring_carrier r ==> f a = g a)
        ==> (integral_element (r,s) f x <=> integral_element (r,s) g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> poly_extend (r,s) (f:A->B) (\v:1. x) p =
            poly_extend (r,s) g (\v:1. x) p`
  (fun th -> MESON_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `(:1)`] POLY_EXTEND_EQ) THEN
  ASM_REWRITE_TAC[IN_UNIV]);;

let INTEGRALLY_CLOSED_ISOMORPHIC_RING = prove
 (`!(r:A ring) (s:C ring).
        integrally_closed r /\ r isomorphic_ring s ==> integrally_closed s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_RING_INTEGRAL_DOMAINNESS]; ALL_TAC] THEN
  UNDISCH_TAC `(r:A ring) isomorphic_ring (s:C ring)` THEN
  REWRITE_TAC[isomorphic_ring; ring_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A->C`; `g:C->A`] THEN
  REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (g:C->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(s:C ring,r:A ring) g` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `b:C`; `c:num->C`; `n:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(g:C->A) a`; `(g:C->A) b`; `(g:C->A) o (c:num->C)`; `n:num`]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `f:A->C`; `(g:C->A) b`;
                   `(g:C->A) a`] RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[]] THEN
  ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  (let gh = ASSUME `ring_homomorphism(s:C ring,r:A ring) g` in
  SUBGOAL_THEN
     `ring_sum r {i | i < n}
       (\i. ring_mul r ((g:C->A) (c i))
              (ring_mul r (ring_pow r (g a) i) (ring_pow r (g b) (n - i)))) =
      g(ring_sum s {i | i < n}
       (\i. ring_mul s (c i)
              (ring_mul s (ring_pow s a i) (ring_pow s b (n - i)))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\i. ring_mul s ((c:num->C) i)
               (ring_mul s (ring_pow s a i) (ring_pow s (b:C) (n - i)))`;
        `{i:num | i < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM gh)) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
      DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL gh;
                   MATCH_MP RING_HOMOMORPHISM_POW gh;
                   RING_MUL; RING_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `g:C->A` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD gh;
                 MATCH_MP RING_HOMOMORPHISM_POW gh;
                 MATCH_MP RING_HOMOMORPHISM_0 gh;
                 RING_POW; RING_SUM]));;

(* ------------------------------------------------------------------------- *)
(* An n-th root of the image of an element is integral                       *)
(* (INTEGRAL_ELEMENT_ROOT_OF_IMAGE); integrality over the integral closure   *)
(* of r in k is integrality over r (INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE). *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_ROOT_OF_IMAGE = prove
 (`!(r:A ring) (l:B ring) h n a x.
        ring_homomorphism(r,l) h /\ ~(n = 0) /\ a IN ring_carrier r /\
        x IN ring_carrier l /\ ring_pow l x n = h a
        ==> integral_element (r,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r ==> (h:A->B) b IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\i:num. if i = 0 then ring_neg r (a:A) else ring_0 r`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l {i:num | i < n}
      (\i. ring_mul l ((h:A->B)(if i = 0 then ring_neg r a else ring_0 r))
                      (ring_pow l x i)) =
    ring_sum l {i:num | i < n}
      (\i. if i = 0 then h(ring_neg r a) else ring_0 l)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ring_pow] THENL
     [MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[RING_NEG];
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[LE_1; RING_NEG] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  MATCH_MP_TAC RING_ADD_RNEG THEN ASM_SIMP_TAC[]);;

let INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE = prove
 (`!(r:A ring) (k:B ring) (l:C ring) h j x.
        ring_homomorphism(r,k) h /\ ring_homomorphism(k,l) j
        ==> (integral_element
              (subring_generated k {y | integral_element (r,k) h y},l) j x <=>
             integral_element (r,l) (j o h) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | integral_element (r,k) (h:A->B) y} subring_of k /\
    IMAGE h (ring_carrier r) SUBSET {y | integral_element (r,k) h y}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM; INTEGRAL_ELEMENT_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `os = {y | integral_element (r,k) (h:A->B) y}` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated k os) (h:A->B) /\
    ring_homomorphism(subring_generated k os,l) (j:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING;
                 RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN
    EXISTS_TAC `subring_generated k (os:B->bool)` THEN
    ASM_REWRITE_TAC[integral_extension] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "os" THEN SIMP_TAC[IN_ELIM_THM];
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element integral over an integral domain is algebraic over its field   *)
(* of fractions (INTEGRAL_FRACTION_RING_ALGEBRAIC).                          *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FRACTION_RING_ALGEBRAIC = prove
 (`!(r:A ring) (l:B ring) h x.
        integral_domain r /\ field_extension(fraction_ring r,l) h /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> algebraic_over (fraction_ring r,l) h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `ring_fractionate r {a:A | ring_regular r a} o (q:(1->num)->A)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `q:(1->num)->A`] POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; RING_POLYNOMIAL] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `monic r (q:(1->num)->A)` THEN
    ASM_SIMP_TAC[MONIC_POLY_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0 l:B`) th)]) THEN
    MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `h:(A#A->bool)->B`; `\v:1. (x:B)`;
                   `ring_fractionate r {a:A | ring_regular r a} o
                    (q:(1->num)->A)`] POLY_EXTEND_EVALUATE) THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
                   `(h:(A#A->bool)->B) o
                    ring_fractionate r {a:A | ring_regular r a}`;
                   `\v:1. (x:B)`; `q:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* For r integrally closed, the minimal polynomial over fraction_ring r of   *)
(* an element of a field extension that is integral over r has its           *)
(* coefficients in the image of r (INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL for  *)
(* the field of fractions fraction_ring r). Clearing denominators: if x is   *)
(* algebraic over a field of fractions of r, then d x is integral over r for *)
(* some regular d in r (FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE). This is       *)
(* INTEGRAL_ELEMENT_DENOMINATOR for a field extension: there integral over   *)
(* the field means algebraic (INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC), and the     *)
(* nonzero elements of the domain r are its regular elements                 *)
(* (INTEGRAL_DOMAIN_REGULAR).                                                *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF = prove
 (`!r (l:B ring) h x i.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> coeff i (minimal_polynomial (fraction_ring r,l) h x) IN
            IMAGE (ring_fractionate r {a | ring_regular r a})
                  (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[integrally_closed]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `l:B ring`;
                 `ring_fractionate r {a:A | ring_regular r a}`;
                 `h:(A#A->bool)->B`; `x:B`]
    INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INTEGRAL_FRACTION_RING_ALGEBRAIC THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_ACCEPT_TAC]);;

let FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE = prove
 (`!r k (l:C ring) (j:A->B) (h:B->C) x.
        field_of_fractions (r,k) j /\ field_extension(k,l) h /\
        algebraic_over (k,l) h x
        ==> ?d. ring_regular r d /\
                integral_element (r,l) (h o j) (ring_mul l (h(j d)) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `j:A->B`; `h:B->C`;
                 `x:C`] INTEGRAL_ELEMENT_DENOMINATOR) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; INTEGRAL_DOMAIN_REGULAR;
               FIELD_EXTENSION_IMP_HOMOMORPHISM; GSYM CONJ_ASSOC]);;
