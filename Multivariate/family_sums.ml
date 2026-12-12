(* ========================================================================= *)
(* Sums and products of families over arbitrary index sets (unordered sums   *)
(* and products), and sums over pairs of integers (lattice sums).            *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Sums of families of vectors over arbitrary index sets (unordered sums).   *)
(*                                                                           *)
(* For a family f:A->real^N and an index set s:A->bool,                      *)
(*                                                                           *)
(*   (f family_sums l) s    the finite partial sums vsum u f tend to l along *)
(*                          the finite subsets u of s: for each e > 0 there  *)
(*                          is a finite t SUBSET s with dist(vsum u f,l) < e *)
(*                          for all finite u with t SUBSET u and u SUBSET s  *)
(*   family_sum s f         the limit l, if there is one                     *)
(*   family_summable s f    there is such a limit                            *)
(*                                                                           *)
(* These are the analogues of "sums", "infsum" and "summable" for series,    *)
(* which use the partial sums over s INTER (0..n) of a family indexed by     *)
(* natural numbers. No order of the index set is involved, so the sum is     *)
(* invariant under bijections of the index set and can be regrouped freely;  *)
(* on the other hand summability is absolute summability:                    *)
(*                                                                           *)
(*   FAMILY_SUMMABLE_CAUCHY: f is summable over s iff for each e > 0 there   *)
(*     is a finite t SUBSET s such that norm(vsum u f) < e for all finite    *)
(*     u SUBSET s disjoint from t                                            *)
(*   FAMILY_SUMMABLE_BOUNDED: f is summable over s iff the finite sums of    *)
(*     norms, sum t (\x. norm(f x)) for finite t SUBSET s, are bounded       *)
(*   FAMILY_SUMMABLE_NORM, FAMILY_SUMMABLE_COMPARISON (comparison with a     *)
(*     real majorant), FAMILY_SUMMABLE_SUBSET (subsets of the index set)     *)
(*   FAMILY_SUM_NORM, FAMILY_SUM_NORM_LE, FAMILY_SUMS_BOUND (bounds)         *)
(*   FAMILY_SUMMABLE_POS, FAMILY_SUM_POS_SUP: a nonnegative real family is   *)
(*     summable iff its finite partial sums are bounded, and then its sum    *)
(*     is their supremum                                                     *)
(*   FAMILY_SUMMABLE_COUNTABLE_SUPPORT: only countably many terms of a       *)
(*     summable family are nonzero                                           *)
(*   FAMILY_SUM_COMPARISON_UNIFORM: for families f z with a parameter z the  *)
(*     partial sums converge uniformly for all z at which f z is dominated   *)
(*     by a fixed summable real family (M-test)                              *)
(*   FAMILY_SUM_DOMINATED_CONVERGENCE: a limit along any net can be taken    *)
(*     termwise if the families are dominated by a summable real family      *)
(*                                                                           *)
(* Real-valued families are families in real^1 (via lift and drop), as in    *)
(* the theory of series; FAMILY_SUMS_CX translates to complex families.      *)
(*                                                                           *)
(* Further contents:                                                         *)
(*   - uniqueness, finite index sets, congruence, terms vanishing outside a  *)
(*     subset (FAMILY_SUMS_SUPERSET), limits in closed sets                  *)
(*     (FAMILY_SUMS_IN_CLOSED_SET)                                           *)
(*   - linearity: FAMILY_SUMS_ADD, _SUB, _NEG, _CMUL, _LINEAR, _VSUM, and    *)
(*     for complex families _COMPLEX_LMUL, _COMPLEX_RMUL, _COMPLEX_DIV,      *)
(*     _CNJ, _RE, _IM, each also for family_summable and family_sum          *)
(*   - reindexing along an injective map (FAMILY_SUMS_REINDEX) and along a   *)
(*     bijection of the index set (FAMILY_SUMS_BIJECTION); unions,           *)
(*     differences, insertion and deletion of a point                        *)
(*   - grouping by the fibres of a map p:A->B (FAMILY_SUMS_PARTITION,        *)
(*     FAMILY_SUM_PARTITION, FAMILY_SUMMABLE_PARTITION, _PARTITION_EQ)       *)
(*   - products of index sets: iterated sums over s CROSS t in both orders   *)
(*     (FAMILY_SUMS_FST, FAMILY_SUMS_SND, FAMILY_SUM_SWAP), criteria for     *)
(*     summability (FAMILY_SUMMABLE_PRODUCT, _PRODUCT_EQ), and the product   *)
(*     of two summable families (FAMILY_SUMS_BILINEAR, _COMPLEX_MUL, _MUL)   *)
(*   - families indexed by natural numbers are absolutely convergent series  *)
(*     (FAMILY_SUMS_SERIES, FAMILY_SUMMABLE_SERIES, FAMILY_SUM_INFSUM), and  *)
(*     families indexed by the integers are two-sided absolutely convergent  *)
(*     series (FAMILY_SUMMABLE_INT, FAMILY_SUM_INT, FAMILY_SUMS_INT_SERIES)  *)
(*   - sums over sets of integers in symmetric order, the limit of the sums  *)
(*     over the i in s with abs i <= n ("Eisenstein summation"):             *)
(*     (f symmetric_sums l) s, symmetric_sum s f, symmetric_summable s f.    *)
(*     Summable families have the same symmetric sum                         *)
(*     (FAMILY_SUMS_IMP_SYMMETRIC_SUMS, FAMILY_SUMS_SYMMETRIC_SUMS_EQ), but  *)
(*     conditionally convergent two-sided series also have one               *)
(*     (SYMMETRIC_SUMS_SERIES, SERIES_IMP_SYMMETRIC_SUMS,                    *)
(*     SYMMETRIC_SUMS_TELESCOPE, SYMMETRIC_SUMS_ODD); the inner sums of a    *)
(*     summable family over pairs of integers can be taken in symmetric      *)
(*     order (FAMILY_SUMS_FST_SYMMETRIC_SUMS,                                *)
(*     FAMILY_SUMS_SND_SYMMETRIC_SUMS)                                       *)
(*                                                                           *)
(* Method: under the Cauchy criterion the sums over a sequence of finite     *)
(* sets chosen for e = 1 / (n + 1) form a Cauchy sequence, and its limit in  *)
(* real^N is the sum of the family. For a summable family the sums over all  *)
(* finite subsets are bounded in norm, hence so are the finite sums of norms *)
(* (VSUM_NORM_ALLSUBSETS_BOUND, a componentwise argument); conversely, if    *)
(* the finite sums of norms are bounded, a finite set whose sum of norms is  *)
(* within e of their supremum witnesses the Cauchy criterion.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("family_sums",(12,"right"));;

let family_sums = new_definition
 `((f:A->real^N) family_sums l) s <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                        ==> dist(vsum u f,l) < e`;;

let family_sum = new_definition
 `family_sum s (f:A->real^N) = @l. (f family_sums l) s`;;

let family_summable = new_definition
 `family_summable s (f:A->real^N) <=> ?l. (f family_sums l) s`;;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the limit, and the relation between the three notions.      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_UNIQUE = prove
 (`!s f:A->real^N l l'.
        (f family_sums l) s /\ (f family_sums l') s ==> l = l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM DIST_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[DIST_POS_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dist(l:real^N,l') / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dist(l:real^N,l') / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1 UNION t2:A->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1 UNION t2:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
  CONV_TAC NORM_ARITH);;

let FAMILY_SUM_UNIQUE = prove
 (`!s f:A->real^N l. (f family_sums l) s ==> family_sum s f = l`,
  REWRITE_TAC[family_sum] THEN MESON_TAC[FAMILY_SUMS_UNIQUE]);;

let FAMILY_SUMS_SUMMABLE = prove
 (`!s f:A->real^N l. (f family_sums l) s ==> family_summable s f`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[]);;

let FAMILY_SUMS_FAMILY_SUM = prove
 (`!s f:A->real^N.
        (f family_sums (family_sum s f)) s <=> family_summable s f`,
  REWRITE_TAC[family_sum; family_summable] THEN
  CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite index sets, congruence, the zero family.                           *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_FINITE = prove
 (`!s f:A->real^N. FINITE s ==> (f family_sums (vsum s f)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sums] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `u:A->bool = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[DIST_REFL]]);;

let FAMILY_SUMS_FINITE_EQ = prove
 (`!s f:A->real^N l. FINITE s ==> ((f family_sums l) s <=> vsum s f = l)`,
  MESON_TAC[FAMILY_SUMS_FINITE; FAMILY_SUMS_UNIQUE]);;

let FAMILY_SUM_FINITE = prove
 (`!s f:A->real^N. FINITE s ==> family_sum s f = vsum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FINITE]);;

let FAMILY_SUMMABLE_FINITE = prove
 (`!s f:A->real^N. FINITE s ==> family_summable s f`,
  MESON_TAC[FAMILY_SUMS_FINITE; FAMILY_SUMS_SUMMABLE]);;

let FAMILY_SUMS_TRIVIAL = prove
 (`!f:A->real^N. (f family_sums vec 0) {}`,
  SIMP_TAC[FAMILY_SUMS_FINITE_EQ; FINITE_EMPTY; VSUM_CLAUSES]);;

let FAMILY_SUM_TRIVIAL = prove
 (`!f:A->real^N. family_sum {} f = vec 0`,
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_EMPTY; VSUM_CLAUSES]);;

let FAMILY_SUMMABLE_TRIVIAL = prove
 (`!f:A->real^N. family_summable {} f`,
  SIMP_TAC[FAMILY_SUMMABLE_FINITE; FINITE_EMPTY]);;

let FAMILY_SUMS_SING = prove
 (`!f:A->real^N a. (f family_sums f a) {a}`,
  SIMP_TAC[FAMILY_SUMS_FINITE_EQ; FINITE_SING; VSUM_SING]);;

let FAMILY_SUM_SING = prove
 (`!f:A->real^N a. family_sum {a} f = f a`,
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING]);;

let FAMILY_SUMMABLE_SING = prove
 (`!f:A->real^N a. family_summable {a} f`,
  SIMP_TAC[FAMILY_SUMMABLE_FINITE; FINITE_SING]);;

let FAMILY_SUMS_EQ = prove
 (`!s f g:A->real^N l.
        (!x. x IN s ==> f x = g x) /\ (f family_sums l) s
        ==> (g family_sums l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `vsum u (g:A->real^N) = vsum u f` SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM SET_TAC[]; ASM_SIMP_TAC[]]);;

let FAMILY_SUMS_IFF = prove
 (`!s f g:A->real^N l.
        (!x. x IN s ==> f x = g x)
        ==> ((f family_sums l) s <=> (g family_sums l) s)`,
  MESON_TAC[FAMILY_SUMS_EQ]);;

let FAMILY_SUM_EQ = prove
 (`!s f g:A->real^N.
        (!x. x IN s ==> f x = g x) ==> family_sum s f = family_sum s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_IFF THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_IFF = prove
 (`!s f g:A->real^N.
        (!x. x IN s ==> f x = g x)
        ==> (family_summable s f <=> family_summable s g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_summable] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_IFF THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_EQ = prove
 (`!s f g:A->real^N.
        (!x. x IN s ==> f x = g x) /\ family_summable s f
        ==> family_summable s g`,
  MESON_TAC[FAMILY_SUMMABLE_IFF]);;

let FAMILY_SUMS_0 = prove
 (`!s:A->bool. ((\x. vec 0) family_sums (vec 0:real^N)) s`,
  REWRITE_TAC[family_sums; VSUM_0; DIST_REFL] THEN
  MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET]);;

let FAMILY_SUM_0 = prove
 (`!s:A->bool. family_sum s (\x. vec 0) = (vec 0:real^N)`,
  GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  REWRITE_TAC[FAMILY_SUMS_0]);;

let FAMILY_SUMMABLE_0 = prove
 (`!s:A->bool. family_summable s (\x. vec 0:real^N)`,
  MESON_TAC[FAMILY_SUMS_0; FAMILY_SUMS_SUMMABLE]);;

let FAMILY_SUMS_EQ_0 = prove
 (`!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> (f family_sums vec 0) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `(\x. vec 0):A->real^N` THEN
  ASM_SIMP_TAC[FAMILY_SUMS_0]);;

let FAMILY_SUM_EQ_0 = prove
 (`!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> family_sum s f = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_SUMS_EQ_0]);;

let FAMILY_SUMMABLE_EQ_0 = prove
 (`!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> family_summable s f`,
  MESON_TAC[FAMILY_SUMS_EQ_0; FAMILY_SUMS_SUMMABLE]);;

(* ------------------------------------------------------------------------- *)
(* Terms that vanish outside a subset of the index set.                      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_SUPERSET = prove
 (`!s t f:A->real^N l.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> ((f family_sums l) s <=> (f family_sums l) t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sums] THEN EQ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `t0 INTER t:A->bool` THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
    X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v UNION t0:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; UNION_SUBSET] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    MATCH_MP_TAC VSUM_SUPERSET THEN ASM SET_TAC[];
    EXISTS_TAC `t0:A->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u INTER t:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN ASM SET_TAC[]]);;

let FAMILY_SUM_SUPERSET = prove
 (`!s t f:A->real^N.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_sum s f = family_sum t f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_SUPERSET = prove
 (`!s t f:A->real^N.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> (family_summable s f <=> family_summable t f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_summable] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_SUMS_FINITE_SUPPORT = prove
 (`!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> (f family_sums (vsum t f)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:A->bool`; `f:A->real^N`;
                 `vsum t (f:A->real^N)`] FAMILY_SUMS_SUPERSET) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FINITE]);;

let FAMILY_SUM_FINITE_SUPPORT = prove
 (`!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_sum s f = vsum t f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FINITE_SUPPORT]);;

let FAMILY_SUMMABLE_FINITE_SUPPORT = prove
 (`!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_summable s f`,
  MESON_TAC[FAMILY_SUMS_FINITE_SUPPORT; FAMILY_SUMS_SUMMABLE]);;

let FAMILY_SUMS_RESTRICT = prove
 (`!s f:A->real^N l.
        ((\x. if x IN s then f x else vec 0) family_sums l) (:A) <=>
        (f family_sums l) s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`(:A)`; `s:A->bool`; `\x. if x IN s then (f:A->real^N) x else vec 0`;
    `l:real^N`] FAMILY_SUMS_SUPERSET) THEN
  SIMP_TAC[SUBSET_UNIV; IN_UNIV] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC FAMILY_SUMS_IFF THEN SIMP_TAC[]);;

let FAMILY_SUM_RESTRICT = prove
 (`!s f:A->real^N.
        family_sum (:A) (\x. if x IN s then f x else vec 0) = family_sum s f`,
  REWRITE_TAC[family_sum; FAMILY_SUMS_RESTRICT]);;

let FAMILY_SUMMABLE_RESTRICT = prove
 (`!s f:A->real^N.
        family_summable (:A) (\x. if x IN s then f x else vec 0) <=>
        family_summable s f`,
  REWRITE_TAC[family_summable; FAMILY_SUMS_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* The sum lies in every closed set that contains the finite partial sums    *)
(* from some finite set on.                                                  *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_IN_CLOSED_SET = prove
 (`!s f:A->real^N l t c.
        (f family_sums l) s /\ closed c /\ FINITE t /\ t SUBSET s /\
        (!u. FINITE u /\ t SUBSET u /\ u SUBSET s ==> vsum u f IN c)
        ==> l IN c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP CLOSED_APPROACHABLE th)]) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `vsum (t UNION t1) (f:A->real^N)` THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION]);;

let FAMILY_SUMS_DIST_LE = prove
 (`!s f:A->real^N l t a b.
        (f family_sums l) s /\ FINITE t /\ t SUBSET s /\
        (!u. FINITE u /\ t SUBSET u /\ u SUBSET s ==> dist(vsum u f,a) <= b)
        ==> dist(l,a) <= b`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
  REWRITE_TAC[GSYM IN_CBALL] THEN
  MATCH_MP_TAC FAMILY_SUMS_IN_CLOSED_SET THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->real^N`; `t:A->bool`] THEN
  ASM_REWRITE_TAC[CLOSED_CBALL; IN_CBALL] THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Linearity.                                                                *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_ADD = prove
 (`!s f g:A->real^N l m.
        (f family_sums l) s /\ (g family_sums m) s
        ==> ((\x. f x + g x) family_sums (l + m)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t1 UNION t2:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[VSUM_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NORM_ARITH);;

let FAMILY_SUMS_LINEAR = prove
 (`!s f:A->real^M h:real^M->real^N l.
        (f family_sums l) s /\ linear h
        ==> ((\x. h(f x)) family_sums h l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
    MATCH_MP LINEAR_BOUNDED_POS) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / B:real`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM(REWRITE_RULE[o_DEF] LINEAR_VSUM)] THEN
  REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM LINEAR_SUB] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `B * norm(vsum u (f:A->real^M) - l)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ]);;

let FAMILY_SUMS_CMUL = prove
 (`!s f:A->real^N l c.
        (f family_sums l) s ==> ((\x. c % f x) family_sums (c % l)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->real^N`; `\x:real^N. c % x`; `l:real^N`]
    FAMILY_SUMS_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_SCALING]);;

let FAMILY_SUMS_NEG = prove
 (`!s f:A->real^N l.
        (f family_sums l) s ==> ((\x. --(f x)) family_sums (--l)) s`,
  REWRITE_TAC[family_sums; VSUM_NEG;
              NORM_ARITH `dist(--x:real^N,--y) = dist(x,y)`]);;

let FAMILY_SUMS_SUB = prove
 (`!s f g:A->real^N l m.
        (f family_sums l) s /\ (g family_sums m) s
        ==> ((\x. f x - g x) family_sums (l - m)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[FAMILY_SUMS_NEG]);;

let FAMILY_SUMS_VSUM = prove
 (`!s k f:B->A->real^N l.
        FINITE k /\ (!i. i IN k ==> ((f i) family_sums (l i)) s)
        ==> ((\x. vsum k (\i. f i x)) family_sums (vsum k l)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FAMILY_SUMS_0; IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
  ASM_SIMP_TAC[ETA_AX]);;

let FAMILY_SUMMABLE_ADD = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_summable s (\x. f x + g x)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_ADD]);;

let FAMILY_SUMMABLE_LINEAR = prove
 (`!s f:A->real^M h:real^M->real^N.
        family_summable s f /\ linear h ==> family_summable s (\x. h(f x))`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_LINEAR]);;

let FAMILY_SUMMABLE_CMUL = prove
 (`!s f:A->real^N c.
        family_summable s f ==> family_summable s (\x. c % f x)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_CMUL]);;

let FAMILY_SUMMABLE_NEG = prove
 (`!s f:A->real^N.
        family_summable s f ==> family_summable s (\x. --(f x))`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_NEG]);;

let FAMILY_SUMMABLE_SUB = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_summable s (\x. f x - g x)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_SUB]);;

let FAMILY_SUMMABLE_VSUM = prove
 (`!s k f:B->A->real^N.
        FINITE k /\ (!i. i IN k ==> family_summable s (f i))
        ==> family_summable s (\x. vsum k (\i. f i x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
  EXISTS_TAC `vsum k (\i:B. family_sum s ((f:B->A->real^N) i))` THEN
  MATCH_MP_TAC FAMILY_SUMS_VSUM THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_ADD = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_sum s (\x. f x + g x) = family_sum s f + family_sum s g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_LINEAR = prove
 (`!s f:A->real^M h:real^M->real^N.
        family_summable s f /\ linear h
        ==> family_sum s (\x. h(f x)) = h(family_sum s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_LINEAR THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_CMUL = prove
 (`!s f:A->real^N c.
        family_summable s f
        ==> family_sum s (\x. c % f x) = c % family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_CMUL THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_NEG = prove
 (`!s f:A->real^N.
        family_summable s f
        ==> family_sum s (\x. --(f x)) = --(family_sum s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_NEG THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_SUB = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_sum s (\x. f x - g x) = family_sum s f - family_sum s g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_SUB THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_VSUM = prove
 (`!s k f:B->A->real^N.
        FINITE k /\ (!i. i IN k ==> family_summable s (f i))
        ==> family_sum s (\x. vsum k (\i. f i x)) =
            vsum k (\i. family_sum s (f i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_VSUM THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Complex-valued families: multiplication by a constant, conjugation, real  *)
(* and imaginary parts. The real-valued families Re o f and Im o f are taken *)
(* with values in real^1; FAMILY_SUMS_CX relates such families to families   *)
(* of real complex numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_COMPLEX_LMUL = prove
 (`!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. c * f x) family_sums (c * l)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->complex`; `\z:complex. c * z`; `l:complex`]
    FAMILY_SUMS_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_COMPLEX_MUL]);;

let FAMILY_SUMS_COMPLEX_RMUL = prove
 (`!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. f x * c) family_sums (l * c)) s`,
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[FAMILY_SUMS_COMPLEX_LMUL]);;

let FAMILY_SUMS_COMPLEX_DIV = prove
 (`!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. f x / c) family_sums (l / c)) s`,
  REWRITE_TAC[complex_div; FAMILY_SUMS_COMPLEX_RMUL]);;

let FAMILY_SUMS_CNJ = prove
 (`!s f:A->complex l.
        ((\x. cnj(f x)) family_sums cnj l) s <=> (f family_sums l) s`,
  SUBGOAL_THEN
   `!s f:A->complex l.
        (f family_sums l) s ==> ((\x. cnj(f x)) family_sums cnj l) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_LINEAR THEN
    ASM_REWRITE_TAC[LINEAR_CNJ];
    REPEAT GEN_TAC THEN EQ_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
    REWRITE_TAC[CNJ_CNJ; ETA_AX]]);;

let FAMILY_SUMS_RE = prove
 (`!s f:A->complex l.
        (f family_sums l) s
        ==> ((\x. lift(Re(f x))) family_sums lift(Re l)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->complex`; `\z:complex. lift(Re z)`;
                 `l:complex`] FAMILY_SUMS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]);;

let FAMILY_SUMS_IM = prove
 (`!s f:A->complex l.
        (f family_sums l) s
        ==> ((\x. lift(Im(f x))) family_sums lift(Im l)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->complex`; `\z:complex. lift(Im z)`;
                 `l:complex`] FAMILY_SUMS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; IM_ADD; IM_CMUL; LIFT_ADD; LIFT_CMUL]);;

let FAMILY_SUMS_CX = prove
 (`!s f:A->real l.
        ((\x. Cx(f x)) family_sums Cx l) s <=>
        ((\x. lift(f x)) family_sums lift l) s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_RE) THEN
    REWRITE_TAC[RE_CX];
    MP_TAC(ISPECL [`s:A->bool`; `\x:A. lift(f x)`; `\v:real^1. Cx(drop v)`;
                   `lift l`] FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; COMPLEX_CMUL; CX_MUL]]);;

let FAMILY_SUMS_REAL = prove
 (`!s f:A->complex l.
        (f family_sums l) s /\ (!x. x IN s ==> real(f x)) ==> real l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIFT_EQ; LIFT_NUM] THEN
  MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `\x:A. lift(Im((f:A->complex) x))`] THEN
  ASM_SIMP_TAC[FAMILY_SUMS_IM] THEN MATCH_MP_TAC FAMILY_SUMS_EQ_0 THEN
  ASM_SIMP_TAC[LIFT_NUM]);;

let FAMILY_SUMMABLE_COMPLEX_LMUL = prove
 (`!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. c * f x)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_COMPLEX_LMUL]);;

let FAMILY_SUMMABLE_COMPLEX_RMUL = prove
 (`!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. f x * c)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_COMPLEX_RMUL]);;

let FAMILY_SUMMABLE_COMPLEX_DIV = prove
 (`!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. f x / c)`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_COMPLEX_DIV]);;

let FAMILY_SUMMABLE_CNJ = prove
 (`!s f:A->complex.
        family_summable s (\x. cnj(f x)) <=> family_summable s f`,
  REWRITE_TAC[family_summable] THEN
  MESON_TAC[FAMILY_SUMS_CNJ; CNJ_CNJ]);;

let FAMILY_SUMMABLE_RE = prove
 (`!s f:A->complex.
        family_summable s f ==> family_summable s (\x. lift(Re(f x)))`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_RE]);;

let FAMILY_SUMMABLE_IM = prove
 (`!s f:A->complex.
        family_summable s f ==> family_summable s (\x. lift(Im(f x)))`,
  REWRITE_TAC[family_summable] THEN MESON_TAC[FAMILY_SUMS_IM]);;

let FAMILY_SUM_COMPLEX_LMUL = prove
 (`!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. c * f x) = c * family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_COMPLEX_RMUL = prove
 (`!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. f x * c) = family_sum s f * c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_RMUL THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_COMPLEX_DIV = prove
 (`!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. f x / c) = family_sum s f / c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_DIV THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_CNJ = prove
 (`!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. cnj(f x)) = cnj(family_sum s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_CNJ; FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_RE = prove
 (`!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. lift(Re(f x))) = lift(Re(family_sum s f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_RE THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_IM = prove
 (`!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. lift(Im(f x))) = lift(Im(family_sum s f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_IM THEN ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUM_CX = prove
 (`!s f:A->real.
        family_summable s (\x. lift(f x))
        ==> family_sum s (\x. Cx(f x)) =
            Cx(drop(family_sum s (\x. lift(f x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_CX; LIFT_DROP; FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The Cauchy criterion, and summability as boundedness of the finite sums   *)
(* of norms: in real^N every summable family is absolutely summable.         *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_CAUCHY = prove
 (`!s f:A->real^N.
        family_summable s f <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                        ==> norm(vsum u f) < e`,
  let lemma = prove
   (`!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[family_summable] THEN EQ_TAC THENL
   [REWRITE_TAC[family_sums] THEN
    DISCH_THEN(X_CHOOSE_TAC `l:real^N`) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `t UNION u:A->bool` th) THEN
      MP_TAC(SPEC `t:A->bool` th)) THEN
    ASM_SIMP_TAC[FINITE_UNION; SUBSET_REFL; SUBSET_UNION; UNION_SUBSET;
                 VSUM_UNION] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(GEN `n:num` (SPEC `inv(&n + &1)` th))) THEN
  REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &n + &1`] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
  X_GEN_TAC `t:num->A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n u. FINITE u /\ (t:num->A->bool) n SUBSET u /\ u SUBSET s
          ==> dist(vsum u (f:A->real^N),vsum (t n) f) < inv(&n + &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[dist] THEN
    ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?l. ((\n. vsum ((t:num->A->bool) n) (f:A->real^N)) --> l) sequentially`
  MP_TAC THENL
   [REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e / &2` lemma) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[GE] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `!x y z:real^N.
        dist(z,x) < e / &2 /\ dist(z,y) < e / &2 ==> dist(x,y) < e`) THEN
    EXISTS_TAC `vsum ((t:num->A->bool) m UNION t n) (f:A->real^N)` THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THENL
     [EXISTS_TAC `inv(&m + &1)`; EXISTS_TAC `inv(&n + &1)`] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real^N` THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; family_sums] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `e / &2` lemma) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `(t:num->A->bool) (N1 + N2)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x y l:real^N.
        dist(x,y) < e / &2 /\ dist(y,l) < e / &2 ==> dist(x,l) < e`) THEN
  EXISTS_TAC `vsum ((t:num->A->bool) (N1 + N2)) (f:A->real^N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&(N1 + N2) + &1)` THEN
    ASM_SIMP_TAC[ARITH_RULE `(N2:num) <= N1 + N2`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let FAMILY_SUMMABLE_BOUNDED = prove
 (`!s f:A->real^N.
        family_summable s f <=>
        ?B. !t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= B`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[family_summable; family_sums] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:real^N` (MP_TAC o SPEC `&1`)) THEN
    REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `&2 * &(dimindex(:N)) *
      (norm(l:real^N) + &1 + sum t0 (\x. norm((f:A->real^N) x)))` THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC VSUM_NORM_ALLSUBSETS_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(q:A->bool) /\ q SUBSET s` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q UNION t0:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; UNION_SUBSET] THEN
    SUBGOAL_THEN
     `vsum (q UNION t0) (f:A->real^N) = vsum q f + vsum (t0 DIFF q) f`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `q UNION t0:A->bool = q UNION (t0 DIFF q)` SUBST1_TAC THENL
       [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC[FINITE_DIFF] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->real^N`; `t0 DIFF q:A->bool`] VSUM_NORM) THEN
    MP_TAC(ISPECL [`t0 DIFF q:A->bool`; `t0:A->bool`;
                   `\x. norm((f:A->real^N) x)`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[FINITE_DIFF; NORM_POS_LE; SUBSET_DIFF] THEN
    CONV_TAC NORM_ARITH;
    DISCH_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_CAUCHY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPEC
     `{sum t (\x. norm((f:A->real^N) x)) | FINITE t /\ t SUBSET s}` SUP) THEN
    ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ABBREV_TAC
     `M = sup {sum t (\x. norm((f:A->real^N) x)) |
               FINITE t /\ t SUBSET s}` THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&0`; `{}:A->bool`] THEN
      REWRITE_TAC[SUM_CLAUSES; FINITE_EMPTY; EMPTY_SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `M - e:real`)) THEN
    ASM_REWRITE_TAC[REAL_ARITH `M <= M - e <=> ~(&0 < e)`] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `sum u (\x. norm((f:A->real^N) x))` THEN
    ASM_SIMP_TAC[VSUM_NORM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t UNION u:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET; SUM_UNION] THEN
    ASM_REAL_ARITH_TAC]);;

let FAMILY_SUMMABLE_SUBSET = prove
 (`!s t f:A->real^N.
        family_summable s f /\ t SUBSET s ==> family_summable t f`,
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MESON_TAC[SUBSET_TRANS]);;

let FAMILY_SUMMABLE_NORM = prove
 (`!s f:A->real^N.
        family_summable s (\x. lift(norm(f x))) <=> family_summable s f`,
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_LIFT; REAL_ABS_NORM]);;

let FAMILY_SUMMABLE_CX = prove
 (`!s f:A->real.
        family_summable s (\x. Cx(f x)) <=> family_summable s (\x. lift(f x))`,
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; NORM_LIFT]);;

let FAMILY_SUMMABLE_COMPARISON = prove
 (`!s f:A->real^N g.
        family_summable s (\x. lift(g x)) /\
        (!x. x IN s ==> norm(f x) <= g x)
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_LIFT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:A->bool` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= B ==> a <= B`) THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Order properties of real-valued families (a nonnegative family is         *)
(* summable iff its finite partial sums are bounded, and then its sum is     *)
(* their supremum), and bounds for the norm of the sum.                      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_DROP_POS = prove
 (`!s f:A->real^1 l.
        (f family_sums l) s /\ (!x. x IN s ==> &0 <= drop(f x))
        ==> &0 <= drop l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `f:A->real^1`; `l:real^1`; `{}:A->bool`;
    `{y:real^1 | &0 <= drop y}`] FAMILY_SUMS_IN_CLOSED_SET) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_EMPTY; EMPTY_SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[drop; REAL_ARITH `&0 <= x <=> x >= &0`;
                CLOSED_HALFSPACE_COMPONENT_GE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DROP_VSUM] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[]]);;

let FAMILY_SUMS_DROP_LE = prove
 (`!s f g:A->real^1 l m.
        (f family_sums l) s /\ (g family_sums m) s /\
        (!x. x IN s ==> drop(f x) <= drop(g x))
        ==> drop l <= drop m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\x. (g:A->real^1) x - f x`; `m - l:real^1`]
    FAMILY_SUMS_DROP_POS) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SUB; DROP_SUB; REAL_SUB_LE]);;

let FAMILY_SUMS_DROP_PARTIAL_LE = prove
 (`!s f:A->real^1 l t.
        (f family_sums l) s /\ (!x. x IN s ==> &0 <= drop(f x)) /\
        FINITE t /\ t SUBSET s
        ==> drop(vsum t f) <= drop l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_DROP_LE THEN
  MAP_EVERY EXISTS_TAC
   [`s:A->bool`; `\x. if x IN t then (f:A->real^1) x else vec 0`;
    `f:A->real^1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:A->bool`; `t:A->bool`;
      `\x. if x IN t then (f:A->real^1) x else vec 0`;
      `vsum t (f:A->real^1)`] FAMILY_SUMS_SUPERSET) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC `f:A->real^1` THEN
    ASM_SIMP_TAC[FAMILY_SUMS_FINITE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL; DROP_VEC]]);;

let FAMILY_SUMMABLE_POS = prove
 (`!s f:A->real^1.
        (!x. x IN s ==> &0 <= drop(f x))
        ==> (family_summable s f <=>
             ?b. !t. FINITE t /\ t SUBSET s ==> drop(vsum t f) <= b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET s
        ==> sum t (\x. norm((f:A->real^1) x)) = drop(vsum t f)`
   (fun th -> SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DROP_VSUM; o_DEF] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[NORM_1; REAL_ABS_REFL] THEN
  ASM SET_TAC[]);;

let FAMILY_SUM_POS_SUP = prove
 (`!s f:A->real^1.
        (!x. x IN s ==> &0 <= drop(f x)) /\ family_summable s f
        ==> drop(family_sum s f) =
            sup {drop(vsum t f) | FINITE t /\ t SUBSET s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FAMILY_SUMS_FAMILY_SUM] THEN
  ABBREV_TAC `l = family_sum s (f:A->real^1)` THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_SUP_UNIQUE THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_DROP_PARTIAL_LE THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop l - b` o
      GEN_REWRITE_RULE I [family_sums]) THEN
    ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; DIST_REAL; GSYM drop] THEN
    REAL_ARITH_TAC]);;

let FAMILY_SUMS_BOUND = prove
 (`!s f:A->real^N g l b.
        (f family_sums l) s /\ ((\x. lift(g x)) family_sums lift b) s /\
        (!x. x IN s ==> norm(f x) <= g x)
        ==> norm l <= b`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[NORM_ARITH `norm(x:real^N) = dist(x,vec 0)`] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->real^N`; `{}:A->bool`] THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; DIST_0] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum u (g:A->real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`s:A->bool`; `\x:A. lift(g x)`; `lift b`; `u:A->bool`]
      FAMILY_SUMS_DROP_PARTIAL_LE) THEN
    ASM_SIMP_TAC[DROP_VSUM; o_DEF; LIFT_DROP; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:A->real^N) x)` THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

let FAMILY_SUM_NORM = prove
 (`!s f:A->real^N.
        family_summable s f
        ==> norm(family_sum s f) <=
            drop(family_sum s (\x. lift(norm(f x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`s:A->bool`; `f:A->real^N`; `\x. norm((f:A->real^N) x)`] THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; LIFT_DROP; REAL_LE_REFL;
                  FAMILY_SUMMABLE_NORM]);;

let FAMILY_SUM_NORM_LE = prove
 (`!s f:A->real^N b.
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= b)
        ==> norm(family_sum s f) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (f:A->real^N)` MP_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM FAMILY_SUMS_FAMILY_SUM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[NORM_ARITH `norm(x:real^N) = dist(x,vec 0)`] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->real^N`; `{}:A->bool`] THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; DIST_0] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. norm((f:A->real^N) x))` THEN
  ASM_SIMP_TAC[VSUM_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Only finitely many terms of a summable family are large, and only         *)
(* countably many are nonzero.                                               *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_FINITE_NORM_GE = prove
 (`!s f:A->real^N e.
        family_summable s f /\ &0 < e
        ==> FINITE {x | x IN s /\ e <= norm(f x)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_CAUCHY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `e:real`) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `{x:A}`) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; GSYM REAL_NOT_LE] THEN
  SET_TAC[]);;

let FAMILY_SUMMABLE_COUNTABLE_SUPPORT = prove
 (`!s f:A->real^N.
        family_summable s f ==> COUNTABLE {x | x IN s /\ ~(f x = vec 0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\n. {x | x IN s /\ inv(&n + &1) <= norm((f:A->real^N) x)})
                  (:num))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_UNIONS THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_FINITE_NORM_GE THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `norm((f:A->real^N) x)` REAL_ARCH_INV) THEN
    ASM_REWRITE_TAC[NORM_POS_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&n)` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Families f z depending on a parameter z: the finite partial sums converge *)
(* uniformly for all z at which the family is dominated by a fixed summable  *)
(* real family (the Weierstrass M-test), and the sum is the limit of the     *)
(* sums along a net if the terms converge and are eventually dominated       *)
(* (dominated convergence).                                                  *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_COMPARISON_UNIFORM = prove
 (`!s f:B->A->real^N g e.
        family_summable s (\x. lift(g x)) /\ &0 < e
        ==> ?t. FINITE t /\ t SUBSET s /\
                !z u. (!x. x IN s ==> norm(f z x) <= g x) /\
                      FINITE u /\ t SUBSET u /\ u SUBSET s
                      ==> dist(vsum u (f z),family_sum s (f z)) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e / &2` o
    GEN_REWRITE_RULE I [FAMILY_SUMMABLE_CAUCHY]) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `u:A->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x <= e / &2 ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
  MAP_EVERY EXISTS_TAC
   [`s:A->bool`; `(f:B->A->real^N) z`; `u:A->bool`] THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `g:A->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (v DIFF u) (g:A->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v DIFF u:A->bool`) THEN
  ASM_SIMP_TAC[FINITE_DIFF; NORM_1; DROP_VSUM; o_DEF; LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REAL_ARITH_TAC]);;

let FAMILY_SUM_DOMINATED_CONVERGENCE = prove
 (`!net:B net s f:B->A->real^N g h.
        family_summable s (\x. lift(h x)) /\
        eventually (\z. !x. x IN s ==> norm(f z x) <= h x) net /\
        (!x. x IN s ==> ((\z. f z x) --> g x) net)
        ==> ((\z. family_sum s (f z)) --> family_sum s g) net`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `trivial_limit(net:B net)` THEN ASM_SIMP_TAC[LIM_TRIVIAL] THEN
  SUBGOAL_THEN `!x. x IN s ==> norm((g:A->real^N) x) <= h x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `net:B net` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\z:B. (f:B->A->real^N) z x` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\z:B. !x. x IN s ==> norm((f:B->A->real^N) z x) <= h x` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tendsto] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\k:A->real^N. k`; `h:A->real`; `e / &3`]
    FAMILY_SUM_COMPARISON_UNIFORM) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &3 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`net:B net`; `\x:A z:B. (f:B->A->real^N) z x`; `g:A->real^N`;
    `t:A->bool`] LIM_VSUM) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tendsto] THEN DISCH_THEN(MP_TAC o SPEC `e / &3`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &3 <=> &0 < e`] THEN DISCH_TAC THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC
   `\z:B. (!x. x IN s ==> norm((f:B->A->real^N) z x) <= h x) /\
          dist(vsum t (f z),vsum t (g:A->real^N)) < e / &3` THEN
  ASM_REWRITE_TAC[EVENTUALLY_AND] THEN
  X_GEN_TAC `z:B` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`(f:B->A->real^N) z`; `t:A->bool`] th) THEN
    MP_TAC(SPECL [`g:A->real^N`; `t:A->bool`] th)) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  UNDISCH_TAC
   `dist(vsum t ((f:B->A->real^N) z),vsum t (g:A->real^N)) < e / &3` THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Reindexing along an injective map, and along a bijection of the index set *)
(* onto itself.                                                              *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_REINDEX = prove
 (`!g:A->B s f:B->real^N l.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> ((f family_sums l) (IMAGE g s) <=> ((f o g) family_sums l) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sums] THEN EQ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{x | x IN s /\ (g:A->B) x IN t}` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[];
      SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:A->B) u`) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    MATCH_MP_TAC VSUM_IMAGE THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `IMAGE (g:A->B) t` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET] THEN
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    ABBREV_TAC `u = {x | x IN s /\ (g:A->B) x IN v}` THEN
    SUBGOAL_THEN
     `FINITE(u:A->bool) /\ t SUBSET u /\ u SUBSET s /\ IMAGE (g:A->B) u = v`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[];
        SET_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC VSUM_IMAGE THEN ASM SET_TAC[]]);;

let FAMILY_SUM_REINDEX = prove
 (`!g:A->B s f:B->real^N.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> family_sum (IMAGE g s) f = family_sum s (f o g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_REINDEX = prove
 (`!g:A->B s f:B->real^N.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> (family_summable (IMAGE g s) f <=> family_summable s (f o g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_summable] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC[]);;

let FAMILY_SUMS_BIJECTION = prove
 (`!p:A->A s f:A->real^N l.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> (((f o p) family_sums l) s <=> (f family_sums l) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A->A`; `s:A->bool`; `f:A->real^N`; `l:real^N`]
    FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]);;

let FAMILY_SUM_BIJECTION = prove
 (`!p:A->A s f:A->real^N.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> family_sum s (f o p) = family_sum s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BIJECTION THEN ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_BIJECTION = prove
 (`!p:A->A s f:A->real^N.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> (family_summable s (f o p) <=> family_summable s f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_summable] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BIJECTION THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unions, differences, insertion and deletion of a point.                   *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_UNION = prove
 (`!s t f:A->real^N l m.
        (f family_sums l) s /\ (f family_sums m) t /\ DISJOINT s t
        ==> (f family_sums (l + m)) (s UNION t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t1 UNION t2:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum u (f:A->real^N) = vsum (u INTER s) f + vsum (u INTER t) f`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `u:A->bool = (u INTER s) UNION (u INTER t)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC[FINITE_INTER] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u INTER t:A->bool`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u INTER s:A->bool`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  CONV_TAC NORM_ARITH);;

let FAMILY_SUMMABLE_UNION = prove
 (`!s t f:A->real^N.
        family_summable (s UNION t) f <=>
        family_summable s f /\ family_summable t f`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[FAMILY_SUMMABLE_SUBSET; SUBSET_UNION]; ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `B1:real`) (X_CHOOSE_TAC `B2:real`)) THEN
  EXISTS_TAC `B1 + B2:real` THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `u:A->bool = (u INTER s) UNION (u DIFF s)` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_INTER; FINITE_DIFF] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_INTER; FINITE_DIFF] THEN ASM SET_TAC[]);;

let FAMILY_SUM_UNION = prove
 (`!s t f:A->real^N.
        family_summable s f /\ family_summable t f /\ DISJOINT s t
        ==> family_sum (s UNION t) f = family_sum s f + family_sum t f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_UNION THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUMS_UNIONS = prove
 (`!k f:A->real^N l.
        FINITE k /\ (!s. s IN k ==> (f family_sums l s) s) /\
        pairwise DISJOINT k
        ==> (f family_sums (vsum k l)) (UNIONS k)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[UNIONS_0; VSUM_CLAUSES; FAMILY_SUMS_TRIVIAL] THEN
  MAP_EVERY X_GEN_TAC [`s:A->bool`; `k:(A->bool)->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:A->real^N`; `l:(A->bool)->real^N`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; PAIRWISE_INSERT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; UNIONS_INSERT] THEN
  MATCH_MP_TAC FAMILY_SUMS_UNION THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[SET_RULE
   `DISJOINT (s:A->bool) (UNIONS k) <=> !t. t IN k ==> DISJOINT s t`] THEN
  ASM_MESON_TAC[]);;

let FAMILY_SUMMABLE_UNIONS = prove
 (`!k f:A->real^N.
        FINITE k /\ (!s. s IN k ==> family_summable s f)
        ==> family_summable (UNIONS k) f`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[UNIONS_0; UNIONS_INSERT; FAMILY_SUMMABLE_TRIVIAL;
           FAMILY_SUMMABLE_UNION; FORALL_IN_INSERT]);;

let FAMILY_SUM_UNIONS = prove
 (`!k f:A->real^N.
        FINITE k /\ (!s. s IN k ==> family_summable s f) /\
        pairwise DISJOINT k
        ==> family_sum (UNIONS k) f = vsum k (\s. family_sum s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_UNIONS THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUMS_DIFF = prove
 (`!s t f:A->real^N l m.
        (f family_sums l) s /\ (f family_sums m) t /\ t SUBSET s
        ==> (f family_sums (l - m)) (s DIFF t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (s DIFF t) (f:A->real^N)` MP_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    REWRITE_TAC[SUBSET_DIFF] THEN ASM_MESON_TAC[FAMILY_SUMS_SUMMABLE];
    ALL_TAC] THEN
  REWRITE_TAC[family_summable; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `k:real^N` THEN DISCH_TAC THEN
  SUBGOAL_THEN `l - m:real^N = k` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(VECTOR_ARITH `l:real^N = k + m ==> l - m = k`) THEN
  MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->real^N`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s:A->bool = (s DIFF t) UNION t` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_UNION THEN ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let FAMILY_SUM_DIFF = prove
 (`!s t f:A->real^N.
        family_summable s f /\ t SUBSET s
        ==> family_sum (s DIFF t) f = family_sum s f - family_sum t f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_DIFF THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
  ASM_MESON_TAC[FAMILY_SUMMABLE_SUBSET]);;

let FAMILY_SUMS_INSERT = prove
 (`!s f:A->real^N l a.
        (f family_sums l) s /\ ~(a IN s)
        ==> (f family_sums (f a + l)) (a INSERT s)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SET_RULE `(a:A) INSERT s = {a} UNION s`] THEN
  MATCH_MP_TAC FAMILY_SUMS_UNION THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_SING] THEN ASM SET_TAC[]);;

let FAMILY_SUMMABLE_INSERT = prove
 (`!s f:A->real^N a.
        family_summable (a INSERT s) f <=> family_summable s f`,
  ONCE_REWRITE_TAC[SET_RULE `(a:A) INSERT s = {a} UNION s`] THEN
  SIMP_TAC[FAMILY_SUMMABLE_UNION; FAMILY_SUMMABLE_FINITE; FINITE_SING]);;

let FAMILY_SUM_INSERT = prove
 (`!s f:A->real^N a.
        family_summable s f
        ==> family_sum (a INSERT s) f =
            if a IN s then family_sum s f else f a + family_sum s f`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[SET_RULE `(a:A) IN s ==> a INSERT s = s`];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_INSERT THEN
    ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]]);;

let FAMILY_SUMS_DELETE = prove
 (`!s f:A->real^N l a.
        (f family_sums l) s /\ a IN s
        ==> (f family_sums (l - f a)) (s DELETE a)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SET_RULE `s DELETE (a:A) = s DIFF {a}`] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIFF THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_SING; SING_SUBSET]);;

let FAMILY_SUMMABLE_DELETE = prove
 (`!s f:A->real^N a.
        family_summable (s DELETE a) f <=> family_summable s f`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `(a:A) INSERT (s DELETE a)` THEN
    ASM_REWRITE_TAC[FAMILY_SUMMABLE_INSERT] THEN SET_TAC[];
    MESON_TAC[FAMILY_SUMMABLE_SUBSET; DELETE_SUBSET]]);;

let FAMILY_SUM_DELETE = prove
 (`!s f:A->real^N a.
        family_summable s f /\ a IN s
        ==> family_sum (s DELETE a) f = family_sum s f - f a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_DELETE THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Grouping the terms by the fibres of a map p:A->B: the sum over s is the   *)
(* sum over the fibres of the sums over each fibre, and a criterion for      *)
(* summability in terms of the fibres.                                       *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_FIBRES_FINITE = prove
 (`!p:A->B s f:A->real^N k.
        family_summable s f /\ FINITE k
        ==> (f family_sums
             (vsum k (\i. family_sum {x | x IN s /\ p x = i} f)))
            {x | x IN s /\ p x IN k}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; VSUM_CLAUSES; FAMILY_SUMS_TRIVIAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `k:B->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `{x | x IN s /\ (p:A->B) x IN a INSERT k} =
    {x | x IN s /\ p x = a} UNION {x | x IN s /\ p x IN k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_INSERT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_UNION THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[]]);;

let FAMILY_SUMS_PARTITION = prove
 (`!p:A->B s k f:A->real^N.
        family_summable s f /\ (!x. x IN s ==> p x IN k)
        ==> ((\i. family_sum {x | x IN s /\ p x = i} f) family_sums
             (family_sum s f)) k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
  ABBREV_TAC `l = family_sum s (f:A->real^N)` THEN
  REWRITE_TAC[family_sums] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (p:A->B) t0` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `j:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A->B`; `s:A->bool`; `f:A->real^N`; `j:B->bool`]
    FAMILY_SUMS_FIBRES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= e / &2 /\ &0 < e ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
  MAP_EVERY EXISTS_TAC
   [`{x | x IN s /\ (p:A->B) x IN j}`; `f:A->real^N`; `t0:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let FAMILY_SUM_PARTITION = prove
 (`!p:A->B s k f:A->real^N.
        family_summable s f /\ (!x. x IN s ==> p x IN k)
        ==> family_sum k (\i. family_sum {x | x IN s /\ p x = i} f) =
            family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_PARTITION THEN ASM_REWRITE_TAC[]);;

let FAMILY_SUMMABLE_PARTITION = prove
 (`!p:A->B s k f:A->real^N g b.
        (!x. x IN s ==> p x IN k) /\
        (!i t. i IN k /\ FINITE t /\ t SUBSET {x | x IN s /\ p x = i}
               ==> sum t (\x. norm(f x)) <= g i) /\
        (!j. FINITE j /\ j SUBSET k ==> sum j g <= b)
        ==> family_summable s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A->B`; `\x. norm((f:A->real^N) x)`; `t:A->bool`;
                 `IMAGE (p:A->B) t`] SUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum (IMAGE (p:A->B) t) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    ASM SET_TAC[]]);;

let FAMILY_SUMMABLE_PARTITION_EQ = prove
 (`!p:A->B s k f:A->real^N.
        (!x. x IN s ==> p x IN k)
        ==> (family_summable s f <=>
             (!i. i IN k ==> family_summable {x | x IN s /\ p x = i} f) /\
             family_summable k
              (\i. family_sum {x | x IN s /\ p x = i}
                              (\x. lift(norm(f x)))))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
      EXISTS_TAC `family_sum s (\x. lift(norm((f:A->real^N) x)))` THEN
      MATCH_MP_TAC FAMILY_SUMS_PARTITION THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM]];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FAMILY_SUMMABLE_BOUNDED]) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `b:real` THEN
    DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PARTITION THEN
    MAP_EVERY EXISTS_TAC
     [`p:A->B`; `k:B->bool`;
      `\i. drop(family_sum {x | x IN s /\ (p:A->B) x = i}
                           (\x. lift(norm((f:A->real^N) x))))`;
      `b:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:B`; `t:A->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`{x | x IN s /\ (p:A->B) x = i}`;
        `\x. lift(norm((f:A->real^N) x))`;
        `family_sum {x | x IN s /\ (p:A->B) x = i}
                    (\x. lift(norm((f:A->real^N) x)))`;
        `t:A->bool`] FAMILY_SUMS_DROP_PARTIAL_LE) THEN
      ASM_SIMP_TAC[FAMILY_SUMS_FAMILY_SUM; FAMILY_SUMMABLE_NORM; LIFT_DROP;
                   NORM_POS_LE; DROP_VSUM; o_DEF];
      X_GEN_TAC `j:B->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum j (\i. norm(family_sum {x | x IN s /\ (p:A->B) x = i}
                                   (\x. lift(norm((f:A->real^N) x)))))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NORM_1; REAL_ABS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* Products of index sets: the sum over s CROSS t as an iterated sum in      *)
(* either order, summability of rows and columns, and criteria for           *)
(* summability on a product.                                                 *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_FIBRE_FST = prove
 (`!s t f:A#B->real^N i.
        i IN s
        ==> family_sum {x | x IN s CROSS t /\ FST x = i} f =
            family_sum t (\j. f(i,j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN s CROSS t /\ FST x = i} = IMAGE (\j. (i:A),(j:B)) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

let FAMILY_SUM_FIBRE_SND = prove
 (`!s t f:A#B->real^N j.
        j IN t
        ==> family_sum {x | x IN s CROSS t /\ SND x = j} f =
            family_sum s (\i. f(i,j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN s CROSS t /\ SND x = j} = IMAGE (\i. (i:A),(j:B)) s`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

let FAMILY_SUMS_FST = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> ((\i. family_sum t (\j. f(i,j))) family_sums
             (family_sum (s CROSS t) f)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST:A#B->A`; `(s:A->bool) CROSS (t:B->bool)`; `s:A->bool`;
                 `f:A#B->real^N`] FAMILY_SUMS_PARTITION) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  SIMP_TAC[FAMILY_SUM_FIBRE_FST]);;

let FAMILY_SUMS_SND = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> ((\j. family_sum s (\i. f(i,j))) family_sums
             (family_sum (s CROSS t) f)) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SND:A#B->B`; `(s:A->bool) CROSS (t:B->bool)`; `t:B->bool`;
                 `f:A#B->real^N`] FAMILY_SUMS_PARTITION) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  SIMP_TAC[FAMILY_SUM_FIBRE_SND]);;

let FAMILY_SUM_FST = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum s (\i. family_sum t (\j. f(i,j))) =
            family_sum (s CROSS t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FST]);;

let FAMILY_SUM_SND = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum t (\j. family_sum s (\i. f(i,j))) =
            family_sum (s CROSS t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SND]);;

let FAMILY_SUM_SWAP = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum s (\i. family_sum t (\j. f(i,j))) =
            family_sum t (\j. family_sum s (\i. f(i,j)))`,
  SIMP_TAC[FAMILY_SUM_FST; FAMILY_SUM_SND]);;

let FAMILY_SUMMABLE_ROW = prove
 (`!s t f:A#B->real^N i.
        family_summable (s CROSS t) f /\ i IN s
        ==> family_summable t (\j. f(i,j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\j:B. (i:A),j`; `t:B->bool`; `f:A#B->real^N`]
    FAMILY_SUMMABLE_REINDEX) THEN
  ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; REWRITE_TAC[o_DEF]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `(s:A->bool) CROSS (t:B->bool)` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS]);;

let FAMILY_SUMMABLE_COLUMN = prove
 (`!s t f:A#B->real^N j.
        family_summable (s CROSS t) f /\ j IN t
        ==> family_summable s (\i. f(i,j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:A. i,(j:B)`; `s:A->bool`; `f:A#B->real^N`]
    FAMILY_SUMMABLE_REINDEX) THEN
  ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; REWRITE_TAC[o_DEF]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `(s:A->bool) CROSS (t:B->bool)` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS]);;

let FAMILY_SUMMABLE_PRODUCT = prove
 (`!s t f:A#B->real^N g b.
        (!i u. i IN s /\ FINITE u /\ u SUBSET t
               ==> sum u (\j. norm(f(i,j))) <= g i) /\
        (!j. FINITE j /\ j SUBSET s ==> sum j g <= b)
        ==> family_summable (s CROSS t) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `FST:A#B->A` FAMILY_SUMMABLE_PARTITION) THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `g:A->real`; `b:real`] THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:A`; `u:A#B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN u ==> x = (i:A),SND(x:A#B) /\ SND x IN t`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    UNDISCH_TAC
     `u SUBSET {x | x IN (s:A->bool) CROSS (t:B->bool) /\ FST x = i}` THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum u (\x. norm((f:A#B->real^N) x)) =
    sum (IMAGE SND u) (\j. norm(f(i:A,j:B)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:A#B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let FAMILY_SUMMABLE_PRODUCT_EQ = prove
 (`!s t f:A#B->real^N.
        family_summable (s CROSS t) f <=>
        (!i. i IN s ==> family_summable t (\j. f(i,j))) /\
        family_summable s (\i. family_sum t (\j. lift(norm(f(i,j)))))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FAMILY_SUMMABLE_ROW];
      MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`;
                     `\x. lift(norm((f:A#B->real^N) x))`] FAMILY_SUMS_FST) THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM] THEN
      MESON_TAC[FAMILY_SUMS_SUMMABLE]];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FAMILY_SUMMABLE_BOUNDED]) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `b:real` THEN
    DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
    MAP_EVERY EXISTS_TAC
     [`\i. drop(family_sum t (\j. lift(norm((f:A#B->real^N)(i,j)))))`;
      `b:real`] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:A`; `u:B->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`t:B->bool`; `\j. lift(norm((f:A#B->real^N)(i,j)))`;
        `family_sum t (\j. lift(norm((f:A#B->real^N)(i,j))))`;
        `u:B->bool`] FAMILY_SUMS_DROP_PARTIAL_LE) THEN
      ASM_SIMP_TAC[FAMILY_SUMS_FAMILY_SUM; FAMILY_SUMMABLE_NORM; LIFT_DROP;
                   NORM_POS_LE; DROP_VSUM; o_DEF];
      X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum j (\i. norm(family_sum t
                         (\j. lift(norm((f:A#B->real^N)(i,j))))))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NORM_1; REAL_ABS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The product of two summable families under a bilinear map, in particular  *)
(* the product of two complex families and of a real and a vector family.    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_BILINEAR = prove
 (`!h:real^M->real^N->real^P s t f:A->real^M g:B->real^N a b.
        bilinear h /\ (f family_sums a) s /\ (g family_sums b) t
        ==> ((\(x,y). h (f x) (g y)) family_sums (h a b)) (s CROSS t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[bilinear; ETA_AX] th))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `family_summable (s CROSS t)
     (\(x:A,y:B). (h:real^M->real^N->real^P) (f x) (g y))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
      MATCH_MP BILINEAR_BOUNDED_POS) THEN
    SUBGOAL_THEN
     `family_summable s (f:A->real^M) /\ family_summable t (g:B->real^N)`
    MP_TAC THENL [ASM_MESON_TAC[FAMILY_SUMS_SUMMABLE]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [FAMILY_SUMMABLE_BOUNDED] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_TAC `B1:real`) (X_CHOOSE_TAC `B2:real`)) THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
    MAP_EVERY EXISTS_TAC
     [`\i. (B * norm((f:A->real^M) i)) * B2`; `(B * B1) * B2:real`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:A`; `u:B->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum u (\j. (B * norm((f:A->real^M) i)) * norm((g:B->real^N) j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC];
        REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; NORM_POS_LE]];
      X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[SUM_LMUL; SUM_RMUL] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        FIRST_X_ASSUM(MP_TAC o SPEC `{}:B->bool`) THEN
        REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_sum (s CROSS t)
     (\(x:A,y:B). (h:real^M->real^N->real^P) (f x) (g y)) = h a b`
   (fun th -> ASM_SMT_TAC[th; FAMILY_SUMS_FAMILY_SUM]) THEN
  MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`s:A->bool`; `\i:A. (h:real^M->real^N->real^P) (f i) b`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_FST) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`t:B->bool`; `g:B->real^N`; `(h:real^M->real^N->real^P) (f(i:A))`;
      `b:real^N`] FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`s:A->bool`; `f:A->real^M`; `\x. (h:real^M->real^N->real^P) x b`;
      `a:real^M`] FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC[]]);;

let FAMILY_SUMS_COMPLEX_MUL = prove
 (`!s t f:A->complex g:B->complex a b.
        (f family_sums a) s /\ (g family_sums b) t
        ==> ((\(x,y). f x * g y) family_sums (a * b)) (s CROSS t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `s:A->bool`; `t:B->bool`;
    `f:A->complex`; `g:B->complex`; `a:complex`; `b:complex`]
   FAMILY_SUMS_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

let FAMILY_SUMMABLE_COMPLEX_MUL = prove
 (`!s t f:A->complex g:B->complex.
        family_summable s f /\ family_summable t g
        ==> family_summable (s CROSS t) (\(x,y). f x * g y)`,
  REWRITE_TAC[family_summable] THEN SMT_TAC[FAMILY_SUMS_COMPLEX_MUL]);;

let FAMILY_SUM_COMPLEX_MUL = prove
 (`!s t f:A->complex g:B->complex.
        family_summable s f /\ family_summable t g
        ==> family_sum (s CROSS t) (\(x,y). f x * g y) =
            family_sum s f * family_sum t g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_MUL THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUMS_MUL = prove
 (`!s t c:A->real g:B->real^N a b.
        ((\x. lift(c x)) family_sums lift a) s /\ (g family_sums b) t
        ==> ((\(x,y). c x % g y) family_sums (a % b)) (s CROSS t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x y:real^N. drop x % y`; `s:A->bool`; `t:B->bool`;
    `\x:A. lift(c x)`; `g:B->real^N`; `lift a`; `b:real^N`]
   FAMILY_SUMS_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* Families indexed by natural numbers and series: a summable family is an   *)
(* absolutely convergent series, with the same sum.                          *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_SERIES = prove
 (`!s f:num->real^N l. (f family_sums l) s ==> (f sums l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums; sums; LIM_SEQUENTIALLY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `t:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INTER_NUMSEG; INTER_SUBSET; SUBSET_INTER] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN
  ASM_MESON_TAC[LE_TRANS]);;

let FAMILY_SUMMABLE_SERIES = prove
 (`!s f:num->real^N.
        family_summable s f <=> summable s (\n. lift(norm(f n)))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM FAMILY_SUMMABLE_NORM] THEN
    REWRITE_TAC[family_summable; summable] THEN
    MESON_TAC[FAMILY_SUMS_SERIES];
    REWRITE_TAC[summable; sums; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `l:real^1` THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_UNIV;
                FAMILY_SUMMABLE_BOUNDED] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPEC `t:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (fun th ->
      FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASSUME_TAC th)) THEN
    SIMP_TAC[NORM_1; DROP_VSUM; FINITE_INTER_NUMSEG; o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> abs b <= B ==> a <= B`) THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_INTER_NUMSEG; NORM_POS_LE; SUBSET_INTER] THEN
    ASM_REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0]]);;

let FAMILY_SUMMABLE_COMPARISON_SERIES = prove
 (`!s f:num->real^N g.
        summable s (\n. lift(g n)) /\ (!n. n IN s ==> norm(f n) <= g n)
        ==> family_summable s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
  ASM_REWRITE_TAC[o_DEF; NORM_LIFT; REAL_ABS_NORM] THEN
  EXISTS_TAC `0` THEN ASM_SIMP_TAC[]);;

let FAMILY_SUMS_SERIES_EQ = prove
 (`!s f:num->real^N l.
        summable s (\n. lift(norm(f n)))
        ==> ((f family_sums l) s <=> (f sums l) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FAMILY_SUMMABLE_SERIES] THEN
  REWRITE_TAC[GSYM FAMILY_SUMS_FAMILY_SUM] THEN DISCH_TAC THEN
  EQ_TAC THEN REWRITE_TAC[FAMILY_SUMS_SERIES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `l = family_sum s (f:num->real^N)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`f:num->real^N`; `s:num->bool`] THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SERIES]);;

let FAMILY_SUM_INFSUM = prove
 (`!s f:num->real^N. family_summable s f ==> family_sum s f = infsum s f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Families indexed by the integers and two-sided series.                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_INT = prove
 (`!f:int->real^N m n.
        family_summable (:int) f <=>
        summable (from m) (\k. lift(norm(f(&k)))) /\
        summable (from n) (\k. lift(norm(f(--(&k)))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(:int) = IMAGE (\k. &k) (:num) UNION IMAGE (\k. --(&k)) (:num)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[INT_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_UNION] THEN
  SIMP_TAC[FAMILY_SUMMABLE_REINDEX; INT_OF_NUM_EQ; INT_EQ_NEG2] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_SERIES; o_DEF; GSYM FROM_0] THEN
  BINOP_TAC THEN MATCH_ACCEPT_TAC SUMMABLE_FROM_ELSEWHERE_EQ);;

let FAMILY_SUM_INT = prove
 (`!f:int->real^N.
        family_summable (:int) f
        ==> family_sum (:int) f =
            infsum (from 0) (\n. f(&n)) + infsum (from 1) (\n. f(--(&n)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(:int) = IMAGE (\n. &n) (from 0) UNION IMAGE (\n. --(&n)) (from 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV; IN_FROM; LE_0] THEN
    X_GEN_TAC `x:int` THEN
    DISJ_CASES_TAC(SPEC `x:int` INT_IMAGE) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    ASM_CASES_TAC `n = 0` THENL
     [DISJ1_TAC THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[INT_NEG_0];
      DISJ2_TAC THEN EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[LE_1]];
    ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_UNION] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_UNION o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SET_RULE
     `DISJOINT (IMAGE (f:num->int) s) (IMAGE (g:num->int) t) <=>
      !x y. x IN s /\ y IN t ==> ~(f x = g y)`] THEN
    REWRITE_TAC[IN_FROM; INT_ARITH `x:int = --y <=> x + y = &0`;
                INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SIMP_TAC[FAMILY_SUMMABLE_REINDEX; FAMILY_SUM_REINDEX; INT_OF_NUM_EQ;
           INT_EQ_NEG2; o_DEF; FAMILY_SUM_INFSUM]);;

let FAMILY_SUMS_INT = prove
 (`!f:int->real^N a b.
        family_summable (:int) f /\
        ((\n. f(&n)) sums a) (from 0) /\ ((\n. f(--(&n))) sums b) (from 1)
        ==> (f family_sums (a + b)) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a + b = family_sum (:int) (f:int->real^N)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FAMILY_SUM_INT] THEN BINOP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]]);;

let FAMILY_SUMS_INT_SERIES = prove
 (`!f:int->real^N l.
        (f family_sums l) (:int)
        ==> ((\n. f(&n) + f(--(&n))) sums (l - f(&0))) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  ASM_SIMP_TAC[FAMILY_SUM_INT] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [SPECL [`f:int->real^N`; `0`; `1`] FAMILY_SUMMABLE_INT]) THEN
  DISCH_THEN(CONJUNCTS_THEN
   (MP_TAC o MATCH_MP SERIES_LIFT_ABSCONV_IMP_CONV)) THEN
  REWRITE_TAC[GSYM SUMS_INFSUM] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP SERIES_ADD (CONJ
     (MATCH_MP SUMS_OFFSET (CONJ th2 (ARITH_RULE `0 < 1 /\ 0 <= 1`)))
     th1)))) THEN
  REWRITE_TAC[SUB_REFL; VSUM_SING_NUMSEG;
              VECTOR_ARITH `(a - c) + b:real^N = (a + b) - c`]);;

(* ------------------------------------------------------------------------- *)
(* Sums over sets of integers in symmetric order: the limit of the sums over *)
(* the i in s with abs i <= n as n tends to infinity. A summable family      *)
(* indexed by integers has the same symmetric sum, but symmetric sums also   *)
(* exist for conditionally convergent two-sided series, such as the partial  *)
(* fractions of the cotangent ("Eisenstein summation").                      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("symmetric_sums",(12,"right"));;

let symmetric_sums = new_definition
 `((f:int->real^N) symmetric_sums l) s <=>
        ((\n. vsum {i | i IN s /\ abs i <= &n} f) --> l) sequentially`;;

let symmetric_sum = new_definition
 `symmetric_sum s (f:int->real^N) = @l. (f symmetric_sums l) s`;;

let symmetric_summable = new_definition
 `symmetric_summable s (f:int->real^N) <=> ?l. (f symmetric_sums l) s`;;

let FINITE_INT_ABS_LE = prove
 (`!n. FINITE {i:int | abs i <= &n}`,
  REWRITE_TAC[INT_ABS_BOUNDS; FINITE_INT_SEG]);;

let FINITE_INT_ABS_LE_RESTRICT = prove
 (`!s n. FINITE {i:int | i IN s /\ abs i <= &n}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:int | abs i <= &n}` THEN
  REWRITE_TAC[FINITE_INT_ABS_LE] THEN SET_TAC[]);;

let FINITE_INT_BOUNDED = prove
 (`!t:int->bool. FINITE t ==> ?N. !i. i IN t ==> abs i <= &N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (\i:int. num_of_int(abs i)) t` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]);;

let SYMMETRIC_SUMS_UNIQUE = prove
 (`!s f:int->real^N l l'.
        (f symmetric_sums l) s /\ (f symmetric_sums l') s ==> l = l'`,
  REWRITE_TAC[symmetric_sums] THEN
  MESON_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]);;

let SYMMETRIC_SUM_UNIQUE = prove
 (`!s f:int->real^N l. (f symmetric_sums l) s ==> symmetric_sum s f = l`,
  REWRITE_TAC[symmetric_sum] THEN MESON_TAC[SYMMETRIC_SUMS_UNIQUE]);;

let SYMMETRIC_SUMS_SUMMABLE = prove
 (`!s f:int->real^N l. (f symmetric_sums l) s ==> symmetric_summable s f`,
  REWRITE_TAC[symmetric_summable] THEN MESON_TAC[]);;

let SYMMETRIC_SUMS_SYMMETRIC_SUM = prove
 (`!s f:int->real^N.
        (f symmetric_sums (symmetric_sum s f)) s <=> symmetric_summable s f`,
  REWRITE_TAC[symmetric_sum; symmetric_summable] THEN
  CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC[]);;

let SYMMETRIC_SUMS_EQ = prove
 (`!s f g:int->real^N l.
        (!i. i IN s ==> f i = g i) /\ (f symmetric_sums l) s
        ==> (g symmetric_sums l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let SYMMETRIC_SUMS_RESTRICT = prove
 (`!s f:int->real^N l.
        ((\i. if i IN s then f i else vec 0) symmetric_sums l) (:int) <=>
        (f symmetric_sums l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums; IN_UNIV] THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [CONJ_SYM] THEN
  REWRITE_TAC[]);;

let SYMMETRIC_SUMS_0 = prove
 (`!s. ((\i. vec 0:real^N) symmetric_sums vec 0) s`,
  REWRITE_TAC[symmetric_sums; VSUM_0; LIM_CONST]);;

let SYMMETRIC_SUMS_LINEAR = prove
 (`!s f:int->real^M h:real^M->real^N l.
        (f symmetric_sums l) s /\ linear h
        ==> ((\i. h(f i)) symmetric_sums h l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP LIM_LINEAR th) THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_INT_ABS_LE_RESTRICT; o_DEF]);;

let SYMMETRIC_SUMS_ADD = prove
 (`!s f g:int->real^N a b.
        (f symmetric_sums a) s /\ (g symmetric_sums b) s
        ==> ((\i. f i + g i) symmetric_sums (a + b)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums] THEN
  SIMP_TAC[VSUM_ADD; FINITE_INT_ABS_LE_RESTRICT] THEN
  MATCH_ACCEPT_TAC LIM_ADD);;

let SYMMETRIC_SUMS_SUB = prove
 (`!s f g:int->real^N a b.
        (f symmetric_sums a) s /\ (g symmetric_sums b) s
        ==> ((\i. f i - g i) symmetric_sums (a - b)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums] THEN
  SIMP_TAC[VSUM_SUB; FINITE_INT_ABS_LE_RESTRICT] THEN
  MATCH_ACCEPT_TAC LIM_SUB);;

let SYMMETRIC_SUMS_NEG = prove
 (`!s f:int->real^N l.
        (f symmetric_sums l) s ==> ((\i. --(f i)) symmetric_sums (--l)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums; VSUM_NEG] THEN
  MATCH_ACCEPT_TAC LIM_NEG);;

let SYMMETRIC_SUMS_CMUL = prove
 (`!s f:int->real^N c l.
        (f symmetric_sums l) s ==> ((\i. c % f i) symmetric_sums (c % l)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums; VSUM_LMUL] THEN
  MATCH_ACCEPT_TAC LIM_CMUL);;

let SYMMETRIC_SUMS_COMPLEX_LMUL = prove
 (`!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. c * f i) symmetric_sums (c * l)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:int->bool`; `f:int->complex`; `\z:complex. c * z`; `l:complex`]
   SYMMETRIC_SUMS_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_COMPLEX_MUL]);;

let SYMMETRIC_SUMS_COMPLEX_RMUL = prove
 (`!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. f i * c) symmetric_sums (l * c)) s`,
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[SYMMETRIC_SUMS_COMPLEX_LMUL]);;

let SYMMETRIC_SUMS_COMPLEX_DIV = prove
 (`!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. f i / c) symmetric_sums (l / c)) s`,
  REWRITE_TAC[complex_div; SYMMETRIC_SUMS_COMPLEX_RMUL]);;

let SYMMETRIC_SUMS_REFLECT = prove
 (`!s f:int->real^N l.
        ((\i. f(--i)) symmetric_sums l) (IMAGE (--) s) <=>
        (f symmetric_sums l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `{i:int | i IN IMAGE (--) s /\ abs i <= &n} =
    IMAGE (--) {i | i IN s /\ abs i <= &n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[INT_ABS_NEG];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  SIMP_TAC[INT_EQ_NEG2; FINITE_INT_ABS_LE_RESTRICT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF; INT_NEG_NEG; ETA_AX]);;

let SYMMETRIC_SUMS_REFLECT_UNIV = prove
 (`!f:int->real^N l.
        ((\i. f(--i)) symmetric_sums l) (:int) <=>
        (f symmetric_sums l) (:int)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM SYMMETRIC_SUMS_REFLECT] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
  REWRITE_TAC[IN_UNIV] THEN MESON_TAC[INT_NEG_NEG]);;

let FAMILY_SUMS_IMP_SYMMETRIC_SUMS = prove
 (`!s f:int->real^N l. (f family_sums l) s ==> (f symmetric_sums l) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[family_sums; symmetric_sums; LIM_SEQUENTIALLY] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  ASM_CASES_TAC `&0 < e` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `N:num` o MATCH_MP FINITE_INT_BOUNDED) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INT_ABS_LE_RESTRICT; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS `&N:int` THEN
  ASM_SIMP_TAC[INT_OF_NUM_LE]);;

let FAMILY_SUM_SYMMETRIC_SUM = prove
 (`!s f:int->real^N.
        family_summable s f ==> symmetric_sum s f = family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SYMMETRIC_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

let FAMILY_SUMS_SYMMETRIC_SUMS_EQ = prove
 (`!s f:int->real^N l.
        family_summable s f
        ==> ((f family_sums l) s <=> (f symmetric_sums l) s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[FAMILY_SUMS_IMP_SYMMETRIC_SUMS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `l:real^N = family_sum s (f:int->real^N)` SUBST1_TAC THENL
   [MATCH_MP_TAC SYMMETRIC_SUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`s:int->bool`; `f:int->real^N`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
    ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM];
    ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]]);;

let SYMMETRIC_SUMS_FINITE = prove
 (`!s f:int->real^N. FINITE s ==> (f symmetric_sums vsum s f) s`,
  SIMP_TAC[FAMILY_SUMS_IMP_SYMMETRIC_SUMS; FAMILY_SUMS_FINITE]);;

let VSUM_INT_ABS_LE = prove
 (`!f:int->real^N n.
        vsum {i | abs i <= &n} f =
        vsum (0..n) (\k. if k = 0 then f(&0) else f(&k) + f(--(&k)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; SING_GSPEC; VSUM_SING;
                INT_ARITH `abs i <= &0 <=> i:int = &0`];
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; NOT_SUC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `{i:int | abs i <= &(SUC n)} =
      &(SUC n) INSERT (--(&(SUC n))) INSERT {i | abs i <= &n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM;
                  GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_INT_ABS_LE] THEN
    REWRITE_TAC[IN_INSERT; IN_ELIM_THM; GSYM INT_OF_NUM_SUC] THEN
    MP_TAC(SPEC `n:num` INT_POS) THEN
    SIMP_TAC[INT_ARITH
     `&0 <= n ==> ~(n + &1:int = --(n + &1) \/ abs(n + &1) <= n) /\
                  ~(abs(--(n + &1)) <= n)`] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[VECTOR_ADD_AC]]);;

let SYMMETRIC_SUMS_SERIES = prove
 (`!f:int->real^N l.
        (f symmetric_sums l) (:int) <=>
        ((\k. if k = 0 then f(&0) else f(&k) + f(--(&k))) sums l) (from 0)`,
  REWRITE_TAC[symmetric_sums; sums; FROM_INTER_NUMSEG; IN_UNIV;
              VSUM_INT_ABS_LE]);;

let SYMMETRIC_SUMS_SERIES_ALT = prove
 (`!f:int->real^N l.
        (f symmetric_sums l) (:int) <=>
        ((\k. f(&k) + f(--(&k))) sums (l - f(&0))) (from 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES; sums; FROM_INTER_NUMSEG] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
  SUBGOAL_THEN
   `!n. vsum (0 + 1..n)
             (\k. if k = 0 then (f:int->real^N)(&0) else f(&k) + f(--(&k))) =
        vsum (1..n) (\k. f(&k) + f(--(&k)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN
    SIMP_TAC[ARITH_RULE `1 <= k /\ k <= n ==> ~(k = 0)`];
    GEN_REWRITE_TAC BINOP_CONV [LIM_NULL] THEN
    REWRITE_TAC[VECTOR_ARITH `(a + s) - l:real^N = s - (l - a)`]]);;

let SYMMETRIC_SUMS_TELESCOPE = prove
 (`!f:int->real^N l.
        ((\i. f i - f(i + &1)) symmetric_sums l) (:int) <=>
        ((\n. f(--(&n)) - f(&n + &1)) --> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symmetric_sums; IN_UNIV] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; VSUM_INT_ABS_LE] THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; NOT_SUC; INT_NEG_0] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC;
              INT_ARITH `--(x + &1) + &1:int = --x`] THEN
  CONV_TAC VECTOR_ARITH);;

let SERIES_IMP_SYMMETRIC_SUMS = prove
 (`!f:int->real^N a b.
        ((\n. f(&n)) sums a) (from 0) /\ ((\n. f(--(&n))) sums b) (from 1)
        ==> (f symmetric_sums (a + b)) (:int)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT] THEN
  REWRITE_TAC[VECTOR_ARITH `(a + b) - c:real^N = (a - c) + b`] THEN
  MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\n. (f:int->real^N)(&n)`; `a:real^N`; `0`; `1`]
    SUMS_OFFSET) THEN
  ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* More on sums over the integers: an odd family has the symmetric sum 0,    *)
(* sums of families over the integers are invariant under i |-> -i, and the  *)
(* inner sums of a summable family over pairs of integers can be taken in    *)
(* symmetric order.                                                          *)
(* ------------------------------------------------------------------------- *)

let SYMMETRIC_SUMS_ODD = prove
 (`!s f:int->real^N.
        (!i. i IN s ==> --i IN s /\ f(--i) = --(f i))
        ==> (f symmetric_sums vec 0) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM SYMMETRIC_SUMS_RESTRICT] THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES] THEN
  MATCH_MP_TAC SUMS_EQ THEN EXISTS_TAC `\k:num. vec 0:real^N` THEN
  REWRITE_TAC[SERIES_0] THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    ASM_REWRITE_TAC[INT_NEG_0] THEN CONV_TAC VECTOR_ARITH;
    FIRST_ASSUM(MP_TAC o SPEC `&k:int`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--(&k):int`) THEN
    REWRITE_TAC[INT_NEG_NEG] THEN
    ASM_CASES_TAC `(&k:int) IN s` THEN ASM_CASES_TAC `--(&k:int) IN s` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH]);;

let FAMILY_SUMS_REFLECT = prove
 (`!s f:int->real^N l.
        ((\i. f(--i)) family_sums l) (IMAGE (--) s) <=> (f family_sums l) s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`(--):int->int`; `s:int->bool`; `\i:int. (f:int->real^N)(--i)`;
    `l:real^N`] FAMILY_SUMS_REINDEX) THEN
  REWRITE_TAC[INT_EQ_NEG2; o_DEF; INT_NEG_NEG; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[]);;

let FAMILY_SUMS_REFLECT_UNIV = prove
 (`!f:int->real^N l.
        ((\i. f(--i)) family_sums l) (:int) <=> (f family_sums l) (:int)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM FAMILY_SUMS_REFLECT] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
  REWRITE_TAC[IN_UNIV] THEN MESON_TAC[INT_NEG_NEG]);;

let FAMILY_SUMS_FST_SYMMETRIC_SUMS = prove
 (`!s f:A#int->real^N g l.
        (f family_sums l) (s CROSS (:int)) /\
        (!i. i IN s ==> ((\j. f(i,j)) symmetric_sums g i) (:int))
        ==> (g family_sums l) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_FST) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL [`s:A->bool`; `(:int)`; `f:A#int->real^N`; `i:A`]
    FAMILY_SUMMABLE_ROW) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SYMMETRIC_SUMS_EQ]);;

let FAMILY_SUMS_SND_SYMMETRIC_SUMS = prove
 (`!t f:int#B->real^N g l.
        (f family_sums l) ((:int) CROSS t) /\
        (!j. j IN t ==> ((\i. f(i,j)) symmetric_sums g j) (:int))
        ==> (g family_sums l) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_SND) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `j:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL [`(:int)`; `t:B->bool`; `f:int#B->real^N`; `j:B`]
    FAMILY_SUMMABLE_COLUMN) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SYMMETRIC_SUMS_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Products of families of complex numbers over arbitrary index sets         *)
(* (unordered products).                                                     *)
(*                                                                           *)
(* For a family f:A->complex and an index set s:A->bool,                     *)
(*                                                                           *)
(*   (f family_products z) s    the finite partial products cproduct u f     *)
(*                              tend to z along the finite subsets u of s:   *)
(*                              for each e > 0 there is a finite t SUBSET s  *)
(*                              with dist(cproduct u f,z) < e for all finite *)
(*                              u with t SUBSET u and u SUBSET s             *)
(*   family_product s f         the limit z, if there is one                 *)
(*   family_multipliable s f    there is such a limit                        *)
(*                                                                           *)
(* These are the multiplicative analogues of family_sums, family_sum and     *)
(* family_summable above, with the same form of definition, and the          *)
(* unordered analogues of the limits of the partial products cproduct (s     *)
(* INTER (0..n)) f of Multivariate/qseries.ml. No order of the index set is  *)
(* involved, so the product is invariant under bijections of the index set   *)
(* and can be regrouped along maps with finite fibres. The limit 0 is        *)
(* allowed: a family with a zero factor has the product 0, and so has the    *)
(* constant family 1/2 over an infinite set. If the family of the f x - 1 is *)
(* summable (the product converges absolutely) the product exists, and it is *)
(* 0 only if some factor is 0. A real family g is treated as the complex     *)
(* family \x. Cx(g x); for factors >= 1 the product exists iff the finite    *)
(* partial products are bounded, and it is their supremum.                   *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   - uniqueness, finite index sets, congruence, the constant family 1      *)
(*     (FAMILY_PRODUCTS_UNIQUE, FAMILY_PRODUCT_UNIQUE,                       *)
(*     FAMILY_PRODUCTS_FAMILY_PRODUCT, FAMILY_PRODUCTS_FINITE,               *)
(*     FAMILY_PRODUCTS_EQ, FAMILY_PRODUCTS_1), a family with a zero factor   *)
(*     (FAMILY_PRODUCTS_ZERO_FACTOR)                                         *)
(*   - the product of two families (FAMILY_PRODUCTS_MUL) and the             *)
(*     exponential of a summable family (FAMILY_PRODUCTS_CEXP), each also    *)
(*     for family_multipliable and family_product                            *)
(*   - FAMILY_MULTIPLIABLE_CAUCHY: f is multipliable over s iff for each     *)
(*     e > 0 there is a finite t SUBSET s such that the products over all    *)
(*     finite u between t and s are within e of the product over t           *)
(*   - FAMILY_PRODUCTS_ABSCONV: if the family of the f x - 1 is summable     *)
(*     then f is multipliable, and the product is 0 iff a factor is 0        *)
(*   - reindexing along an injective map (FAMILY_PRODUCTS_REINDEX,           *)
(*     FAMILY_PRODUCT_REINDEX, FAMILY_MULTIPLIABLE_REINDEX), regrouping      *)
(*     along a map with finite fibres (FAMILY_PRODUCTS_FIBRES_FINITE),       *)
(*     removal of finitely many nonzero factors                              *)
(*     (FAMILY_PRODUCTS_DIFF_FINITE)                                         *)
(*   - real factors >= 1 (FAMILY_MULTIPLIABLE_POS, FAMILY_PRODUCTS_POS_SUP,  *)
(*     FAMILY_PRODUCT_POS_SUP, FAMILY_PRODUCTS_POS_PARTIAL_LE): the product  *)
(*     exists iff the finite partial products are bounded, and then it is    *)
(*     their supremum (with PRODUCT_SUPERSET_LE: finite products of real     *)
(*     factors increase when factors >= 1 are added)                         *)
(*   - FAMILY_PRODUCTS_SEQUENTIALLY: the product is the limit of the         *)
(*     products over any increasing sequence of finite sets that exhausts    *)
(*     the index set                                                         *)
(*                                                                           *)
(* Method: everything is proved directly from the definition, as for the     *)
(* unordered sums. For absolute convergence the estimate                     *)
(* norm(cproduct u f - 1) <= exp(sum u (\x. norm(f x - 1))) - 1 shows that   *)
(* the partial products are bounded and satisfy the Cauchy criterion, and    *)
(* that the products over finite sets far out stay away from 0.              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("family_products",(12,"right"));;

let family_products = new_definition
 `((f:A->complex) family_products z) s <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                        ==> dist(cproduct u f,z) < e`;;

let family_product = new_definition
 `family_product s (f:A->complex) = @z. (f family_products z) s`;;

let family_multipliable = new_definition
 `family_multipliable s (f:A->complex) <=> ?z. (f family_products z) s`;;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the limit, and the relation between the three notions.      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_UNIQUE = prove
 (`!s (f:A->complex) z z'.
        (f family_products z) s /\ (f family_products z') s ==> z = z'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM DIST_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[DIST_POS_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dist(z:complex,z') / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dist(z:complex,z') / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1 UNION t2:A->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1 UNION t2:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
  CONV_TAC NORM_ARITH);;

let FAMILY_PRODUCT_UNIQUE = prove
 (`!s (f:A->complex) z.
        (f family_products z) s ==> family_product s f = z`,
  REWRITE_TAC[family_product] THEN MESON_TAC[FAMILY_PRODUCTS_UNIQUE]);;

let FAMILY_PRODUCTS_MULTIPLIABLE = prove
 (`!s (f:A->complex) z.
        (f family_products z) s ==> family_multipliable s f`,
  REWRITE_TAC[family_multipliable] THEN MESON_TAC[]);;

let FAMILY_PRODUCTS_FAMILY_PRODUCT = prove
 (`!s (f:A->complex).
        (f family_products (family_product s f)) s <=>
        family_multipliable s f`,
  REWRITE_TAC[family_product; family_multipliable] THEN
  CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite index sets, congruence, the constant family 1, a family with a     *)
(* zero factor.                                                              *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_FINITE = prove
 (`!s (f:A->complex). FINITE s ==> (f family_products cproduct s f) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_products] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `u:A->bool = s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[DIST_REFL]]);;

let FAMILY_PRODUCTS_FINITE_EQ = prove
 (`!s (f:A->complex) z.
        FINITE s ==> ((f family_products z) s <=> cproduct s f = z)`,
  MESON_TAC[FAMILY_PRODUCTS_FINITE; FAMILY_PRODUCTS_UNIQUE]);;

let FAMILY_PRODUCT_FINITE = prove
 (`!s (f:A->complex). FINITE s ==> family_product s f = cproduct s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
  ASM_SIMP_TAC[FAMILY_PRODUCTS_FINITE]);;

let FAMILY_MULTIPLIABLE_FINITE = prove
 (`!s (f:A->complex). FINITE s ==> family_multipliable s f`,
  MESON_TAC[FAMILY_PRODUCTS_FINITE; FAMILY_PRODUCTS_MULTIPLIABLE]);;

let FAMILY_PRODUCTS_EQ = prove
 (`!s (f:A->complex) h z.
        (!x. x IN s ==> f x = h x) /\ (f family_products z) s
        ==> (h family_products z) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `cproduct u (h:A->complex) = cproduct u f` SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM SET_TAC[]; ASM_SIMP_TAC[]]);;

let FAMILY_PRODUCTS_IFF = prove
 (`!s (f:A->complex) h z.
        (!x. x IN s ==> f x = h x)
        ==> ((f family_products z) s <=> (h family_products z) s)`,
  MESON_TAC[FAMILY_PRODUCTS_EQ]);;

let FAMILY_PRODUCT_EQ = prove
 (`!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x)
        ==> family_product s f = family_product s h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_product] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_IFF THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_MULTIPLIABLE_IFF = prove
 (`!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x)
        ==> (family_multipliable s f <=> family_multipliable s h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_multipliable] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_IFF THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_MULTIPLIABLE_EQ = prove
 (`!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x) /\ family_multipliable s f
        ==> family_multipliable s h`,
  MESON_TAC[FAMILY_MULTIPLIABLE_IFF]);;

let FAMILY_PRODUCTS_1 = prove
 (`!s:A->bool. ((\x. Cx(&1)) family_products Cx(&1)) s`,
  REWRITE_TAC[family_products; CPRODUCT_1; DIST_REFL] THEN
  MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET]);;

let FAMILY_PRODUCT_1 = prove
 (`!s:A->bool. family_product s (\x. Cx(&1)) = Cx(&1)`,
  GEN_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
  REWRITE_TAC[FAMILY_PRODUCTS_1]);;

let FAMILY_MULTIPLIABLE_1 = prove
 (`!s:A->bool. family_multipliable s (\x. Cx(&1))`,
  MESON_TAC[FAMILY_PRODUCTS_1; FAMILY_PRODUCTS_MULTIPLIABLE]);;

let FAMILY_PRODUCTS_ZERO_FACTOR = prove
 (`!s (f:A->complex) a.
        a IN s /\ f a = Cx(&0) ==> (f family_products Cx(&0)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_products] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `{a:A}` THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `cproduct u (f:A->complex) = Cx(&0)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `a:A` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[DIST_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The product of two families, and the exponential of a summable family.    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_MUL = prove
 (`!s (f:A->complex) h z1 z2.
        (f family_products z1) s /\ (h family_products z2) s
        ==> ((\x. f x * h x) family_products z1 * z2) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `n = norm(z1:complex) + norm(z2:complex) + &1` THEN
  SUBGOAL_THEN `&1 <= n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
  ABBREV_TAC `d = min (&1) (e / (&2 * n))` THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 /\ d * n < e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LT_01; REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `e / (&2 * n) * n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_MIN_LE; REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `e / (&2 * n) * n = e / &2` SUBST1_TAC THENL
       [SUBGOAL_THEN `~(n = &0)` MP_TAC THENL
         [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t1 UNION t2:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`cproduct u (h:A->complex)`,`b:complex`) THEN GEN_TAC THEN
  SPEC_TAC(`cproduct u (f:A->complex)`,`a:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[dist] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `a * b - z1 * z2:complex = (a - z1) * b + z1 * (b - z2)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `d * n:real` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "n" THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm((a - z1) * b:complex) + norm(z1 * (b - z2):complex)` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= d * (n2 + &1) /\ y <= n1 * d
    ==> x + y <= d * (n1 + n2 + &1)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    UNDISCH_TAC `norm(b - z2:complex) < d` THEN
    UNDISCH_TAC `d <= &1` THEN CONV_TAC NORM_ARITH;
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE]]);;

let FAMILY_MULTIPLIABLE_MUL = prove
 (`!s (f:A->complex) h.
        family_multipliable s f /\ family_multipliable s h
        ==> family_multipliable s (\x. f x * h x)`,
  REWRITE_TAC[family_multipliable] THEN MESON_TAC[FAMILY_PRODUCTS_MUL]);;

let FAMILY_PRODUCT_MUL = prove
 (`!s (f:A->complex) h.
        family_multipliable s f /\ family_multipliable s h
        ==> family_product s (\x. f x * h x) =
            family_product s f * family_product s h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
  MATCH_MP_TAC FAMILY_PRODUCTS_MUL THEN
  ASM_REWRITE_TAC[FAMILY_PRODUCTS_FAMILY_PRODUCT]);;

let FAMILY_PRODUCTS_CEXP = prove
 (`!s (f:A->complex) l.
        (f family_sums l) s ==> ((\x. cexp(f x)) family_products cexp l) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums; family_products] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:complex` CONTINUOUS_AT_CEXP) THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CEXP_VSUM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_MULTIPLIABLE_CEXP = prove
 (`!s (f:A->complex).
        family_summable s f ==> family_multipliable s (\x. cexp(f x))`,
  REWRITE_TAC[family_summable; family_multipliable] THEN
  MESON_TAC[FAMILY_PRODUCTS_CEXP]);;

let FAMILY_PRODUCT_CEXP = prove
 (`!s (f:A->complex).
        family_summable s f
        ==> family_product s (\x. cexp(f x)) = cexp(family_sum s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
  MATCH_MP_TAC FAMILY_PRODUCTS_CEXP THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The Cauchy criterion: the partial products over the finite sets between   *)
(* a finite set t and s stay close to the product over t.                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_MULTIPLIABLE_CAUCHY = prove
 (`!s (f:A->complex).
        family_multipliable s f <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                        ==> dist(cproduct u f,cproduct t f) < e`,
  let lemma = prove
   (`!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[family_multipliable] THEN EQ_TAC THENL
   [REWRITE_TAC[family_products] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:complex`) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `u:A->bool` th) THEN
      MP_TAC(SPEC `t:A->bool` th)) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(GEN `n:num` (SPEC `inv(&n + &1)` th))) THEN
  REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &n + &1`] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
  X_GEN_TAC `t:num->A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?z. ((\n. cproduct ((t:num->A->bool) n) (f:A->complex)) --> z)
        sequentially`
  MP_TAC THENL
   [REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e / &2` lemma) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[GE] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `!x y z:complex.
        dist(z,x) < e / &2 /\ dist(z,y) < e / &2 ==> dist(x,y) < e`) THEN
    EXISTS_TAC `cproduct ((t:num->A->bool) m UNION t n) (f:A->complex)` THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THENL
     [EXISTS_TAC `inv(&m + &1)`; EXISTS_TAC `inv(&n + &1)`] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; family_products] THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `e / &2` lemma) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `(t:num->A->bool) (N1 + N2)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x y l:complex.
        dist(x,y) < e / &2 /\ dist(y,l) < e / &2 ==> dist(x,l) < e`) THEN
  EXISTS_TAC `cproduct ((t:num->A->bool) (N1 + N2)) (f:A->complex)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&(N1 + N2) + &1)` THEN
    ASM_SIMP_TAC[ARITH_RULE `(N2:num) <= N1 + N2`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Absolute convergence: if the family of the f x - 1 is summable then the   *)
(* product exists, and it is 0 only if some factor is 0.                     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_ABSCONV = prove
 (`!s (f:A->complex).
        family_summable s (\x. f x - Cx(&1))
        ==> ?z. (f family_products z) s /\
                (z = Cx(&0) <=> ?x. x IN s /\ f x = Cx(&0))`,
  let lemma1 = prove
   (`!(f:A->complex) u.
        FINITE u
        ==> norm(cproduct u f - Cx(&1)) <=
            exp(sum u (\x. norm(f x - Cx(&1)))) - &1`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[CPRODUCT_CLAUSES; SUM_CLAUSES] THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_EXP_0;
                REAL_SUB_REFL; REAL_LE_REFL] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `u:A->bool`] THEN STRIP_TAC THEN
    ABBREV_TAC `p = cproduct u (f:A->complex)` THEN
    ABBREV_TAC `q = sum u (\x. norm((f:A->complex) x - Cx(&1)))` THEN
    REWRITE_TAC[REAL_EXP_ADD] THEN
    SUBGOAL_THEN
     `(f:A->complex) a * p - Cx(&1) =
      (f a - Cx(&1)) * p + (p - Cx(&1))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `norm(p:complex) <= exp q` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`p - Cx(&1)`; `Cx(&1)`] NORM_TRIANGLE) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM;
                  COMPLEX_RING `p - Cx(&1) + Cx(&1) = p`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm((f:A->complex) a - Cx(&1)) * exp q + (exp q - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(((f:A->complex) a - Cx(&1)) * p) + norm(p - Cx(&1))` THEN
      REWRITE_TAC[NORM_TRIANGLE] THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC(REAL_ARITH
       `(&1 + a) * e <= ea * e ==> a * e + (e - &1) <= ea * e - &1`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_EXP_LE_X; REAL_EXP_POS_LE]]) in
  let lemma2 = prove
   (`!(f:A->complex) u.
        FINITE u
        ==> norm(cproduct u f) <= exp(sum u (\x. norm(f x - Cx(&1))))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:A->complex` o MATCH_MP lemma1) THEN
    MP_TAC(ISPECL [`cproduct u (f:A->complex) - Cx(&1)`; `Cx(&1)`]
      NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM;
                COMPLEX_RING `p - Cx(&1) + Cx(&1) = p`] THEN
    REAL_ARITH_TAC)
  and lemma3 = prove
   (`!s (h:A->real).
        family_summable s (\x. lift(h x))
        ==> !e. &0 < e
                ==> ?t. FINITE t /\ t SUBSET s /\
                        !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                            ==> sum u h < e`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_CAUCHY] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN
    ASM_SIMP_TAC[NORM_1; DROP_VSUM; o_DEF; LIFT_DROP; ETA_AX] THEN
    REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. !t. FINITE t /\ t SUBSET s
            ==> sum t (\x. norm((f:A->complex) x - Cx(&1))) <= b`
  (X_CHOOSE_THEN `b:real` (LABEL_TAC "bound")) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FAMILY_SUMMABLE_BOUNDED]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?t. FINITE t /\ t SUBSET s /\
                !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                    ==> sum u (\x. norm((f:A->complex) x - Cx(&1))) < e`
  (LABEL_TAC "tail") THENL
   [MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `family_multipliable s (f:A->complex)` MP_TAC THENL
   [REWRITE_TAC[FAMILY_MULTIPLIABLE_CAUCHY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    ABBREV_TAC `c = e / (&4 * exp b)` THEN
    SUBGOAL_THEN `&0 < c /\ exp b * &2 * c < e` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
        REAL_ARITH_TAC;
        SUBGOAL_THEN `exp b * &2 * e / (&4 * exp b) = e / &2`
        SUBST1_TAC THENL
         [MP_TAC(SPEC `b:real` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD;
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    USE_THEN "tail" (MP_TAC o SPEC `min (inv(&2)) c`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->complex`; `t:A->bool`; `u DIFF t:A->bool`]
      CPRODUCT_UNION) THEN
    ASM_SIMP_TAC[FINITE_DIFF;
                 SET_RULE `DISJOINT (t:A->bool) (u DIFF t)`] THEN
    SUBGOAL_THEN `t UNION (u DIFF t):A->bool = u` SUBST1_TAC THENL
     [UNDISCH_TAC `(t:A->bool) SUBSET u` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[dist] THEN
    REWRITE_TAC[COMPLEX_RING `p * q - p:complex = p * (q - Cx(&1))`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `exp b * &2 * c` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(sum t (\x. norm((f:A->complex) x - Cx(&1))))` THEN
      ASM_SIMP_TAC[lemma2; REAL_EXP_MONO_LE] THEN
      TRY(REMOVE_THEN "bound" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `exp(sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))) - &1` THEN
    ASM_SIMP_TAC[lemma1; FINITE_DIFF] THEN
    SUBGOAL_THEN
     `&0 <= sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))`
    MP_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u DIFF t:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(u:A->bool) SUBSET s` THEN SET_TAC[]; SET_TAC[]];
      ALL_TAC] THEN
    SPEC_TAC(`sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))`,
             `r:real`) THEN
    GEN_TAC THEN REWRITE_TAC[REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `r:real` REAL_EXP_BOUND_LEMMA) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[family_multipliable] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:complex` THEN
  DISCH_THEN(LABEL_TAC "prod") THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`s:A->bool`; `f:A->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_ZERO_FACTOR THEN EXISTS_TAC `a:A` THEN
    ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
  DISCH_TAC THEN
  USE_THEN "tail" (MP_TAC o SPEC `inv(&4)`) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(cproduct t0 (f:A->complex) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0; NOT_EXISTS_THM] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:A) IN t0` THEN UNDISCH_TAC `(t0:A->bool) SUBSET s` THEN
    SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p0 = cproduct t0 (f:A->complex)` THEN
  USE_THEN "prod" (MP_TAC o SPEC `norm(p0:complex) / &2` o
    GEN_REWRITE_RULE I [family_products]) THEN
  ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0 UNION t1:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
  SUBGOAL_THEN
   `cproduct (t0 UNION t1) (f:A->complex) = p0 * cproduct (t1 DIFF t0) f`
  SUBST1_TAC THENL
   [EXPAND_TAC "p0" THEN
    SUBGOAL_THEN `t0 UNION t1:A->bool = t0 UNION (t1 DIFF t0)`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CPRODUCT_UNION THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= sum (t1 DIFF t0) (\x. norm((f:A->complex) x - Cx(&1)))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t1 DIFF t0:A->bool`) THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(t1:A->bool) SUBSET s` THEN SET_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->complex`; `t1 DIFF t0:A->bool`] lemma1) THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN
  SPEC_TAC(`sum (t1 DIFF t0) (\x. norm((f:A->complex) x - Cx(&1)))`,
           `r:real`) THEN
  GEN_TAC THEN
  SPEC_TAC(`cproduct (t1 DIFF t0) (f:A->complex)`,`q:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_MUL; REAL_NOT_LT] THEN
  SUBGOAL_THEN `inv(&2) <= norm(q:complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Cx(&1)`; `q:complex`] NORM_TRIANGLE_SUB) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    REWRITE_TAC[ISPECL [`Cx(&1)`; `q:complex`] NORM_SUB] THEN
    MP_TAC(SPEC `r:real` REAL_EXP_BOUND_LEMMA) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(p0:complex) * inv(&2)` THEN
  CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

let FAMILY_MULTIPLIABLE_ABSCONV = prove
 (`!s (f:A->complex).
        family_summable s (\x. f x - Cx(&1)) ==> family_multipliable s f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_PRODUCTS_ABSCONV) THEN
  REWRITE_TAC[family_multipliable] THEN MATCH_MP_TAC MONO_EXISTS THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing along an injective map, regrouping along a map with finite     *)
(* fibres, and removal of finitely many nonzero factors.                     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_REINDEX = prove
 (`!(p:A->B) s (f:B->complex) z.
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> ((f family_products z) (IMAGE p s) <=>
             ((f o p) family_products z) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_products] THEN EQ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{x | x IN s /\ (p:A->B) x IN t}` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[];
      SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (p:A->B) u`) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    MATCH_MP_TAC CPRODUCT_IMAGE THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `IMAGE (p:A->B) t` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET] THEN
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    ABBREV_TAC `u = {x | x IN s /\ (p:A->B) x IN v}` THEN
    SUBGOAL_THEN
     `FINITE(u:A->bool) /\ t SUBSET u /\ u SUBSET s /\ IMAGE (p:A->B) u = v`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[];
        SET_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CPRODUCT_IMAGE THEN ASM SET_TAC[]]);;

let FAMILY_PRODUCT_REINDEX = prove
 (`!(p:A->B) s (f:B->complex).
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> family_product (IMAGE p s) f = family_product s (f o p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_product] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_REINDEX THEN ASM_REWRITE_TAC[]);;

let FAMILY_MULTIPLIABLE_REINDEX = prove
 (`!(p:A->B) s (f:B->complex).
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> (family_multipliable (IMAGE p s) f <=>
             family_multipliable s (f o p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_multipliable] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_REINDEX THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_PRODUCTS_FIBRES_FINITE = prove
 (`!(p:A->B) s t (f:A->complex) z.
        (!x. x IN s ==> p x IN t) /\
        (!y. y IN t ==> FINITE {x | x IN s /\ p x = y}) /\
        (f family_products z) s
        ==> ((\y. cproduct {x | x IN s /\ p x = y} f) family_products z) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (p:A->B) t0` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {x | x IN s /\ (p:A->B) x IN v}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN s /\ (p:A->B) x IN v} =
      UNIONS (IMAGE (\y. {x | x IN s /\ p x = y}) v)`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_IMAGE] THEN SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(y:B) IN v` THEN UNDISCH_TAC `(v:B->bool) SUBSET t` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{x | x IN s /\ (p:A->B) x IN v}`) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ASM SET_TAC[]; SET_TAC[]]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e`) THEN
  MP_TAC(ISPECL
   [`p:A->B`; `f:A->complex`; `{x | x IN s /\ (p:A->B) x IN v}`]
   CPRODUCT_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `cproduct (IMAGE (p:A->B) {x | x IN s /\ p x IN v})
             (\y. cproduct {x | x IN s /\ p x = y} (f:A->complex))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `{x | x IN s /\ (p:A->B) x = y} = {}` SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC[];
        REWRITE_TAC[CPRODUCT_CLAUSES]]]]);;

let FAMILY_PRODUCTS_DIFF_FINITE = prove
 (`!s t (f:A->complex) z.
        (f family_products z) s /\ FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> ~(f x = Cx(&0)))
        ==> (f family_products z / cproduct t f) (s DIFF t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(cproduct t (f:A->complex) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = cproduct t (f:A->complex)` THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e * norm(c:complex)`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; COMPLEX_NORM_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t0 DIFF t:A->bool` THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u UNION t:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct (u UNION t) (f:A->complex) = cproduct u f * c`
  SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC CPRODUCT_UNION THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`cproduct u (f:A->complex)`,`w:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[dist] THEN
  SUBGOAL_THEN `w - z / c:complex = (w * c - z) / c` SUBST1_TAC THENL
   [UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LT_LDIV_EQ; COMPLEX_NORM_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Real factors >= 1: the finite partial products increase with the set, so  *)
(* the product exists iff they are bounded, and it is their supremum.        *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_POS_SUP = prove
 (`!s (f:A->real) b.
        (!x. x IN s ==> &1 <= f x) /\
        (!t. FINITE t /\ t SUBSET s ==> product t f <= b)
        ==> ((\x. Cx(f x)) family_products
             Cx(sup {product t f | FINITE t /\ t SUBSET s})) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_products] THEN
  MP_TAC(ISPEC `{product t (f:A->real) | FINITE t /\ t SUBSET s}` SUP) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  ABBREV_TAC `l = sup {product t (f:A->real) | FINITE t /\ t SUBSET s}` THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&1`; `{}:A->bool`] THEN
      REWRITE_TAC[PRODUCT_CLAUSES; FINITE_EMPTY; EMPTY_SUBSET];
      EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "lub")) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "lub" (MP_TAC o SPEC `l - e:real`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `l <= l - e <=> ~(&0 < e)`] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CX_PRODUCT; DIST_CX] THEN
  MP_TAC(ISPECL [`f:A->real`; `t0:A->bool`; `u:A->bool`]
    PRODUCT_SUPERSET_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> &0 <= y`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:A) IN t0` THEN
      UNDISCH_TAC `(t0:A->bool) SUBSET s` THEN SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:A) IN u DIFF t0` THEN
      UNDISCH_TAC `(u:A->bool) SUBSET s` THEN SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ub" (MP_TAC o SPEC `u:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let FAMILY_MULTIPLIABLE_POS = prove
 (`!s (f:A->real).
        (!x. x IN s ==> &1 <= f x)
        ==> (family_multipliable s (\x. Cx(f x)) <=>
             ?b. !t. FINITE t /\ t SUBSET s ==> product t f <= b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[family_multipliable; family_products] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` (MP_TAC o SPEC `&1`)) THEN
    REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `norm(z:complex) + &1` THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t UNION t0:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; UNION_SUBSET] THEN
    ASM_SIMP_TAC[GSYM CX_PRODUCT; FINITE_UNION] THEN
    MP_TAC(ISPECL [`f:A->real`; `t:A->bool`; `t UNION t0:A->bool`]
      PRODUCT_SUPERSET_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> &0 <= y`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
        UNDISCH_TAC `(t:A->bool) SUBSET s` THEN SET_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
        UNDISCH_TAC `(t0:A->bool) SUBSET s` THEN SET_TAC[]];
      ALL_TAC] THEN
    SPEC_TAC(`product (t UNION t0) (f:A->real)`,`p:real`) THEN GEN_TAC THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(Cx p)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `dist(Cx p,z) < &1` THEN CONV_TAC NORM_ARITH];
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    REWRITE_TAC[family_multipliable] THEN
    EXISTS_TAC
     `Cx(sup {product t (f:A->real) | FINITE t /\ t SUBSET s})` THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]]);;

let FAMILY_PRODUCT_POS_SUP = prove
 (`!s (f:A->real).
        (!x. x IN s ==> &1 <= f x) /\ family_multipliable s (\x. Cx(f x))
        ==> family_product s (\x. Cx(f x)) =
            Cx(sup {product t f | FINITE t /\ t SUBSET s})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->real`] FAMILY_MULTIPLIABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[]);;

let FAMILY_PRODUCTS_POS_PARTIAL_LE = prove
 (`!s (f:A->real) z t.
        (!x. x IN s ==> &1 <= f x) /\ ((\x. Cx(f x)) family_products z) s /\
        FINITE t /\ t SUBSET s
        ==> real z /\ product t f <= Re z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_multipliable s (\x:A. Cx(f x))` ASSUME_TAC THENL
   [REWRITE_TAC[family_multipliable] THEN EXISTS_TAC `z:complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->real`] FAMILY_MULTIPLIABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN
   `z = Cx(sup {product t (f:A->real) | FINITE t /\ t SUBSET s})`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FAMILY_PRODUCTS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`s:A->bool`; `\x:A. Cx(f x)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_CX; RE_CX] THEN
  MATCH_MP_TAC ELEMENT_LE_SUP THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL [EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `t:A->bool` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product is the limit of the products over any increasing sequence of  *)
(* finite sets that exhausts the index set.                                  *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_SEQUENTIALLY = prove
 (`!s (f:A->complex) z (u:num->A->bool).
        (f family_products z) s /\
        (!n. FINITE(u n) /\ u n SUBSET s /\ u n SUBSET u(n + 1)) /\
        (!x. x IN s ==> ?n. x IN u n)
        ==> ((\n. cproduct (u n) f) --> z) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products; FORALL_AND_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (u:num->A->bool) m SUBSET u n`
  (LABEL_TAC "mono") THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[ADD1; SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t ==> t SUBSET s ==> ?n. t SUBSET (u:num->A->bool) n`
  (LABEL_TAC "cover") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[EMPTY_SUBSET; INSERT_SUBSET] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `t:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
    EXISTS_TAC `n1 + n2:num` THEN
    USE_THEN "mono" (MP_TAC o SPECL [`n1:num`; `n1 + n2:num`]) THEN
    USE_THEN "mono" (MP_TAC o SPECL [`n2:num`; `n1 + n2:num`]) THEN
    REWRITE_TAC[LE_ADD; LE_ADDR] THEN
    UNDISCH_TAC `(x:A) IN u(n2:num)` THEN
    UNDISCH_TAC `(t:A->bool) SUBSET u(n1:num)` THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "cover" (MP_TAC o SPEC `t:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "mono" (MP_TAC o SPECL [`n0:num`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(t:A->bool) SUBSET u(n0:num)` THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums over pairs of integers (lattice sums).                               *)
(*                                                                           *)
(* The square shells max(|c|,|d|) = n in the lattice of pairs of integers    *)
(* have 8 n points (CARD_INT_SHELL), so a family over (:int#int) whose terms *)
(* are bounded, off the origin, by a multiple of max(|c|,|d|)^-k with k >= 3 *)
(* is summable (FAMILY_SUMMABLE_INT_PAIRS), in the sense of the first part   *)
(* of this file. This applies to the terms (c z + d)^-k for z off the real   *)
(* axis, by NORM_LATTICE_POINT_LOWER_BOUND: |Im z| max(|c|,|d|) <= (1 + 2    *)
(* |z|) |c z + d| for real c and d. Sums over all pairs of integers are      *)
(* invariant under the substitutions (m,n) |-> (m a + n c,m b + n d) with a  *)
(* d - b c = 1 (FAMILY_SUMS_INT_PAIRS_UNIMODULAR,                            *)
(* FAMILY_SUM_INT_PAIRS_UNIMODULAR, FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR).   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The square shells max(|c|,|d|) = n have 8 n points.                       *)
(* ------------------------------------------------------------------------- *)

let INT_ABS_LE_SUC_INSERT = prove
 (`!n. {i:int | abs i <= &(SUC n)} =
       &(SUC n) INSERT --(&(SUC n)) INSERT {i | abs i <= &n}`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

let CARD_INT_ABS_LE = prove
 (`!n. CARD {i:int | abs i <= &n} = 2 * n + 1`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN `{i:int | abs i <= &0} = {&0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN INT_ARITH_TAC;
      REWRITE_TAC[CARD_SING] THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_LE_SUC_INSERT] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_INT_ABS_LE] THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `~(&n + &1:int = --(&n + &1))`;
              INT_ARITH `~(abs(&n + &1:int) <= &n)`;
              INT_ARITH `~(abs(--(&n + &1):int) <= &n)`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let INT_SHELL = prove
 (`!N. {x:int#int | max (abs(FST x)) (abs(SND x)) = &(SUC N)} =
       ({i | abs i <= &(SUC N)} CROSS {i | abs i <= &(SUC N)}) DIFF
       ({i | abs i <= &N} CROSS {i | abs i <= &N})`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_DIFF; IN_CROSS] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let FINITE_INT_SHELL = prove
 (`!N. FINITE {x:int#int | max (abs(FST x)) (abs(SND x)) = &N}`,
  INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{(&0:int,&0:int)}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_SING;
                PAIR_EQ] THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_SHELL] THEN
    SIMP_TAC[FINITE_DIFF; FINITE_CROSS; FINITE_INT_ABS_LE]]);;

let CARD_INT_SHELL = prove
 (`!N. CARD {x:int#int | max (abs(FST x)) (abs(SND x)) = &(SUC N)} =
       8 * SUC N`,
  GEN_TAC THEN REWRITE_TAC[INT_SHELL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_DIFF o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_CROSS; FINITE_INT_ABS_LE] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[CARD_CROSS; FINITE_INT_ABS_LE; CARD_INT_ABS_LE] THEN
  MATCH_MP_TAC(ARITH_RULE `a:num = b + c ==> a - b = c`) THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* Summability from a bound by max(|c|,|d|)^-k with k >= 3.                  *)
(* ------------------------------------------------------------------------- *)

let NUM_POW_INV_BOUND = prove
 (`!i k. 3 <= k ==> &i * inv(&i pow k) <= inv(&i pow 2)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_INV_EQ;
                    REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&i pow k = &i pow 2 * &i pow (k - 2)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = b * (a * c)`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
  SUBGOAL_THEN `&0 < &i pow (k - 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let FAMILY_SUMMABLE_INT_PAIRS = prove
 (`!f:int#int->real^N B k.
        3 <= k /\
        (!c d. ~(c = &0 /\ d = &0)
               ==> norm(f(c,d)) <=
                   B * inv(max (abs(real_of_int c)) (abs(real_of_int d))
                           pow k))
        ==> family_summable (:int#int) f`,
  let lemma = prove
   (`!f:int#int->real^N B k.
          3 <= k /\
          (!x. norm(f x) <=
               B * inv(max (abs(real_of_int(FST x)))
                           (abs(real_of_int(SND x))) pow k))
          ==> family_summable (:int#int) f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(&1:int,&0:int)`) THEN
      REWRITE_TAC[int_of_num_th; REAL_ABS_NUM] THEN
      REWRITE_TAC[REAL_ARITH `max (&1) (&0) = &1`; REAL_POW_ONE; REAL_INV_1;
                  REAL_MUL_RID] THEN
      MP_TAC(ISPEC `(f:int#int->real^N)(&1,&0)` NORM_POS_LE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC
     `\x:int#int. num_of_int(max (abs(FST x)) (abs(SND x)))`
     FAMILY_SUMMABLE_PARTITION) THEN
    MAP_EVERY EXISTS_TAC
     [`(:num)`; `\i. &8 * B * inv(&i pow 2)`;
      `&8 * B * real_infsum (from 0) (\i. inv(&i pow 2))`] THEN
    REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `t:int#int->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!x:int#int. x IN t ==> max (abs(FST x)) (abs(SND x)) = &i`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `t SUBSET {x:int#int | num_of_int(max (abs(FST x))
             (abs(SND x))) = i}` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `x:int#int`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN t ==> norm((f:int#int->real^N) x) <= B * inv(&i pow k)`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:int#int`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int#int`) THEN
        REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th] THEN
        ASM_REWRITE_TAC[int_of_num_th];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&(CARD(t:int#int->bool)) * B * inv(&i pow k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `i = 0` THENL
       [ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_INV_0;
                        REAL_MUL_RZERO] THEN
        COND_CASES_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&8 * B * &i * inv(&i pow k)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o
          MATCH_MP (ARITH_RULE `~(i = 0) ==> i = SUC(i - 1)`)) THEN
        REWRITE_TAC[GSYM CARD_INT_SHELL] THEN MATCH_MP_TAC CARD_SUBSET THEN
        REWRITE_TAC[FINITE_INT_SHELL] THEN ASM SET_TAC[];
        REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
        MATCH_MP_TAC NUM_POW_INV_BOUND THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `j:num->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SUM_LMUL] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
        [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
      ASM_SIMP_TAC[SUBSET; IN_FROM; LE_0; REAL_LE_INV_EQ; REAL_LE_POW_2;
                   REAL_SUMMABLE_ZETA_INTEGER; LE_REFL]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:int#int. if x = (&0,&0) then vec 0 else (f:int#int->real^N) x`;
    `B:real`; `k:num`] lemma) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[NORM_0; int_of_num_th; REAL_ABS_NUM;
                REAL_ARITH `max (&0) (&0) = &0`] THEN
    ASM_SIMP_TAC[REAL_POW_ZERO; ARITH_RULE `3 <= k ==> ~(k = 0)`;
                 REAL_INV_0; REAL_MUL_RZERO; REAL_LE_REFL];
    ONCE_REWRITE_TAC[GSYM(ISPECL
     [`(:int#int)`; `g:int#int->real^N`; `(&0:int,&0:int)`]
     FAMILY_SUMMABLE_DELETE)] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FAMILY_SUMMABLE_IFF THEN
    SIMP_TAC[IN_DELETE; IN_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for the norm of c z + d by max(|c|,|d|), for real c and d,  *)
(* and the invariance of sums over all pairs of integers under unimodular    *)
(* substitutions.                                                            *)
(* ------------------------------------------------------------------------- *)

let NORM_LATTICE_POINT_LOWER_BOUND = prove
 (`!z c d. abs(Im z) * max (abs c) (abs d) <=
           (&1 + &2 * norm z) * norm(Cx c * z + Cx d)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `abs(Im z) * abs c <= norm(Cx c * z + Cx d) /\
    abs d <= norm(Cx c * z + Cx d) + abs c * norm z /\
    abs(Im z) <= norm z`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `Cx c * z + Cx d` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ABS_MUL] THEN
      REAL_ARITH_TAC;
      MP_TAC(ISPECL [`Cx c * z`; `Cx d`]
       (NORM_ARITH `!a d:complex. norm d <= norm(a + d) + norm a`)) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`abs(Im z)`; `abs(d:real)`;
    `norm(Cx c * z + Cx d) + abs c * norm z`]
   REAL_LE_LMUL) THEN
  MP_TAC(ISPECL
   [`abs(Im z)`; `norm(z:complex)`; `norm(Cx c * z + Cx d)`]
   REAL_LE_RMUL) THEN
  MP_TAC(ISPECL
   [`abs(Im z) * abs(c:real)`; `norm(Cx c * z + Cx d)`; `norm(z:complex)`]
   REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`norm(z:complex)`; `norm(Cx c * z + Cx d)`]
   REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  MP_TAC(ISPEC `Cx c * z + Cx d` NORM_POS_LE) THEN
  REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let FAMILY_SUMS_INT_PAIRS_UNIMODULAR = prove
 (`!f:int#int->real^N a b c d l.
        a * d - b * c = &1
        ==> (((\(m,n). f(m * a + n * c,m * b + n * d)) family_sums l)
             (:int#int) <=>
             (f family_sums l) (:int#int))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(m:int,n:int). (m * a + n * c:int,m * b + n * d:int)`;
    `(:int#int)`; `f:int#int->real^N`; `l:real^N`]
   FAMILY_SUMS_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p * d - q * c:int`; `q * a - p * b:int`] THEN
      UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      REPEAT GEN_TAC THEN UNDISCH_TAC `a * d - b * c:int = &1` THEN
      CONV_TAC INT_RING];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]]);;

let FAMILY_SUM_INT_PAIRS_UNIMODULAR = prove
 (`!f:int#int->real^N a b c d.
        a * d - b * c = &1
        ==> family_sum (:int#int)
              (\(m,n). f(m * a + n * c,m * b + n * d)) =
            family_sum (:int#int) f`,
  SIMP_TAC[family_sum; FAMILY_SUMS_INT_PAIRS_UNIMODULAR]);;

let FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR = prove
 (`!f:int#int->real^N a b c d.
        a * d - b * c = &1
        ==> (family_summable (:int#int)
               (\(m,n). f(m * a + n * c,m * b + n * d)) <=>
             family_summable (:int#int) f)`,
  SIMP_TAC[family_summable; FAMILY_SUMS_INT_PAIRS_UNIMODULAR]);;
